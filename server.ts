import 'dotenv/config';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import express from 'express';
import QRCode from 'qrcode';
import { createServer as createViteServer } from 'vite';
import {
  clampReviewRating,
  DEFAULT_SITE_CONFIG,
  INITIAL_SEED_TICKETS,
  isSafeAssetOrUrl,
  isSafeExternalUrl,
  resolvePartnerSupportResource,
} from './src/shared/siteSchema.ts';
import type {
  ClientProfile,
  ClientReview,
  ClientWalletTransaction,
  OrderLineItem,
  PartnerSupportResource,
  PaymentMethodType,
  PaymentPortalItem,
  PortalCreditTransaction,
  ProductItem,
  SalesOrder,
  SavedPaymentCard,
  SiteConfig,
  SupportTicket,
  TicketStatus,
} from './src/shared/siteSchema.ts';
import {
  DEFAULT_STUDENT_SYSTEM,
  normalizeStudentSystem,
} from './src/shared/studentSchema.ts';
import type { StudentSystemState } from './src/shared/studentSchema.ts';
import {
  ALL_PORTAL_TAB_KEYS,
  createFullTabMap,
  DEFAULT_ROLE_PERMISSIONS,
  DEFAULT_SECURITY_STATE,
  normalizeSecurityState,
  normalizeTabRule,
  resolveEffectiveTabPermissions,
  syncLegacyFlagsFromTabs,
} from './src/shared/securitySchema.ts';
import type {
  BackupSnapshotMeta,
  PortalTabKey,
  RolePermissionSet,
  SecurityRole,
  SecuritySettingsConfig,
  SecurityState,
  SecurityUserCredentialRecord,
  TabPermissionRule,
} from './src/shared/securitySchema.ts';
import {
  buildOtpAuthUri,
  createBackupSnapshotOnDisk,
  createCaptchaChallenge,
  decryptSensitiveText,
  deleteBackupSnapshotOnDisk,
  encryptSensitiveText,
  generateApiToken,
  generateTotpSecretBase32,
  getRolePermissions,
  getServerDiagnostics,
  hashApiToken,
  inspectRequestWithWaf,
  normalizeClientIp,
  readBackupSnapshotFromDisk,
  recordSecurityEvent,
  resolveOrCreatePersistentKey,
  runDiskMalwareScan,
  runVulnerabilityScan,
  sanitizeSecurityStateForClient,
  scanBufferForMalwareSignatures,
  toPublicSecurityUser,
  verifyCaptchaChallenge,
  verifyTotpCode,
} from './src/server/securityEngine.ts';

interface AdminCredentialRecord {
  adminName: string;
  salt: string;
  hash: string;
  claimedAt: string;
}

interface ClientRecord extends ClientProfile {
  salt: string;
  hash: string;
}

interface PortalStore {
  adminCredential: AdminCredentialRecord | null;
  clients: ClientRecord[];
  siteConfig: SiteConfig;
  tickets: SupportTicket[];
  orders: SalesOrder[];
  reviews: ClientReview[];
  studentSystem: StudentSystemState;
  security: SecurityState;
}

const PORT = 3000;
const DATA_DIR = path.resolve(process.cwd(), 'data');
const STORE_PATH = path.resolve(DATA_DIR, 'portal-store.json');
const UPLOADS_DIR = path.resolve(DATA_DIR, 'uploads');
const BACKUPS_DIR = path.resolve(DATA_DIR, 'backups');

// Verify paths stay strictly inside DATA_DIR
if (
  !STORE_PATH.startsWith(DATA_DIR + path.sep) ||
  !UPLOADS_DIR.startsWith(DATA_DIR + path.sep) ||
  !BACKUPS_DIR.startsWith(DATA_DIR + path.sep)
) {
  throw new Error('Invalid store path resolution');
}

const PERSISTENT_ENCRYPTION_KEY = resolveOrCreatePersistentKey(DATA_DIR);

const SESSION_SECRET_KEY = (() => {
  const envSecret = process.env.SESSION_SECRET?.trim();
  if (envSecret && envSecret.length >= 16) {
    return crypto.createHash('sha256').update(envSecret).digest();
  }
  return PERSISTENT_ENCRYPTION_KEY;
})();

const loginAttempts = new Map<string, { count: number; resetAt: number }>();
const ipMinuteRates = new Map<string, { count: number; resetAt: number }>();
const ipBurstRates = new Map<string, { count: number; resetAt: number }>();
const ipIdsStrikes = new Map<string, { count: number; resetAt: number }>();
const pending2faSecrets = new Map<string, { secret: string; exp: number }>();

function ensureStore(): PortalStore {
  if (!fs.existsSync(DATA_DIR)) {
    fs.mkdirSync(DATA_DIR, { recursive: true });
  }
  if (!fs.existsSync(UPLOADS_DIR)) {
    fs.mkdirSync(UPLOADS_DIR, { recursive: true });
  }
  if (!fs.existsSync(BACKUPS_DIR)) {
    fs.mkdirSync(BACKUPS_DIR, { recursive: true });
  }
  if (!fs.existsSync(STORE_PATH)) {
    const initial: PortalStore = {
      adminCredential: null,
      clients: [],
      siteConfig: structuredClone(DEFAULT_SITE_CONFIG),
      tickets: structuredClone(INITIAL_SEED_TICKETS),
      orders: [],
      reviews: [],
      studentSystem: structuredClone(DEFAULT_STUDENT_SYSTEM),
      security: structuredClone(DEFAULT_SECURITY_STATE),
    };
    fs.writeFileSync(STORE_PATH, JSON.stringify(initial, null, 2), 'utf8');
    return initial;
  }

  try {
    const raw = fs.readFileSync(STORE_PATH, 'utf8');
    const parsed = JSON.parse(raw) as Partial<PortalStore>;
    const legacySeedIds = new Set(['seed-1', 'seed-2', 'seed-3']);
    const loadedTickets = Array.isArray(parsed.tickets)
      ? parsed.tickets.filter((t) => !legacySeedIds.has(t.id))
      : [];
    const loadedOrders = Array.isArray(parsed.orders) ? parsed.orders : [];
    const rawConfig = parsed.siteConfig ?? structuredClone(DEFAULT_SITE_CONFIG);
    const normalizedSocialLinks = Array.isArray(rawConfig.socialLinks)
      ? rawConfig.socialLinks.map((item) => ({
          ...item,
          platform: (item.platform ?? item.id) as SiteConfig['socialLinks'][number]['platform'],
        }))
      : structuredClone(DEFAULT_SITE_CONFIG.socialLinks);
    const normalizedProducts = Array.isArray(rawConfig.products)
      ? rawConfig.products
      : structuredClone(DEFAULT_SITE_CONFIG.products);
    let normalizedPaymentPortals = Array.isArray(rawConfig.paymentPortals)
      ? rawConfig.paymentPortals
      : structuredClone(DEFAULT_SITE_CONFIG.paymentPortals);

    let upgradedPortals = false;
    const hasLegacyMobile = normalizedPaymentPortals.some(
      (p) => p.id === 'pay-mobile-banking'
    );
    const hasWalletPair = normalizedPaymentPortals.some(
      (p) => p.id === 'pay-esewa-wallet' || p.id === 'pay-khalti-ime'
    );
    if (hasLegacyMobile && !hasWalletPair) {
      const esewaDefault = DEFAULT_SITE_CONFIG.paymentPortals.find(
        (p) => p.id === 'pay-esewa-wallet'
      );
      const khaltiDefault = DEFAULT_SITE_CONFIG.paymentPortals.find(
        (p) => p.id === 'pay-khalti-ime'
      );
      normalizedPaymentPortals = normalizedPaymentPortals.flatMap((p) =>
        p.id === 'pay-mobile-banking' && esewaDefault && khaltiDefault
          ? [structuredClone(esewaDefault), structuredClone(khaltiDefault)]
          : [p]
      );
      normalizedPaymentPortals = normalizedPaymentPortals.map((p) =>
        p.id === 'pay-card-gateway' && p.label === 'Debit & Credit Card'
          ? { ...p, label: 'Credit/Debit Card', providerName: 'Credit/Debit Card' }
          : p
      );
      upgradedPortals = true;
    }

    const mergedPartners = Array.isArray(rawConfig.about?.partners)
      ? rawConfig.about.partners
      : structuredClone(DEFAULT_SITE_CONFIG.about.partners);
    const mergedPartnerLinks: PartnerSupportResource[] = mergedPartners
      .map((partner) =>
        resolvePartnerSupportResource(partner, rawConfig.about?.partnerLinks)
      )
      .filter((item): item is PartnerSupportResource => Boolean(item));

    const mergedSiteConfig: SiteConfig = {
      ...structuredClone(DEFAULT_SITE_CONFIG),
      ...rawConfig,
      about: {
        ...structuredClone(DEFAULT_SITE_CONFIG.about),
        ...(rawConfig.about ?? {}),
        partners: mergedPartners,
        partnerLinks: mergedPartnerLinks,
      },
      navigation: {
        showSales: rawConfig.navigation?.showSales !== false,
        showClientLogin: rawConfig.navigation?.showClientLogin !== false,
        showAdminPortal: rawConfig.navigation?.showAdminPortal !== false,
      },
      socialLinks: normalizedSocialLinks,
      products: normalizedProducts,
      paymentPortals: normalizedPaymentPortals,
    };
    const loadedClients = Array.isArray(parsed.clients) ? parsed.clients : [];
    const loadedReviews = Array.isArray(parsed.reviews) ? parsed.reviews : [];
    const loadedStudentSystem = normalizeStudentSystem(parsed.studentSystem);
    const loadedSecurity = normalizeSecurityState(parsed.security);
    const loaded: PortalStore = {
      adminCredential: parsed.adminCredential ?? null,
      clients: loadedClients,
      siteConfig: mergedSiteConfig,
      tickets: loadedTickets,
      orders: loadedOrders,
      reviews: loadedReviews,
      studentSystem: loadedStudentSystem,
      security: loadedSecurity,
    };
    if (
      (Array.isArray(parsed.tickets) && loadedTickets.length !== parsed.tickets.length) ||
      !Array.isArray(rawConfig.socialLinks) ||
      !Array.isArray(rawConfig.products) ||
      !Array.isArray(rawConfig.paymentPortals) ||
      !Array.isArray(parsed.orders) ||
      !Array.isArray(parsed.clients) ||
      !Array.isArray(parsed.reviews) ||
      !parsed.studentSystem ||
      !parsed.security ||
      upgradedPortals
    ) {
      saveStore(loaded);
    }
    return loaded;
  } catch {
    const fallback: PortalStore = {
      adminCredential: null,
      clients: [],
      siteConfig: structuredClone(DEFAULT_SITE_CONFIG),
      tickets: structuredClone(INITIAL_SEED_TICKETS),
      orders: [],
      reviews: [],
      studentSystem: structuredClone(DEFAULT_STUDENT_SYSTEM),
      security: structuredClone(DEFAULT_SECURITY_STATE),
    };
    fs.writeFileSync(STORE_PATH, JSON.stringify(fallback, null, 2), 'utf8');
    return fallback;
  }
}

function saveStore(store: PortalStore): void {
  if (!fs.existsSync(DATA_DIR)) {
    fs.mkdirSync(DATA_DIR, { recursive: true });
  }
  const tmpPath = path.resolve(DATA_DIR, `portal-store.${process.pid}.tmp`);
  fs.writeFileSync(tmpPath, JSON.stringify(store, null, 2), 'utf8');
  fs.renameSync(tmpPath, STORE_PATH);
}

let store: PortalStore = ensureStore();

function hashPassword(password: string, saltHex?: string): { salt: string; hash: string } {
  const salt = saltHex ?? crypto.randomBytes(16).toString('hex');
  const derived = crypto.scryptSync(password, salt, 64).toString('hex');
  return { salt, hash: derived };
}

function verifyScryptPassword(
  password: string,
  record: { salt: string; hash: string }
): boolean {
  const derived = crypto.scryptSync(password, record.salt, 64);
  const storedBuf = Buffer.from(record.hash, 'hex');
  if (derived.length !== storedBuf.length) return false;
  return crypto.timingSafeEqual(derived, storedBuf);
}

function verifyEnvPasscode(candidate: string, envPasscode: string): boolean {
  const a = crypto.createHash('sha256').update(candidate).digest();
  const b = crypto.createHash('sha256').update(envPasscode).digest();
  return crypto.timingSafeEqual(a, b);
}

interface SessionPayload {
  sub: string;
  adminName: string;
  username: string;
  role: SecurityRole;
  userId?: string;
  exp: number;
}

interface ClientSessionPayload {
  sub: 'client_account';
  clientId: string;
  exp: number;
}

function getSessionTtlMs(): number {
  const hours = Math.max(1, Math.min(72, Number(store.security.settings.sessionTtlHours || 8)));
  return hours * 60 * 60 * 1000;
}

function roundCurrency(value: unknown): number {
  const num = Number(value);
  if (!Number.isFinite(num) || num < 0) return 0;
  return Math.round(num * 100) / 100;
}

function toPublicClient(record: ClientRecord): ClientProfile {
  return {
    id: record.id,
    clientCode: record.clientCode,
    fullName: record.fullName,
    email: record.email,
    phone: record.phone,
    company: record.company || '',
    deliveryAddress: record.deliveryAddress || '',
    notes: record.notes || '',
    walletBalance: roundCurrency(record.walletBalance ?? 0),
    walletTransactions: Array.isArray(record.walletTransactions)
      ? record.walletTransactions
      : [],
    savedCards: Array.isArray(record.savedCards) ? record.savedCards : [],
    createdAt: record.createdAt,
    updatedAt: record.updatedAt,
    lastLoginAt: record.lastLoginAt,
  };
}

function isEmptyUnpaidOrder(order: SalesOrder): boolean {
  if (!Array.isArray(order.items) || order.items.length === 0) return true;
  const paymentStatus = order.paymentStatus ?? 'awaiting_payment';
  return !order.paidAt && !order.paymentReference && paymentStatus === 'awaiting_payment';
}

function signSessionToken(
  adminName: string,
  username = 'admin',
  role: SecurityRole = 'super_admin',
  userId?: string
): { token: string; expiresAt: number } {
  const expiresAt = Date.now() + getSessionTtlMs();
  const payload: SessionPayload = {
    sub: 'portal_admin',
    adminName,
    username,
    role,
    userId,
    exp: expiresAt,
  };
  const encoded = Buffer.from(JSON.stringify(payload), 'utf8').toString('base64url');
  const sig = crypto
    .createHmac('sha256', SESSION_SECRET_KEY)
    .update(encoded)
    .digest('base64url');
  return { token: `${encoded}.${sig}`, expiresAt };
}

function signClientToken(clientId: string): { token: string; expiresAt: number } {
  const expiresAt = Date.now() + getSessionTtlMs();
  const payload: ClientSessionPayload = {
    sub: 'client_account',
    clientId,
    exp: expiresAt,
  };
  const encoded = Buffer.from(JSON.stringify(payload), 'utf8').toString('base64url');
  const sig = crypto
    .createHmac('sha256', SESSION_SECRET_KEY)
    .update(encoded)
    .digest('base64url');
  return { token: `${encoded}.${sig}`, expiresAt };
}

function verifyTokenSignature<T extends { sub: string; exp: number }>(
  authHeader?: string
): T | null {
  if (!authHeader || !authHeader.startsWith('Bearer ')) return null;
  const token = authHeader.slice(7).trim();
  const parts = token.split('.');
  if (parts.length !== 2) return null;
  const [encoded, providedSig] = parts;
  if (!encoded || !providedSig) return null;

  const expectedSig = crypto
    .createHmac('sha256', SESSION_SECRET_KEY)
    .update(encoded)
    .digest('base64url');

  const a = Buffer.from(providedSig, 'utf8');
  const b = Buffer.from(expectedSig, 'utf8');
  if (a.length !== b.length || !crypto.timingSafeEqual(a, b)) {
    return null;
  }

  try {
    const parsed = JSON.parse(
      Buffer.from(encoded, 'base64url').toString('utf8')
    ) as T;
    if (!parsed || typeof parsed.exp !== 'number' || parsed.exp < Date.now()) {
      return null;
    }
    return parsed;
  } catch {
    return null;
  }
}

function verifySessionToken(authHeader?: string): SessionPayload | null {
  if (!authHeader || !authHeader.startsWith('Bearer ')) return null;
  const raw = authHeader.slice(7).trim();

  // Support scoped API Bearer tokens (abit_...)
  if (raw.startsWith('abit_')) {
    const candidateHash = hashApiToken(raw);
    const tokenRec = store.security.apiTokens.find(
      (t) =>
        !t.revoked &&
        new Date(t.expiresAt).getTime() > Date.now() &&
        t.tokenHash === candidateHash
    );
    if (!tokenRec) return null;
    tokenRec.lastUsedAt = new Date().toISOString();
    return {
      sub: 'api_token',
      adminName: `API: ${tokenRec.name}`,
      username: tokenRec.prefix,
      role: tokenRec.role,
      exp: new Date(tokenRec.expiresAt).getTime(),
    };
  }

  const parsed = verifyTokenSignature<SessionPayload>(authHeader);
  if (!parsed || parsed.sub !== 'portal_admin' || !parsed.adminName) {
    return null;
  }
  if (parsed.userId) {
    const user = store.security.users.find((u) => u.id === parsed.userId);
    if (!user || user.status !== 'active') return null;
  }
  return {
    ...parsed,
    username: parsed.username || 'admin',
    role: parsed.role || 'super_admin',
  };
}

function verifyClientToken(authHeader?: string): ClientSessionPayload | null {
  const parsed = verifyTokenSignature<ClientSessionPayload>(authHeader);
  if (!parsed || parsed.sub !== 'client_account' || typeof parsed.clientId !== 'string') {
    return null;
  }
  return parsed;
}

function resolveSessionTabPermissions(
  session: SessionPayload
): Record<PortalTabKey, TabPermissionRule> {
  // Primary Root Super Admin account retains full View/Read/Write across all portal tabs
  if (!session.userId && session.role === 'super_admin' && session.sub !== 'api_token') {
    return createFullTabMap();
  }
  const rolePerms = getRolePermissions(store.security.settings, session.role);
  const user = session.userId
    ? store.security.users.find((u) => u.id === session.userId)
    : undefined;
  return resolveEffectiveTabPermissions(rolePerms, user);
}

function logTabAccessDenied(
  req: express.Request,
  session: SessionPayload,
  description: string
): void {
  recordSecurityEvent(
    store.security,
    {
      category: 'ids',
      severity: 'warning',
      actor: session.username || session.adminName,
      role: session.role,
      ip: normalizeClientIp(req.ip),
      action: description,
      details: `${req.method} ${req.originalUrl} blocked by RBAC.`,
    },
    {
      type: 'suspicious_activity',
      title: 'Unauthorized Role Access Attempt',
      message: `${session.adminName} (${session.role}) — ${description}.`,
    }
  );
  saveStore(store);
}

function requireTabAccess(tab: PortalTabKey, action: 'view' | 'read' | 'write') {
  return (
    req: express.Request,
    res: express.Response,
    next: express.NextFunction
  ): void => {
    const session = verifySessionToken(req.headers.authorization);
    if (!session) {
      res.status(401).json({ error: 'Authentication required. Please sign in to the portal.' });
      return;
    }
    if (session.sub === 'api_token' && store.security.settings.enforceApiAuth) {
      const perms = getRolePermissions(store.security.settings, session.role);
      if (!perms.apiAccess) {
        res.status(403).json({ error: 'API access permission denied for this token role.' });
        return;
      }
    }
    const tabPerms = resolveSessionTabPermissions(session);
    const rule = tabPerms[tab];
    const allowed =
      action === 'view' ? rule.view : action === 'read' ? rule.read : rule.write;
    if (!allowed) {
      logTabAccessDenied(req, session, `Denied ${action.toUpperCase()} access to "${tab}" tab`);
      res.status(403).json({
        error: `Access denied: ${action.toUpperCase()} permission for the "${tab}" tab is required.`,
      });
      return;
    }
    const extendedReq = req as express.Request & {
      adminSession?: SessionPayload;
      tabAccess?: TabPermissionRule;
    };
    extendedReq.adminSession = session;
    extendedReq.tabAccess = rule;
    next();
  };
}

function requireAnyTabAction(tabs: PortalTabKey[], action: 'view' | 'read' | 'write') {
  return (
    req: express.Request,
    res: express.Response,
    next: express.NextFunction
  ): void => {
    const session = verifySessionToken(req.headers.authorization);
    if (!session) {
      res.status(401).json({ error: 'Authentication required. Please sign in to the portal.' });
      return;
    }
    if (session.sub === 'api_token' && store.security.settings.enforceApiAuth) {
      const perms = getRolePermissions(store.security.settings, session.role);
      if (!perms.apiAccess) {
        res.status(403).json({ error: 'API access permission denied for this token role.' });
        return;
      }
    }
    const tabPerms = resolveSessionTabPermissions(session);
    const allowed = tabs.some((tab) => {
      const rule = tabPerms[tab];
      return action === 'view' ? rule.view : action === 'read' ? rule.read : rule.write;
    });
    if (!allowed) {
      logTabAccessDenied(
        req,
        session,
        `Denied ${action.toUpperCase()} access across [${tabs.join(', ')}]`
      );
      res.status(403).json({
        error: `Access denied: ${action.toUpperCase()} permission is required for this resource.`,
      });
      return;
    }
    (req as express.Request & { adminSession?: SessionPayload }).adminSession = session;
    next();
  };
}

function requirePermission(requiredPerm?: keyof RolePermissionSet) {
  return (
    req: express.Request,
    res: express.Response,
    next: express.NextFunction
  ): void => {
    const session = verifySessionToken(req.headers.authorization);
    if (!session) {
      res.status(401).json({ error: 'Authentication required. Please sign in to the portal.' });
      return;
    }
    if (session.sub === 'api_token' && store.security.settings.enforceApiAuth) {
      const perms = getRolePermissions(store.security.settings, session.role);
      if (!perms.apiAccess) {
        res.status(403).json({ error: 'API access permission denied for this token role.' });
        return;
      }
    }
    if (requiredPerm) {
      const perms = getRolePermissions(store.security.settings, session.role);
      if (!perms[requiredPerm]) {
        logTabAccessDenied(req, session, `Denied access to ${requiredPerm}`);
        res.status(403).json({
          error: `Role permission "${requiredPerm}" is required for this action.`,
        });
        return;
      }
    }
    (req as express.Request & { adminSession?: SessionPayload }).adminSession = session;
    next();
  };
}

function requireClient(
  req: express.Request,
  res: express.Response,
  next: express.NextFunction
): void {
  const session = verifyClientToken(req.headers.authorization);
  if (!session) {
    res.status(401).json({ error: 'Please sign in to your client account.' });
    return;
  }
  const client = store.clients.find((c) => c.id === session.clientId);
  if (!client) {
    res.status(401).json({ error: 'Client account session invalid. Please sign in again.' });
    return;
  }
  (req as express.Request & { clientRecord?: ClientRecord }).clientRecord = client;
  next();
}

function checkRateLimit(ip: string): boolean {
  const now = Date.now();
  const maxAttempts = Math.max(3, Math.min(30, Number(store.security.settings.maxLoginAttempts || 8)));
  const lockoutMs = Math.max(1, Math.min(120, Number(store.security.settings.lockoutMinutes || 15))) * 60 * 1000;
  const entry = loginAttempts.get(ip);
  if (!entry || entry.resetAt < now) {
    loginAttempts.set(ip, { count: 1, resetAt: now + lockoutMs });
    return true;
  }
  if (entry.count >= maxAttempts) {
    return false;
  }
  entry.count += 1;
  return true;
}

function resetFailedLoginCounter(ip: string): void {
  loginAttempts.delete(ip);
}

function sanitizeString(value: unknown, maxLen: number): string {
  if (typeof value !== 'string') return '';
  return value.trim().slice(0, maxLen);
}

function normalizeProductInput(
  input: unknown,
  existingId?: string
): { ok: true; value: ProductItem } | { ok: false; error: string } {
  if (!input || typeof input !== 'object') {
    return { ok: false, error: 'Invalid product payload.' };
  }
  const raw = input as Partial<ProductItem>;
  const name = sanitizeString(raw.name, 140);
  if (name.length < 2) {
    return { ok: false, error: 'Product name must be at least 2 characters.' };
  }
  const category = sanitizeString(raw.category, 80) || 'IT Hardware';
  const priceNum = Number(raw.price);
  if (!Number.isFinite(priceNum) || priceNum < 0) {
    return { ok: false, error: `Product "${name}" requires a valid non-negative price.` };
  }
  const costNum = Number(raw.costPrice ?? 0);
  if (!Number.isFinite(costNum) || costNum < 0) {
    return { ok: false, error: `Product "${name}" requires a valid cost price.` };
  }
  const stockNum = Math.max(0, Math.floor(Number(raw.stockQuantity ?? 0) || 0));
  const image = sanitizeString(raw.image, 500);
  if (image && !isSafeAssetOrUrl(image)) {
    return { ok: false, error: `Product "${name}" uses an unsupported image URL.` };
  }

  const specs = Array.isArray(raw.specifications)
    ? raw.specifications
        .map((s) => ({
          key: sanitizeString(s?.key, 80),
          value: sanitizeString(s?.value, 180),
        }))
        .filter((s) => s.key.length > 0 || s.value.length > 0)
    : [];

  return {
    ok: true,
    value: {
      id: existingId || sanitizeString(raw.id, 80) || `prod-${crypto.randomUUID().slice(0, 8)}`,
      name,
      category,
      price: Math.round(priceNum * 100) / 100,
      unit: sanitizeString(raw.unit, 40) || '/ Unit',
      image,
      imageAlt: sanitizeString(raw.imageAlt, 160) || name,
      shortSummary: sanitizeString(raw.shortSummary, 240),
      inStock: raw.inStock !== false,
      visibleOnSales: raw.visibleOnSales !== false,
      sku: sanitizeString(raw.sku, 80) || `AB-${crypto.randomInt(1000, 9999)}`,
      costPrice: Math.round(costNum * 100) / 100,
      stockQuantity: stockNum,
      supplier: sanitizeString(raw.supplier, 140),
      warranty: sanitizeString(raw.warranty, 140),
      specifications: specs,
      internalNotes: sanitizeString(raw.internalNotes, 1000),
      updatedAt: new Date().toISOString(),
    },
  };
}

function normalizePaymentPortalInput(
  input: unknown,
  existingId?: string
): { ok: true; value: PaymentPortalItem } | { ok: false; error: string } {
  if (!input || typeof input !== 'object') {
    return { ok: false, error: 'Invalid payment portal payload.' };
  }
  const raw = input as Partial<PaymentPortalItem>;
  const type: PaymentMethodType =
    raw.type === 'mobile_banking' || raw.type === 'bank_transfer' || raw.type === 'card'
      ? raw.type
      : 'mobile_banking';
  const label = sanitizeString(raw.label, 120);
  if (label.length < 2) {
    return { ok: false, error: 'Payment portal label is required.' };
  }
  const qrImage = sanitizeString(raw.qrImage, 500);
  if (qrImage && !isSafeAssetOrUrl(qrImage)) {
    return { ok: false, error: `Payment portal "${label}" has an invalid QR image path or URL.` };
  }
  const checkoutUrl = sanitizeString(raw.checkoutUrl, 500);
  if (checkoutUrl && !isSafeExternalUrl(checkoutUrl)) {
    return {
      ok: false,
      error: `Payment portal "${label}" checkout link must start with https:// or http://.`,
    };
  }

  const resolvedId =
    existingId || sanitizeString(raw.id, 80) || `pay-${crypto.randomUUID().slice(0, 8)}`;
  const existingPortal = store?.siteConfig?.paymentPortals?.find((p) => p.id === resolvedId);

  return {
    ok: true,
    value: {
      id: resolvedId,
      type,
      label,
      providerName: sanitizeString(raw.providerName, 140),
      accountName: sanitizeString(raw.accountName, 140),
      accountNumber: sanitizeString(raw.accountNumber, 140),
      branchOrCode: sanitizeString(raw.branchOrCode, 140),
      qrImage,
      checkoutUrl,
      instructions: sanitizeString(raw.instructions, 600),
      enabled: raw.enabled !== false,
      creditedBalance: existingPortal
        ? roundCurrency(existingPortal.creditedBalance ?? 0)
        : roundCurrency(raw.creditedBalance ?? 0),
      creditLedger: existingPortal
        ? Array.isArray(existingPortal.creditLedger)
          ? existingPortal.creditLedger
          : []
        : Array.isArray(raw.creditLedger)
          ? raw.creditLedger
          : [],
    },
  };
}

function validateSiteConfig(input: unknown): { ok: true; value: SiteConfig } | { ok: false; error: string } {
  if (!input || typeof input !== 'object') {
    return { ok: false, error: 'Invalid configuration payload.' };
  }
  const cfg = input as SiteConfig;

  if (!cfg.brand || typeof cfg.brand.name !== 'string' || cfg.brand.name.trim().length < 2) {
    return { ok: false, error: 'Brand name is required.' };
  }
  if (!cfg.hero || typeof cfg.hero.headline !== 'string' || cfg.hero.headline.trim().length < 3) {
    return { ok: false, error: 'Hero headline is required.' };
  }
  if (!isSafeAssetOrUrl(cfg.hero.image)) {
    return { ok: false, error: 'Hero image URL uses an unsupported scheme.' };
  }
  if (!Array.isArray(cfg.services) || cfg.services.length === 0) {
    return { ok: false, error: 'At least one service item is required.' };
  }
  for (const s of cfg.services) {
    if (!s.title?.trim()) return { ok: false, error: 'Every service must have a title.' };
    if (!isSafeAssetOrUrl(s.image)) {
      return { ok: false, error: `Service "${s.title}" has an invalid image URL.` };
    }
  }
  if (!Array.isArray(cfg.projects)) {
    return { ok: false, error: 'Projects list must be an array.' };
  }
  for (const p of cfg.projects) {
    if (!p.title?.trim()) return { ok: false, error: 'Every project must have a title.' };
    if (!isSafeAssetOrUrl(p.image)) {
      return { ok: false, error: `Project "${p.title}" has an invalid image URL.` };
    }
  }
  if (!Array.isArray(cfg.pricing) || cfg.pricing.length === 0) {
    return { ok: false, error: 'At least one pricing plan is required.' };
  }
  if (!Array.isArray(cfg.testimonials)) {
    return { ok: false, error: 'Testimonials list must be an array.' };
  }
  if (!Array.isArray(cfg.socialLinks)) {
    return { ok: false, error: 'Social links list must be an array.' };
  }
  for (const link of cfg.socialLinks) {
    if (!link.label?.trim()) {
      return { ok: false, error: 'Every social media item must have a label.' };
    }
    if (link.url.trim() && !isSafeExternalUrl(link.url)) {
      return {
        ok: false,
        error: `${link.label} URL must start with https:// or http://.`,
      };
    }
  }

  const rawProducts = Array.isArray(cfg.products) ? cfg.products : store.siteConfig.products;
  const validatedProducts: ProductItem[] = [];
  for (const p of rawProducts) {
    const check = normalizeProductInput(p, p?.id);
    if (!check.ok) {
      return { ok: false, error: check.error };
    }
    validatedProducts.push(check.value);
  }
  cfg.products = validatedProducts;

  const rawPortals = Array.isArray(cfg.paymentPortals)
    ? cfg.paymentPortals
    : store.siteConfig.paymentPortals;
  const validatedPortals: PaymentPortalItem[] = [];
  for (const portal of rawPortals) {
    const check = normalizePaymentPortalInput(portal, portal?.id);
    if (!check.ok) {
      return { ok: false, error: check.error };
    }
    validatedPortals.push(check.value);
  }
  cfg.testimonials = cfg.testimonials.map((t) => ({
    ...t,
    rating: clampReviewRating(t.rating, 7),
  }));
  cfg.paymentPortals = validatedPortals;
  const rawPartners = Array.isArray(cfg.about?.partners)
    ? cfg.about.partners.map((p) => sanitizeString(p, 80)).filter(Boolean)
    : structuredClone(DEFAULT_SITE_CONFIG.about.partners);
  const incomingPartnerLinks = Array.isArray(cfg.about?.partnerLinks)
    ? cfg.about.partnerLinks
    : [];
  for (const link of incomingPartnerLinks) {
    const rawUrl = sanitizeString(link?.supportUrl, 400);
    if (rawUrl && !isSafeExternalUrl(rawUrl)) {
      return {
        ok: false,
        error: `${sanitizeString(link?.name, 60) || 'Partner'} support URL must start with https:// or http://.`,
      };
    }
  }
  const normalizedPartnerLinks: PartnerSupportResource[] = rawPartners
    .map((partner) => resolvePartnerSupportResource(partner, incomingPartnerLinks))
    .filter((item): item is PartnerSupportResource => Boolean(item));
  cfg.about = {
    ...cfg.about,
    partners: rawPartners,
    partnerLinks: normalizedPartnerLinks,
  };
  cfg.navigation = {
    showSales: cfg.navigation?.showSales !== false,
    showClientLogin: cfg.navigation?.showClientLogin !== false,
    showAdminPortal: cfg.navigation?.showAdminPortal !== false,
  };

  return { ok: true, value: cfg };
}

function detectImageExtension(buffer: Buffer, mimeType: string): string | null {
  if (buffer.length < 12) return null;
  // PNG: 89 50 4E 47 0D 0A 1A 0A
  if (
    mimeType === 'image/png' &&
    buffer[0] === 0x89 &&
    buffer[1] === 0x50 &&
    buffer[2] === 0x4e &&
    buffer[3] === 0x47
  ) {
    return '.png';
  }
  // JPEG: FF D8 FF
  if (
    (mimeType === 'image/jpeg' || mimeType === 'image/jpg') &&
    buffer[0] === 0xff &&
    buffer[1] === 0xd8 &&
    buffer[2] === 0xff
  ) {
    return '.jpg';
  }
  // WEBP: RIFF....WEBP
  if (
    mimeType === 'image/webp' &&
    buffer.subarray(0, 4).toString('ascii') === 'RIFF' &&
    buffer.subarray(8, 12).toString('ascii') === 'WEBP'
  ) {
    return '.webp';
  }
  return null;
}

async function startServer() {
  const app = express();

  // Dynamic HTTP Security Headers, HTTPS/HSTS Policy & Banner Suppression
  app.use((req, res, next) => {
    const s = store.security.settings;
    if (s.hideServerBanner) {
      app.disable('x-powered-by');
      res.removeHeader('X-Powered-By');
    } else {
      app.enable('x-powered-by');
    }

    if (
      process.env.NODE_ENV === 'production' &&
      s.httpsRedirectEnabled &&
      req.headers['x-forwarded-proto'] === 'http'
    ) {
      const forwardedHost = String(req.headers['x-forwarded-host'] || '')
        .split(',')[0]
        .trim();
      const host = forwardedHost || req.headers.host;
      if (host) {
        res.redirect(301, `https://${host}${req.originalUrl}`);
        return;
      }
    }

    if (s.hstsEnabled) {
      const maxAgeSec = Math.max(1, Number(s.hstsMaxAgeDays || 365)) * 86400;
      res.setHeader('Strict-Transport-Security', `max-age=${maxAgeSec}; includeSubDomains`);
    }

    res.setHeader('X-Content-Type-Options', 'nosniff');
    res.setHeader('Referrer-Policy', 'strict-origin-when-cross-origin');
    res.setHeader('Permissions-Policy', 'camera=(), microphone=(), geolocation=()');

    if (s.xssProtectionHeaders) {
      res.setHeader('X-XSS-Protection', '1; mode=block');
      res.setHeader(
        'Content-Security-Policy',
        "default-src 'self' https: data: blob:; script-src 'self' 'unsafe-inline' 'unsafe-eval'; style-src 'self' 'unsafe-inline' https://fonts.googleapis.com; font-src 'self' https://fonts.gstatic.com data:; img-src 'self' data: blob: https: http:; connect-src 'self' ws: wss: https: http:;"
      );
    }
    next();
  });

  app.use(express.json({ limit: '6mb' }));

  // Firewall, IP Filter, Rate Limiting, DDoS Burst Guard, CSRF Origin Check, WAF & IDS on /api/*
  app.use('/api', (req, res, next) => {
    const s = store.security.settings;
    const ip = normalizeClientIp(req.ip);
    const now = Date.now();

    if (s.blockedIps.includes(ip) && !req.path.startsWith('/admin/security/firewall')) {
      recordSecurityEvent(store.security, {
        category: 'firewall',
        severity: 'warning',
        actor: ip,
        role: 'external',
        ip,
        action: 'Blocked IP rejected',
        details: `${req.method} ${req.originalUrl}`,
      });
      res.status(403).json({ error: 'Access denied by Firewall IP policy.' });
      return;
    }

    if (s.allowedIps.length > 0 && !s.allowedIps.includes(ip) && ip !== '127.0.0.1') {
      res.status(403).json({ error: 'IP address not present in Firewall allowlist.' });
      return;
    }

    if (s.csrfOriginCheckEnabled && ['POST', 'PUT', 'PATCH', 'DELETE'].includes(req.method)) {
      const origin = req.headers.origin;
      const forwardedHosts = String(req.headers['x-forwarded-host'] || '')
        .split(',')
        .map((h) => h.trim())
        .filter(Boolean);
      const validHosts = new Set([req.headers.host, ...forwardedHosts].filter(Boolean));
      if (origin && validHosts.size > 0) {
        try {
          const originHost = new URL(origin).host;
          if (!validHosts.has(originHost)) {
            recordSecurityEvent(
              store.security,
              {
                category: 'ids',
                severity: 'critical',
                actor: originHost,
                role: 'external',
                ip,
                action: 'Cross-origin CSRF mutation blocked',
                details: `${req.method} ${req.originalUrl} from origin ${originHost}`,
              },
              {
                type: 'suspicious_activity',
                title: 'Cross-Origin CSRF Request Blocked',
                message: `Blocked ${req.method} request from external origin ${originHost}.`,
              }
            );
            saveStore(store);
            res.status(403).json({ error: 'Cross-origin request rejected by CSRF protection.' });
            return;
          }
        } catch {
          res.status(403).json({ error: 'Malformed Origin header.' });
          return;
        }
      }
    }

    if (s.ddosProtectionEnabled) {
      const burstCap = Math.max(10, Number(s.ddosBurstLimitPer10Sec || 60));
      const bEntry = ipBurstRates.get(ip);
      if (!bEntry || bEntry.resetAt < now) {
        ipBurstRates.set(ip, { count: 1, resetAt: now + 10_000 });
      } else {
        bEntry.count += 1;
        if (bEntry.count > burstCap) {
          recordSecurityEvent(
            store.security,
            {
              category: 'firewall',
              severity: 'critical',
              actor: ip,
              role: 'external',
              ip,
              action: 'DDoS burst threshold exceeded',
              details: `${bEntry.count} requests in 10s (cap ${burstCap}).`,
            },
            {
              type: 'suspicious_activity',
              title: 'DDoS Burst Guard Triggered',
              message: `IP ${ip} exceeded ${burstCap} requests in 10 seconds.`,
            }
          );
          res.status(429).json({ error: 'Too many rapid requests. DDoS protection active.' });
          return;
        }
      }
    }

    if (s.rateLimitEnabled) {
      const isApiTokenReq = req.headers.authorization?.startsWith('Bearer abit_') ?? false;
      const limitCap = isApiTokenReq
        ? Math.max(10, Number(s.apiRateLimitPerMin || 120))
        : Math.max(20, Number(s.rateLimitMaxPerMinute || 180));
      const rEntry = ipMinuteRates.get(ip);
      if (!rEntry || rEntry.resetAt < now) {
        ipMinuteRates.set(ip, { count: 1, resetAt: now + 60_000 });
      } else {
        rEntry.count += 1;
        if (rEntry.count > limitCap) {
          res.status(429).json({ error: 'Rate limit exceeded. Please slow down requests.' });
          return;
        }
      }
    }

    if (s.wafEnabled && !req.path.startsWith('/admin/security')) {
      const wafResult = inspectRequestWithWaf(req.originalUrl, req.query, req.body);
      if (wafResult.blocked) {
        const strike = ipIdsStrikes.get(ip);
        const nextCount = !strike || strike.resetAt < now ? 1 : strike.count + 1;
        ipIdsStrikes.set(ip, { count: nextCount, resetAt: now + 15 * 60_000 });

        if (
          s.idsEnabled &&
          s.autoBlockOnIntrusion &&
          nextCount >= Math.max(2, s.intrusionThreshold) &&
          ip !== '127.0.0.1' &&
          !s.blockedIps.includes(ip)
        ) {
          s.blockedIps.push(ip);
        }

        recordSecurityEvent(
          store.security,
          {
            category: 'ids',
            severity: 'critical',
            actor: ip,
            role: 'external',
            ip,
            action: `WAF Blocked: ${wafResult.rule}`,
            details: wafResult.detail,
          },
          {
            type: 'suspicious_activity',
            title: `WAF Shield Blocked ${wafResult.rule}`,
            message: `Blocked malicious payload from ${ip} (${req.method} ${req.originalUrl}).`,
          }
        );
        saveStore(store);
        res.status(403).json({ error: 'Request rejected by Web Application Firewall.' });
        return;
      }
    }

    next();
  });

  // Serve uploaded assets with directory listing disabled & optional private access enforcement
  app.use(
    '/uploads',
    (req, res, next) => {
      if (store.security.settings.privateDocumentAccessOnly && req.query.private === '1') {
        res.status(403).json({ error: 'Private document access requires portal authorization.' });
        return;
      }
      res.setHeader('X-Content-Type-Options', 'nosniff');
      next();
    },
    express.static(UPLOADS_DIR, { dotfiles: 'deny', index: false })
  );

  // Automatic Daily Backup Scheduler
  const runAutoBackupIfDue = () => {
    const s = store.security.settings;
    if (!s.autoDailyBackup) return;
    const lastTs = s.lastBackupAt ? new Date(s.lastBackupAt).getTime() : 0;
    if (Date.now() - lastTs < 24 * 60 * 60 * 1000) return;
    try {
      const { meta } = createBackupSnapshotOnDisk(
        BACKUPS_DIR,
        store as unknown as Record<string, unknown>,
        UPLOADS_DIR,
        {
          scope: 'full',
          createdBy: 'Auto Daily Scheduler',
          automatic: true,
          retentionCount: s.backupRetentionCount || 14,
        }
      );
      store.security.backups.unshift(meta);
      store.security.backups = store.security.backups.slice(
        0,
        Math.max(3, s.backupRetentionCount || 14)
      );
      store.security.settings.lastBackupAt = meta.createdAt;
      recordSecurityEvent(store.security, {
        category: 'backup',
        severity: 'info',
        actor: 'System Scheduler',
        role: 'system',
        ip: '127.0.0.1',
        action: 'Automatic daily backup completed',
        details: `${meta.filename} (${meta.recordSummary})`,
      });
      saveStore(store);
    } catch (err) {
      recordSecurityEvent(
        store.security,
        {
          category: 'backup',
          severity: 'critical',
          actor: 'System Scheduler',
          role: 'system',
          ip: '127.0.0.1',
          action: 'Automatic backup failed',
          details: err instanceof Error ? err.message : 'Unknown disk error',
        },
        {
          type: 'backup_failure',
          title: 'Daily Backup Failed',
          message: 'Automatic scheduled backup could not complete. Inspect disk permissions.',
        }
      );
      saveStore(store);
    }
  };
  runAutoBackupIfDue();
  setInterval(runAutoBackupIfDue, 60 * 60 * 1000);

  // Public site configuration
  app.get('/api/site', (_req, res) => {
    res.json({ siteConfig: store.siteConfig });
  });

  // Public ticket / lead submission
  app.post('/api/tickets', (req, res) => {
    const name = sanitizeString(req.body?.name, 100);
    const email = sanitizeString(req.body?.email, 140);
    const phone = sanitizeString(req.body?.phone, 32);
    const topic = sanitizeString(req.body?.topic, 140) || 'General IT Support';
    const message = sanitizeString(req.body?.message, 2000);
    const source =
      req.body?.source === 'quick_support_modal' ? 'quick_support_modal' : 'contact_form';

    if (name.length < 2) {
      res.status(400).json({ error: 'Please provide your full name.' });
      return;
    }
    if (source === 'contact_form' && !/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email)) {
      res.status(400).json({ error: 'Please provide a valid email address.' });
      return;
    }
    if (phone && !/^[0-9+\-\s()]{7,20}$/.test(phone)) {
      res.status(400).json({ error: 'Please provide a valid phone number.' });
      return;
    }
    if (source === 'contact_form' && message.length < 5) {
      res.status(400).json({ error: 'Please enter a brief description of your request.' });
      return;
    }

    const clientSession = verifyClientToken(req.headers.authorization);
    const now = new Date().toISOString();
    const ticketCode = `AB-${crypto.randomInt(1000, 9999)}`;
    const ticket: SupportTicket = {
      id: crypto.randomUUID(),
      ticketCode,
      clientId: clientSession?.clientId,
      name,
      email,
      phone,
      topic,
      message: message || `Callback requested for ${topic}`,
      source,
      status: 'new',
      internalNotes: '',
      createdAt: now,
      updatedAt: now,
    };

    store.tickets.unshift(ticket);
    if (store.tickets.length > 250) {
      store.tickets = store.tickets.slice(0, 250);
    }
    saveStore(store);

    res.status(201).json({
      ticketCode: ticket.ticketCode,
      createdAt: ticket.createdAt,
    });
  });

  // Auth status check
  app.get('/api/auth/status', (req, res) => {
    const envPasscode = process.env.ADMIN_PASSCODE?.trim();
    const configuredViaEnv = Boolean(envPasscode && envPasscode.length > 0);
    const claimed = Boolean(store.adminCredential);
    const session = verifySessionToken(req.headers.authorization);
    const secSettings = store.security.settings;
    const resolvedRole: SecurityRole = session?.role || 'super_admin';

    res.json({
      configuredViaEnv,
      claimed,
      authenticated: Boolean(session),
      adminName: session?.adminName ?? store.adminCredential?.adminName ?? 'Portal Admin',
      username: session?.username ?? secSettings.adminUsername ?? 'admin',
      role: resolvedRole,
      permissions: session ? getRolePermissions(secSettings, resolvedRole) : undefined,
      tabPermissions: session ? resolveSessionTabPermissions(session) : undefined,
      requireUsernameOnLogin: secSettings.requireUsernameOnLogin || store.security.users.length > 0,
      captchaEnabled: secSettings.captchaEnabled,
      twoFactorEnabled: secSettings.twoFactorEnabled && Boolean(secSettings.twoFactorSecretEnc),
    });
  });

  // CAPTCHA Challenge Generator
  app.get('/api/auth/captcha', (_req, res) => {
    const challenge = createCaptchaChallenge(SESSION_SECRET_KEY);
    res.json(challenge);
  });

  // First-run one-time admin passcode setup (locks once claimed or when ADMIN_PASSCODE env is set)
  app.post('/api/auth/setup', (req, res) => {
    const envPasscode = process.env.ADMIN_PASSCODE?.trim();
    if (envPasscode && envPasscode.length > 0) {
      res.status(409).json({
        error: 'Portal access is already configured.',
      });
      return;
    }
    if (store.adminCredential) {
      res.status(409).json({
        error: 'Portal password has already been set. Please sign in.',
      });
      return;
    }

    const password = typeof req.body?.password === 'string' ? req.body.password : '';
    const adminName = sanitizeString(req.body?.adminName, 80) || 'AB IT Administrator';
    const adminUsername =
      sanitizeString(req.body?.username, 50).toLowerCase() ||
      store.security.settings.adminUsername ||
      'admin';

    if (password.length < 8 || password.length > 128) {
      res.status(400).json({
        error: 'Password must be at least 8 characters.',
      });
      return;
    }

    const { salt, hash } = hashPassword(password);
    store.adminCredential = {
      adminName,
      salt,
      hash,
      claimedAt: new Date().toISOString(),
    };
    store.security.settings.adminUsername = adminUsername;
    recordSecurityEvent(store.security, {
      category: 'auth',
      severity: 'info',
      actor: adminName,
      role: 'super_admin',
      ip: normalizeClientIp(req.ip),
      action: 'Initial portal Super Admin account claimed',
      details: `Username: ${adminUsername}`,
    });
    saveStore(store);

    const { token, expiresAt } = signSessionToken(adminName, adminUsername, 'super_admin');
    res.status(201).json({
      token,
      expiresAt,
      adminName,
      username: adminUsername,
      role: 'super_admin',
      permissions: getRolePermissions(store.security.settings, 'super_admin'),
      tabPermissions: createFullTabMap(),
    });
  });

  // Admin & RBAC portal sign-in (supports Password, Username, CAPTCHA, Attempt Lockout & TOTP 2FA)
  app.post('/api/auth/login', (req, res) => {
    const ip = normalizeClientIp(req.ip);
    const secSettings = store.security.settings;
    if (!checkRateLimit(ip)) {
      recordSecurityEvent(
        store.security,
        {
          category: 'auth',
          severity: 'critical',
          actor: sanitizeString(req.body?.username, 60) || 'unknown',
          role: 'unknown',
          ip,
          action: 'Login brute-force lockout triggered',
          details: `Exceeded ${secSettings.maxLoginAttempts} attempts from ${ip}.`,
        },
        {
          type: 'failed_login',
          title: 'Login Lockout Triggered',
          message: `IP ${ip} locked out for ${secSettings.lockoutMinutes} minutes after repeated failures.`,
        }
      );
      saveStore(store);
      res.status(429).json({
        error: `Too many sign-in attempts. Locked out for ${secSettings.lockoutMinutes} minutes.`,
      });
      return;
    }

    if (secSettings.captchaEnabled) {
      const okCaptcha = verifyCaptchaChallenge(
        req.body?.captchaToken,
        req.body?.captchaAnswer,
        SESSION_SECRET_KEY
      );
      if (!okCaptcha) {
        res.status(400).json({ error: 'CAPTCHA verification failed. Please solve the math challenge.' });
        return;
      }
    }

    const suppliedUsername = sanitizeString(req.body?.username, 60).toLowerCase();
    const password = typeof req.body?.password === 'string' ? req.body.password : '';
    const totpCode = sanitizeString(req.body?.totpCode, 12);

    if (!password) {
      res.status(400).json({ error: 'Please enter your password.' });
      return;
    }

    const primaryUsername = (secSettings.adminUsername || 'admin').toLowerCase();

    // Check RBAC portal users first if a specific non-primary username is given
    if (suppliedUsername && suppliedUsername !== primaryUsername) {
      const rbacUser = store.security.users.find(
        (u) => u.username.toLowerCase() === suppliedUsername
      );
      if (!rbacUser || rbacUser.status !== 'active' || !verifyScryptPassword(password, rbacUser)) {
        recordSecurityEvent(
          store.security,
          {
            category: 'auth',
            severity: 'warning',
            actor: suppliedUsername,
            role: rbacUser?.role ?? 'unknown',
            ip,
            action: 'Failed RBAC sign-in attempt',
            details: rbacUser?.status === 'suspended' ? 'Suspended user login attempt' : 'Invalid password or username',
          },
          {
            type: 'failed_login',
            title: 'Failed Portal Login',
            message: `Failed login attempt for username "${suppliedUsername}" from ${ip}.`,
          }
        );
        saveStore(store);
        res.status(401).json({ error: 'Invalid username or password.' });
        return;
      }

      resetFailedLoginCounter(ip);
      rbacUser.lastLoginAt = new Date().toISOString();
      recordSecurityEvent(
        store.security,
        {
          category: 'auth',
          severity: 'info',
          actor: rbacUser.fullName,
          role: rbacUser.role,
          ip,
          action: 'RBAC portal login succeeded',
          details: `Signed in as ${rbacUser.username} (${rbacUser.role})`,
        },
        {
          type: 'admin_login',
          title: 'Staff Portal Sign-In',
          message: `${rbacUser.fullName} (${rbacUser.role}) signed in from ${ip}.`,
        }
      );
      saveStore(store);

      const { token, expiresAt } = signSessionToken(
        rbacUser.fullName,
        rbacUser.username,
        rbacUser.role,
        rbacUser.id
      );
      const rolePerms = getRolePermissions(secSettings, rbacUser.role);
      res.json({
        token,
        expiresAt,
        adminName: rbacUser.fullName,
        username: rbacUser.username,
        role: rbacUser.role,
        permissions: rolePerms,
        tabPermissions: resolveEffectiveTabPermissions(rolePerms, rbacUser),
      });
      return;
    }

    // If Require Username is enabled and no username matched primaryUsername
    if (secSettings.requireUsernameOnLogin && suppliedUsername !== primaryUsername) {
      res.status(401).json({ error: 'Please enter a valid portal username.' });
      return;
    }

    // Primary Super Admin authentication
    const envPasscode = process.env.ADMIN_PASSCODE?.trim();
    let authenticatedAdminName = '';

    if (envPasscode && envPasscode.length > 0) {
      if (!verifyEnvPasscode(password, envPasscode)) {
        recordSecurityEvent(
          store.security,
          {
            category: 'auth',
            severity: 'warning',
            actor: primaryUsername,
            role: 'super_admin',
            ip,
            action: 'Failed admin login attempt',
            details: 'Invalid password supplied.',
          },
          {
            type: 'failed_login',
            title: 'Failed Admin Login',
            message: `Invalid password attempt for ${primaryUsername} from ${ip}.`,
          }
        );
        saveStore(store);
        res.status(401).json({ error: 'Invalid password.' });
        return;
      }
      authenticatedAdminName = 'AB IT Administrator';
    } else {
      if (!store.adminCredential) {
        res.status(403).json({
          error: 'Portal password has not been set yet.',
        });
        return;
      }
      if (!verifyScryptPassword(password, store.adminCredential)) {
        recordSecurityEvent(
          store.security,
          {
            category: 'auth',
            severity: 'warning',
            actor: primaryUsername,
            role: 'super_admin',
            ip,
            action: 'Failed admin login attempt',
            details: 'Invalid password supplied.',
          },
          {
            type: 'failed_login',
            title: 'Failed Admin Login',
            message: `Invalid password attempt from ${ip}.`,
          }
        );
        saveStore(store);
        res.status(401).json({ error: 'Invalid password.' });
        return;
      }
      authenticatedAdminName = store.adminCredential.adminName;
    }

    // Check Two-Factor Authentication if enabled
    if (secSettings.twoFactorEnabled && secSettings.twoFactorSecretEnc) {
      if (!totpCode) {
        res.status(401).json({
          requires2fa: true,
          error: 'Two-Factor Authentication required. Enter your 6-digit authenticator code.',
        });
        return;
      }
      const decryptedSecret = decryptSensitiveText(
        secSettings.twoFactorSecretEnc,
        PERSISTENT_ENCRYPTION_KEY
      );
      if (!verifyTotpCode(decryptedSecret, totpCode)) {
        recordSecurityEvent(
          store.security,
          {
            category: 'auth',
            severity: 'warning',
            actor: authenticatedAdminName,
            role: 'super_admin',
            ip,
            action: 'Invalid 2FA verification code',
            details: 'Password passed, 2FA code rejected.',
          },
          {
            type: 'failed_login',
            title: 'Invalid 2FA Code Attempt',
            message: `2FA challenge failed for ${authenticatedAdminName} from ${ip}.`,
          }
        );
        saveStore(store);
        res.status(401).json({
          requires2fa: true,
          error: 'Invalid 6-digit Two-Factor Authentication code.',
        });
        return;
      }
    }

    resetFailedLoginCounter(ip);
    recordSecurityEvent(
      store.security,
      {
        category: 'auth',
        severity: 'info',
        actor: authenticatedAdminName,
        role: 'super_admin',
        ip,
        action: 'Super Admin signed in',
        details: secSettings.twoFactorEnabled ? 'Password + 2FA verified' : 'Password verified',
      },
      {
        type: 'admin_login',
        title: 'Super Admin Login',
        message: `${authenticatedAdminName} signed into Management Portal from ${ip}.`,
      }
    );
    saveStore(store);

    const { token, expiresAt } = signSessionToken(
      authenticatedAdminName,
      primaryUsername,
      'super_admin'
    );
    res.json({
      token,
      expiresAt,
      adminName: authenticatedAdminName,
      username: primaryUsername,
      role: 'super_admin',
      permissions: getRolePermissions(secSettings, 'super_admin'),
      tabPermissions: createFullTabMap(),
    });
  });

  // Protected: Change admin passcode
  app.post('/api/admin/password', requireTabAccess('security', 'write'), (req, res) => {
    const envPasscode = process.env.ADMIN_PASSCODE?.trim();
    if (envPasscode && envPasscode.length > 0) {
      res.status(400).json({
        error: 'Password is managed externally and cannot be changed from this form.',
      });
      return;
    }

    const currentPassword =
      typeof req.body?.currentPassword === 'string' ? req.body.currentPassword : '';
    const newPassword =
      typeof req.body?.newPassword === 'string' ? req.body.newPassword : '';
    const adminName =
      sanitizeString(req.body?.adminName, 80) ||
      store.adminCredential?.adminName ||
      'AB IT Administrator';

    if (!store.adminCredential || !verifyScryptPassword(currentPassword, store.adminCredential)) {
      res.status(401).json({ error: 'Current password is incorrect.' });
      return;
    }
    if (newPassword.length < 8 || newPassword.length > 128) {
      res.status(400).json({
        error: 'New password must be at least 8 characters.',
      });
      return;
    }

    const { salt, hash } = hashPassword(newPassword);
    store.adminCredential = {
      adminName,
      salt,
      hash,
      claimedAt: new Date().toISOString(),
    };
    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    recordSecurityEvent(store.security, {
      category: 'admin',
      severity: 'info',
      actor: session?.adminName || adminName,
      role: session?.role || 'super_admin',
      ip: normalizeClientIp(req.ip),
      action: 'Updated administrator password & profile',
      details: `Display Name: ${adminName}`,
    });
    saveStore(store);

    res.json({ ok: true, adminName });
  });

  // Protected: Update full website configuration
  app.put('/api/admin/site', requireTabAccess('website', 'write'), (req, res) => {
    const validation = validateSiteConfig(req.body?.siteConfig);
    if (!validation.ok) {
      res.status(400).json({ error: validation.error });
      return;
    }
    store.siteConfig = validation.value;
    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    recordSecurityEvent(store.security, {
      category: 'admin',
      severity: 'info',
      actor: session?.adminName || 'Portal Admin',
      role: session?.role || 'admin',
      ip: normalizeClientIp(req.ip),
      action: 'Published live website configuration',
      details: 'Updated brand, navigation visibility, services, or catalog.',
    });
    saveStore(store);
    res.json({ siteConfig: store.siteConfig });
  });

  // Protected: Reset website configuration to factory defaults
  app.post('/api/admin/site/reset', requireTabAccess('website', 'write'), (req, res) => {
    store.siteConfig = structuredClone(DEFAULT_SITE_CONFIG);
    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    recordSecurityEvent(store.security, {
      category: 'admin',
      severity: 'warning',
      actor: session?.adminName || 'Portal Admin',
      role: session?.role || 'admin',
      ip: normalizeClientIp(req.ip),
      action: 'Reset website configuration to defaults',
      details: 'Restored default website copy and layout settings.',
    });
    saveStore(store);
    res.json({ siteConfig: store.siteConfig });
  });

  // Protected: List all support tickets (View returns summary counts only; Read returns ticket records)
  app.get('/api/admin/tickets', requireTabAccess('tickets', 'view'), (req, res) => {
    const tabAccess = (req as express.Request & { tabAccess?: TabPermissionRule }).tabAccess;
    if (!tabAccess?.read) {
      res.json({
        tickets: [],
        summaryCounts: {
          all: store.tickets.length,
          new: store.tickets.filter((t) => t.status === 'new').length,
          in_progress: store.tickets.filter((t) => t.status === 'in_progress').length,
          resolved: store.tickets.filter((t) => t.status === 'resolved').length,
        },
        tabAccess,
      });
      return;
    }
    res.json({ tickets: store.tickets, tabAccess });
  });

  // Protected: Update support ticket status or technician notes
  app.patch('/api/admin/tickets/:id', requireTabAccess('tickets', 'write'), (req, res) => {
    const { id } = req.params;
    const ticket = store.tickets.find((t) => t.id === id);
    if (!ticket) {
      res.status(404).json({ error: 'Ticket not found.' });
      return;
    }

    const nextStatus = req.body?.status as TicketStatus | undefined;
    if (nextStatus !== undefined) {
      if (nextStatus !== 'new' && nextStatus !== 'in_progress' && nextStatus !== 'resolved') {
        res.status(400).json({ error: 'Invalid ticket status.' });
        return;
      }
      ticket.status = nextStatus;
    }

    if (typeof req.body?.internalNotes === 'string') {
      ticket.internalNotes = req.body.internalNotes.trim().slice(0, 1000);
    }

    ticket.updatedAt = new Date().toISOString();
    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    recordSecurityEvent(store.security, {
      category: 'admin',
      severity: 'info',
      actor: session?.adminName || 'Technician',
      role: session?.role || 'admin',
      ip: normalizeClientIp(req.ip),
      action: `Updated support ticket ${ticket.ticketCode}`,
      details: `Status: ${ticket.status}`,
    });
    saveStore(store);
    res.json({ ticket });
  });

  // Protected: Delete support ticket
  app.delete('/api/admin/tickets/:id', requireTabAccess('tickets', 'write'), (req, res) => {
    const { id } = req.params;
    const before = store.tickets.length;
    store.tickets = store.tickets.filter((t) => t.id !== id);
    if (store.tickets.length === before) {
      res.status(404).json({ error: 'Ticket not found.' });
      return;
    }
    saveStore(store);
    res.json({ ok: true });
  });

  // Public: Server-authoritative Sales Purchase / Order checkout
  app.post('/api/orders', (req, res) => {
    const rawItems = Array.isArray(req.body?.items) ? req.body.items : [];
    if (rawItems.length === 0) {
      res.status(400).json({ error: 'Please select at least one product before purchasing.' });
      return;
    }

    const lineItems: OrderLineItem[] = [];
    let totalAmount = 0;

    for (const entry of rawItems) {
      const productId = sanitizeString(entry?.productId, 80);
      const quantity = Math.floor(Number(entry?.quantity));
      if (!productId || !Number.isFinite(quantity) || quantity < 1 || quantity > 999) {
        res.status(400).json({ error: 'Invalid product quantity in selection.' });
        return;
      }
      const product = store.siteConfig.products.find(
        (p) => p.id === productId && p.visibleOnSales && p.inStock
      );
      if (!product) {
        res.status(400).json({ error: 'One of the selected products is currently unavailable.' });
        return;
      }
      const lineTotal = Math.round(product.price * quantity * 100) / 100;
      totalAmount = Math.round((totalAmount + lineTotal) * 100) / 100;
      lineItems.push({
        productId: product.id,
        name: product.name,
        sku: product.sku,
        unitPrice: product.price,
        quantity,
        lineTotal,
        category: product.category,
        unit: product.unit,
        image: product.image,
        warranty: product.warranty,
        specifications: (product.specifications ?? []).slice(0, 8),
      });
    }

    const clientSession = verifyClientToken(req.headers.authorization);
    const matchedClient = clientSession
      ? store.clients.find((c) => c.id === clientSession.clientId)
      : undefined;

    const rawName = sanitizeString(req.body?.customerName, 100);
    const rawPhone = sanitizeString(req.body?.customerPhone, 32);
    const customerName = rawName || matchedClient?.fullName || 'Guest Customer';
    const customerPhone = rawPhone || matchedClient?.phone || '';
    const customerEmail =
      sanitizeString(req.body?.customerEmail, 140) || matchedClient?.email || '';
    const deliveryAddress =
      sanitizeString(req.body?.deliveryAddress, 240) ||
      matchedClient?.deliveryAddress ||
      '';
    const notes = sanitizeString(req.body?.notes, 1000);

    if (customerPhone && !/^[0-9+\-\s()]{7,20}$/.test(customerPhone)) {
      res.status(400).json({ error: 'Please provide a valid contact phone number.' });
      return;
    }

    const order: SalesOrder = {
      id: crypto.randomUUID(),
      orderCode: `ORD-${crypto.randomInt(1000, 9999)}`,
      clientId: clientSession?.clientId,
      customerName,
      customerPhone,
      customerEmail,
      deliveryAddress,
      notes,
      items: lineItems,
      totalAmount,
      status: 'pending',
      paymentStatus: 'awaiting_payment',
      createdAt: new Date().toISOString(),
    };

    store.orders.unshift(order);
    if (store.orders.length > 250) {
      store.orders = store.orders.slice(0, 250);
    }
    saveStore(store);

    res.status(201).json({ order });
  });

  // Public / Client-Aware: Two-step confirmed checkout payment deduction & destination account settlement
  app.post('/api/orders/:id/payment', (req, res) => {
    const { id } = req.params;
    const orderCode = sanitizeString(req.body?.orderCode, 40);
    const order = store.orders.find((o) => o.id === id && o.orderCode === orderCode);
    if (!order) {
      res.status(404).json({ error: 'Matching order not found.' });
      return;
    }

    if (
      order.paymentStatus === 'verified' ||
      (order.paymentStatus === 'submitted' && Boolean(order.paidAt))
    ) {
      res.status(409).json({
        error: 'Payment has already been confirmed and settled for this order.',
      });
      return;
    }

    const methodType: PaymentMethodType =
      req.body?.methodType === 'mobile_banking' ||
      req.body?.methodType === 'bank_transfer' ||
      req.body?.methodType === 'card'
        ? req.body.methodType
        : 'mobile_banking';

    // Never deduct or finalize payment unless the customer explicitly confirmed after entering card details
    if (req.body?.confirmed !== true) {
      res.status(400).json({
        error:
          'Please enter your card details and press Confirm Payment before funds can be deducted.',
      });
      return;
    }

    const cardBrand = sanitizeString(req.body?.cardBrand, 40);
    const rawLast4 = sanitizeString(req.body?.cardLast4, 4);
    const cardLast4 = /^\d{4}$/.test(rawLast4) ? rawLast4 : '';

    if (!cardBrand || !cardLast4) {
      res.status(400).json({
        error: 'Valid card authorization details are required before confirming payment.',
      });
      return;
    }

    const portalId = sanitizeString(req.body?.portalId, 80);
    const matchedPortal = store.siteConfig.paymentPortals.find(
      (p) => p.id === portalId && p.enabled
    );
    const fallbackPortal =
      matchedPortal ??
      store.siteConfig.paymentPortals.find((p) => p.type === methodType && p.enabled);

    const requestedAccountNumber = sanitizeString(req.body?.targetAccountNumber, 64);
    const creditedAccountNumber =
      requestedAccountNumber ||
      sanitizeString(fallbackPortal?.accountNumber, 64) ||
      '';

    if (creditedAccountNumber.length < 2) {
      res.status(400).json({
        error: 'Please specify a valid destination account number to credit the payment.',
      });
      return;
    }

    // Match the destination portal whose account receives the funds
    const creditTargetPortal =
      store.siteConfig.paymentPortals.find(
        (p) =>
          p.id === (fallbackPortal?.id ?? portalId) &&
          p.accountNumber.trim() === creditedAccountNumber
      ) ??
      store.siteConfig.paymentPortals.find(
        (p) =>
          p.accountNumber.trim() !== '' &&
          p.accountNumber.trim() === creditedAccountNumber
      ) ??
      fallbackPortal;

    const transactionRef = sanitizeString(req.body?.transactionRef, 120);
    const resolvedPortalName =
      fallbackPortal?.label ??
      sanitizeString(req.body?.portalLabel, 80) ??
      (methodType === 'mobile_banking'
        ? 'Mobile Wallet'
        : methodType === 'bank_transfer'
          ? 'Bank Transfer'
          : 'Credit/Debit Card');

    const walletPrefix = resolvedPortalName.toLowerCase().includes('esewa')
      ? 'ESEWA'
      : resolvedPortalName.toLowerCase().includes('khalti') ||
          resolvedPortalName.toLowerCase().includes('ime')
        ? 'IME'
        : methodType === 'bank_transfer'
          ? 'BANK'
          : 'CARD';

    const orderAmount = roundCurrency(order.totalAmount);
    if (orderAmount <= 0) {
      res.status(400).json({ error: 'Order total must be greater than zero.' });
      return;
    }

    // Optional e-wallet/account deduction — occurs ONLY upon explicit Confirm Payment
    const clientPayload = verifyClientToken(req.headers.authorization);
    const authenticatedClient = clientPayload
      ? store.clients.find((c) => c.id === clientPayload.clientId)
      : undefined;

    const deductFromWallet = req.body?.deductFromWallet === true;
    let walletDeductedAmount = 0;

    if (deductFromWallet) {
      if (!authenticatedClient) {
        res.status(401).json({
          error: 'Please sign in to your Customer Account / E-Wallet before deducting wallet funds.',
        });
        return;
      }
      const balanceBefore = roundCurrency(authenticatedClient.walletBalance ?? 0);
      if (balanceBefore < orderAmount) {
        res.status(400).json({
          error: `Insufficient Customer E-Wallet balance (Rs. ${balanceBefore.toLocaleString()} available, Rs. ${orderAmount.toLocaleString()} required). Deposit funds or pay directly via card.`,
        });
        return;
      }
      const balanceAfter = Math.round((balanceBefore - orderAmount) * 100) / 100;
      const nowIso = new Date().toISOString();
      const tx: ClientWalletTransaction = {
        id: `wtx-${crypto.randomUUID().slice(0, 10)}`,
        type: 'payment',
        amount: orderAmount,
        balanceBefore,
        balanceAfter,
        methodLabel: resolvedPortalName || 'Payment Portal',
        accountNumber: creditedAccountNumber,
        orderCode: order.orderCode,
        cardLast4,
        note: `Deducted after card authorization (•••• ${cardLast4}) & Confirm Payment`,
        createdAt: nowIso,
      };
      authenticatedClient.walletBalance = balanceAfter;
      authenticatedClient.walletTransactions = [
        tx,
        ...(Array.isArray(authenticatedClient.walletTransactions)
          ? authenticatedClient.walletTransactions
          : []),
      ].slice(0, 50);
      authenticatedClient.updatedAt = nowIso;
      walletDeductedAmount = orderAmount;
    }

    const now = new Date().toISOString();
    order.paymentMethod = methodType;
    order.paymentPortalId = creditTargetPortal?.id ?? fallbackPortal?.id ?? portalId;
    order.paymentPortalName = resolvedPortalName || 'Payment Portal';
    order.paymentReference =
      transactionRef ||
      `${walletPrefix}-${cardBrand.toUpperCase()}-${cardLast4}-${order.orderCode}`;
    order.creditedAccountNumber = creditedAccountNumber;
    order.creditedAmount = orderAmount;
    order.walletDeductedAmount = walletDeductedAmount;
    order.cardBrand = cardBrand;
    order.cardLast4 = cardLast4;
    order.paymentStatus = 'verified';
    order.status = 'confirmed';
    order.paidAt = now;

    if (creditTargetPortal) {
      creditTargetPortal.creditedBalance =
        Math.round(((creditTargetPortal.creditedBalance ?? 0) + orderAmount) * 100) / 100;
      const creditEntry: PortalCreditTransaction = {
        id: `pcr-${crypto.randomUUID().slice(0, 10)}`,
        orderId: order.id,
        orderCode: order.orderCode,
        amount: orderAmount,
        customerName: order.customerName,
        methodType,
        accountNumber: creditedAccountNumber,
        cardBrand,
        cardLast4,
        creditedAt: now,
      };
      creditTargetPortal.creditLedger = [
        creditEntry,
        ...(Array.isArray(creditTargetPortal.creditLedger)
          ? creditTargetPortal.creditLedger
          : []),
      ].slice(0, 100);
    }

    saveStore(store);

    res.json({
      order,
      client: authenticatedClient ? toPublicClient(authenticatedClient) : undefined,
      paymentPortals: store.siteConfig.paymentPortals,
    });
  });

  // Protected: Upload product/student asset with dynamic size limit, MIME allowlist & malware scan
  app.post(
    '/api/admin/uploads',
    requireAnyTabAction(['student', 'sales', 'payment_portals', 'website'], 'write'),
    (req, res) => {
      const secSettings = store.security.settings;
      const maxBytes = Math.max(1, Math.min(10, Number(secSettings.maxUploadSizeMb || 2))) * 1024 * 1024;
      const mimeType = sanitizeString(req.body?.mimeType, 40).toLowerCase();
      const base64Data = typeof req.body?.base64Data === 'string' ? req.body.base64Data : '';

      if (
        Array.isArray(secSettings.allowedMimeTypes) &&
        secSettings.allowedMimeTypes.length > 0 &&
        !secSettings.allowedMimeTypes.includes(mimeType)
      ) {
        res.status(400).json({ error: `MIME type "${mimeType}" is disallowed by File Security policy.` });
        return;
      }

      if (!base64Data || base64Data.length > Math.ceil(maxBytes * 1.45)) {
        res.status(400).json({
          error: `Image exceeds the configured ${secSettings.maxUploadSizeMb} MB upload limit.`,
        });
        return;
      }

      const cleaned = base64Data.replace(/^data:image\/[a-zA-Z0-9+.-]+;base64,/, '');
      const buffer = Buffer.from(cleaned, 'base64');
      if (buffer.length === 0 || buffer.length > maxBytes) {
        res.status(400).json({
          error: `Uploaded file exceeds the configured ${secSettings.maxUploadSizeMb} MB binary limit.`,
        });
        return;
      }

      if (secSettings.malwareScanOnUpload || secSettings.blockExecutableSignatures) {
        const scan = scanBufferForMalwareSignatures(buffer);
        if (!scan.clean) {
          const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
          recordSecurityEvent(
            store.security,
            {
              category: 'malware',
              severity: 'critical',
              actor: session?.adminName || 'Portal Upload',
              role: session?.role || 'admin',
              ip: normalizeClientIp(req.ip),
              action: 'Malicious upload signature blocked',
              details: scan.reason || 'Suspicious binary header',
            },
            {
              type: 'malware',
              title: 'Suspicious File Upload Blocked',
              message: scan.reason || 'Executable/script payload blocked during file upload.',
            }
          );
          saveStore(store);
          res.status(400).json({ error: `Blocked by Malware Protection: ${scan.reason}` });
          return;
        }
      }

      const ext = detectImageExtension(buffer, mimeType);
      if (!ext) {
        res.status(400).json({ error: 'Only verified PNG, JPEG, and WEBP image files are supported.' });
        return;
      }

      const filename = `${crypto.randomUUID()}${ext}`;
      const targetPath = path.resolve(UPLOADS_DIR, filename);
      if (!targetPath.startsWith(UPLOADS_DIR + path.sep)) {
        res.status(400).json({ error: 'Invalid upload destination.' });
        return;
      }

      fs.writeFileSync(targetPath, buffer);
      res.status(201).json({ url: `/uploads/${filename}` });
    }
  );

  // Protected: Private document access download route
  app.get(
    '/api/admin/private-uploads/:filename',
    requireAnyTabAction(['student', 'sales', 'payment_portals', 'website', 'security'], 'read'),
    (req, res) => {
      const safeName = path.basename(req.params.filename);
      const resolved = path.resolve(UPLOADS_DIR, safeName);
      if (!resolved.startsWith(UPLOADS_DIR + path.sep) || !fs.existsSync(resolved)) {
        res.status(404).json({ error: 'Private document not found.' });
        return;
      }
      res.setHeader('X-Content-Type-Options', 'nosniff');
      res.sendFile(resolved);
    }
  );

  // Protected: Create a new product and auto-publish to Sales tab
  app.post('/api/admin/products', requireTabAccess('sales', 'write'), (req, res) => {
    const check = normalizeProductInput(req.body?.product);
    if (!check.ok) {
      res.status(400).json({ error: check.error });
      return;
    }
    store.siteConfig.products.unshift(check.value);
    saveStore(store);
    res.status(201).json({ product: check.value, siteConfig: store.siteConfig });
  });

  // Protected: Update a specific product independently
  app.put('/api/admin/products/:id', requireTabAccess('sales', 'write'), (req, res) => {
    const { id } = req.params;
    const index = store.siteConfig.products.findIndex((p) => p.id === id);
    if (index === -1) {
      res.status(404).json({ error: 'Product not found.' });
      return;
    }
    const check = normalizeProductInput(req.body?.product, id);
    if (!check.ok) {
      res.status(400).json({ error: check.error });
      return;
    }
    store.siteConfig.products[index] = check.value;
    saveStore(store);
    res.json({ product: check.value, siteConfig: store.siteConfig });
  });

  // Protected: Delete a product
  app.delete('/api/admin/products/:id', requireTabAccess('sales', 'write'), (req, res) => {
    const { id } = req.params;
    const before = store.siteConfig.products.length;
    store.siteConfig.products = store.siteConfig.products.filter((p) => p.id !== id);
    if (store.siteConfig.products.length === before) {
      res.status(404).json({ error: 'Product not found.' });
      return;
    }
    saveStore(store);
    res.json({ siteConfig: store.siteConfig });
  });

  // Protected: List and update submitted customer sales orders
  app.get('/api/admin/orders', requireTabAccess('sales', 'view'), (req, res) => {
    const tabAccess = (req as express.Request & { tabAccess?: TabPermissionRule }).tabAccess;
    if (!tabAccess?.read) {
      res.json({
        orders: [],
        summaryCounts: {
          totalOrders: store.orders.length,
          paidOrders: store.orders.filter(
            (o) => o.paymentStatus === 'verified' || o.paymentStatus === 'submitted'
          ).length,
          completedOrders: store.orders.filter((o) => o.status === 'completed').length,
        },
        tabAccess,
      });
      return;
    }
    res.json({ orders: store.orders, tabAccess });
  });

  app.patch('/api/admin/orders/:id', requireTabAccess('sales', 'write'), (req, res) => {
    const { id } = req.params;
    const order = store.orders.find((o) => o.id === id);
    if (!order) {
      res.status(404).json({ error: 'Order not found.' });
      return;
    }
    const status = req.body?.status;
    if (status !== undefined) {
      if (status !== 'pending' && status !== 'confirmed' && status !== 'completed') {
        res.status(400).json({ error: 'Invalid order status.' });
        return;
      }
      order.status = status;
    }
    const paymentStatus = req.body?.paymentStatus;
    if (paymentStatus !== undefined) {
      if (
        paymentStatus !== 'awaiting_payment' &&
        paymentStatus !== 'submitted' &&
        paymentStatus !== 'verified'
      ) {
        res.status(400).json({ error: 'Invalid payment status.' });
        return;
      }
      order.paymentStatus = paymentStatus;
    }
    saveStore(store);
    res.json({ order });
  });

  app.delete('/api/admin/orders/:id', requireTabAccess('sales', 'write'), (req, res) => {
    const { id } = req.params;
    const before = store.orders.length;
    store.orders = store.orders.filter((o) => o.id !== id);
    if (store.orders.length === before) {
      res.status(404).json({ error: 'Order not found.' });
      return;
    }
    saveStore(store);
    res.json({ ok: true, orders: store.orders });
  });

  app.post('/api/admin/orders/cleanup-empty', requireTabAccess('sales', 'write'), (_req, res) => {
    const before = store.orders.length;
    store.orders = store.orders.filter((o) => !isEmptyUnpaidOrder(o));
    const deletedCount = before - store.orders.length;
    if (deletedCount > 0) {
      saveStore(store);
    }
    res.json({ ok: true, deletedCount, orders: store.orders });
  });

  // Protected: Manage Payment Portals (create, update, bulk sync, delete)
  app.post('/api/admin/payment-portals', requireTabAccess('payment_portals', 'write'), (req, res) => {
    const check = normalizePaymentPortalInput(req.body?.portal);
    if (!check.ok) {
      res.status(400).json({ error: check.error });
      return;
    }
    store.siteConfig.paymentPortals.push(check.value);
    saveStore(store);
    res.status(201).json({ portal: check.value, siteConfig: store.siteConfig });
  });

  app.put('/api/admin/payment-portals', requireTabAccess('payment_portals', 'write'), (req, res) => {
    const rawList = Array.isArray(req.body?.paymentPortals)
      ? req.body.paymentPortals
      : null;
    if (!rawList) {
      res.status(400).json({ error: 'Payment portals array is required.' });
      return;
    }
    const nextList: PaymentPortalItem[] = [];
    for (const item of rawList) {
      const check = normalizePaymentPortalInput(item, item?.id);
      if (!check.ok) {
        res.status(400).json({ error: check.error });
        return;
      }
      nextList.push(check.value);
    }
    store.siteConfig.paymentPortals = nextList;
    saveStore(store);
    res.json({ siteConfig: store.siteConfig });
  });

  app.put('/api/admin/payment-portals/:id', requireTabAccess('payment_portals', 'write'), (req, res) => {
    const { id } = req.params;
    const idx = store.siteConfig.paymentPortals.findIndex((p) => p.id === id);
    if (idx === -1) {
      res.status(404).json({ error: 'Payment portal not found.' });
      return;
    }
    const check = normalizePaymentPortalInput(req.body?.portal, id);
    if (!check.ok) {
      res.status(400).json({ error: check.error });
      return;
    }
    store.siteConfig.paymentPortals[idx] = check.value;
    saveStore(store);
    res.json({ portal: check.value, siteConfig: store.siteConfig });
  });

  app.delete('/api/admin/payment-portals/:id', requireTabAccess('payment_portals', 'write'), (req, res) => {
    const { id } = req.params;
    const before = store.siteConfig.paymentPortals.length;
    store.siteConfig.paymentPortals = store.siteConfig.paymentPortals.filter(
      (p) => p.id !== id
    );
    if (store.siteConfig.paymentPortals.length === before) {
      res.status(404).json({ error: 'Payment portal not found.' });
      return;
    }
    saveStore(store);
    res.json({ siteConfig: store.siteConfig });
  });

  // =========================================================================
  // Client Registration, Login & Self-Managed Account APIs
  // =========================================================================

  // Public: Register a new customer account
  app.post('/api/client/auth/register', (req, res) => {
    const ip = req.ip || 'unknown';
    if (!checkRateLimit(ip)) {
      res.status(429).json({
        error: 'Too many registration attempts. Please wait a few minutes.',
      });
      return;
    }

    const fullName = sanitizeString(req.body?.fullName, 100);
    const email = sanitizeString(req.body?.email, 140).toLowerCase();
    const phone = sanitizeString(req.body?.phone, 32);
    const company = sanitizeString(req.body?.company, 120);
    const deliveryAddress = sanitizeString(req.body?.deliveryAddress, 240);
    const password = typeof req.body?.password === 'string' ? req.body.password : '';

    if (fullName.length < 2) {
      res.status(400).json({ error: 'Please enter your full name.' });
      return;
    }
    if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email)) {
      res.status(400).json({ error: 'Please enter a valid email address.' });
      return;
    }
    if (!/^[0-9+\-\s()]{7,20}$/.test(phone)) {
      res.status(400).json({ error: 'Please enter a valid contact phone number.' });
      return;
    }
    if (password.length < 8 || password.length > 128) {
      res.status(400).json({ error: 'Password must be at least 8 characters.' });
      return;
    }

    if (store.clients.some((c) => c.email.toLowerCase() === email)) {
      res.status(409).json({ error: 'An account with this email already exists.' });
      return;
    }

    const now = new Date().toISOString();
    const { salt, hash } = hashPassword(password);
    const record: ClientRecord = {
      id: crypto.randomUUID(),
      clientCode: `CLI-${crypto.randomInt(1000, 9999)}`,
      fullName,
      email,
      phone,
      company,
      deliveryAddress,
      notes: '',
      walletBalance: 0,
      walletTransactions: [],
      savedCards: [],
      salt,
      hash,
      createdAt: now,
      updatedAt: now,
      lastLoginAt: now,
    };

    store.clients.unshift(record);
    saveStore(store);

    const { token, expiresAt } = signClientToken(record.id);
    res.status(201).json({
      token,
      expiresAt,
      client: toPublicClient(record),
    });
  });

  // Public: Client sign-in
  app.post('/api/client/auth/login', (req, res) => {
    const ip = req.ip || 'unknown';
    if (!checkRateLimit(ip)) {
      res.status(429).json({
        error: 'Too many sign-in attempts. Please wait a few minutes.',
      });
      return;
    }

    const email = sanitizeString(req.body?.email, 140).toLowerCase();
    const password = typeof req.body?.password === 'string' ? req.body.password : '';

    if (!email || !password) {
      res.status(400).json({ error: 'Please enter both email and password.' });
      return;
    }

    const client = store.clients.find((c) => c.email.toLowerCase() === email);
    if (!client || !verifyScryptPassword(password, client)) {
      res.status(401).json({ error: 'Invalid email or password.' });
      return;
    }

    loginAttempts.delete(ip);
    client.lastLoginAt = new Date().toISOString();
    saveStore(store);

    const { token, expiresAt } = signClientToken(client.id);
    res.json({
      token,
      expiresAt,
      client: toPublicClient(client),
    });
  });

  // Client Self-Service ONLY (no admin can access or edit these routes)
  app.get('/api/client/me', requireClient, (req, res) => {
    const client = (req as express.Request & { clientRecord: ClientRecord }).clientRecord;
    res.json({ client: toPublicClient(client) });
  });

  app.patch('/api/client/profile', requireClient, (req, res) => {
    const client = (req as express.Request & { clientRecord: ClientRecord }).clientRecord;
    const fullName = sanitizeString(req.body?.fullName, 100);
    const email = sanitizeString(req.body?.email, 140).toLowerCase();
    const phone = sanitizeString(req.body?.phone, 32);
    const company = sanitizeString(req.body?.company, 120);
    const deliveryAddress = sanitizeString(req.body?.deliveryAddress, 240);
    const notes = sanitizeString(req.body?.notes, 500);

    if (fullName.length < 2) {
      res.status(400).json({ error: 'Full name must be at least 2 characters.' });
      return;
    }
    if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email)) {
      res.status(400).json({ error: 'Please provide a valid email address.' });
      return;
    }
    if (!/^[0-9+\-\s()]{7,20}$/.test(phone)) {
      res.status(400).json({ error: 'Please provide a valid phone number.' });
      return;
    }
    if (
      store.clients.some(
        (other) => other.id !== client.id && other.email.toLowerCase() === email
      )
    ) {
      res.status(409).json({ error: 'Another client account already uses this email.' });
      return;
    }

    client.fullName = fullName;
    client.email = email;
    client.phone = phone;
    client.company = company;
    client.deliveryAddress = deliveryAddress;
    client.notes = notes;
    client.updatedAt = new Date().toISOString();
    saveStore(store);

    res.json({ client: toPublicClient(client) });
  });

  app.post('/api/client/password', requireClient, (req, res) => {
    const client = (req as express.Request & { clientRecord: ClientRecord }).clientRecord;
    const currentPassword =
      typeof req.body?.currentPassword === 'string' ? req.body.currentPassword : '';
    const newPassword =
      typeof req.body?.newPassword === 'string' ? req.body.newPassword : '';

    if (!verifyScryptPassword(currentPassword, client)) {
      res.status(401).json({ error: 'Current password is incorrect.' });
      return;
    }
    if (newPassword.length < 8 || newPassword.length > 128) {
      res.status(400).json({ error: 'New password must be at least 8 characters.' });
      return;
    }

    const { salt, hash } = hashPassword(newPassword);
    client.salt = salt;
    client.hash = hash;
    client.updatedAt = new Date().toISOString();
    saveStore(store);

    res.json({ ok: true });
  });

  app.post('/api/client/saved-cards', requireClient, (req, res) => {
    const client = (req as express.Request & { clientRecord: ClientRecord }).clientRecord;
    const cardBrand = sanitizeString(req.body?.cardBrand, 32) || 'Card';
    const cardLast4 = sanitizeString(req.body?.cardLast4, 4);
    const cardholderName = sanitizeString(req.body?.cardholderName, 100);
    const expiry = sanitizeString(req.body?.expiry, 8);

    if (!/^\d{4}$/.test(cardLast4)) {
      res.status(400).json({ error: 'Only masked last 4 digits are accepted.' });
      return;
    }
    if (cardholderName.length < 2 || !/^(0[1-9]|1[0-2])\/\d{2}$/.test(expiry)) {
      res.status(400).json({ error: 'Valid cardholder name and MM/YY expiry are required.' });
      return;
    }

    const existing = Array.isArray(client.savedCards) ? client.savedCards : [];
    const filtered = existing.filter(
      (c) => !(c.cardLast4 === cardLast4 && c.cardBrand === cardBrand)
    );
    const nextCard: SavedPaymentCard = {
      id: crypto.randomUUID(),
      cardBrand,
      cardLast4,
      cardholderName,
      expiry,
      addedAt: new Date().toISOString(),
    };
    client.savedCards = [nextCard, ...filtered].slice(0, 5);
    client.updatedAt = new Date().toISOString();
    saveStore(store);

    res.status(201).json({ client: toPublicClient(client) });
  });

  app.delete('/api/client/saved-cards/:cardId', requireClient, (req, res) => {
    const client = (req as express.Request & { clientRecord: ClientRecord }).clientRecord;
    const { cardId } = req.params;
    const before = (client.savedCards ?? []).length;
    client.savedCards = (client.savedCards ?? []).filter((c) => c.id !== cardId);
    if (client.savedCards.length === before) {
      res.status(404).json({ error: 'Saved card not found.' });
      return;
    }
    client.updatedAt = new Date().toISOString();
    saveStore(store);
    res.json({ client: toPublicClient(client) });
  });

  app.post('/api/client/wallet/deposit', requireClient, (req, res) => {
    const client = (req as express.Request & { clientRecord: ClientRecord }).clientRecord;
    const rawAmount = Number(req.body?.amount);
    if (!Number.isFinite(rawAmount) || rawAmount <= 0 || rawAmount > 1000000) {
      res.status(400).json({
        error: 'Deposit amount must be between Rs. 1 and Rs. 1,000,000.',
      });
      return;
    }

    const amount = Math.round(rawAmount * 100) / 100;
    const balanceBefore = roundCurrency(client.walletBalance ?? 0);
    const balanceAfter = Math.round((balanceBefore + amount) * 100) / 100;
    const methodLabel = sanitizeString(req.body?.methodLabel, 80) || 'E-Wallet Top-Up';
    const note = sanitizeString(req.body?.note, 160) || 'Customer e-wallet/account top-up';
    const nowIso = new Date().toISOString();

    const tx: ClientWalletTransaction = {
      id: `wtx-${crypto.randomUUID().slice(0, 10)}`,
      type: 'deposit',
      amount,
      balanceBefore,
      balanceAfter,
      methodLabel,
      accountNumber: client.clientCode,
      note,
      createdAt: nowIso,
    };

    client.walletBalance = balanceAfter;
    client.walletTransactions = [
      tx,
      ...(Array.isArray(client.walletTransactions) ? client.walletTransactions : []),
    ].slice(0, 50);
    client.updatedAt = nowIso;
    saveStore(store);

    res.status(201).json({ client: toPublicClient(client) });
  });

  app.get('/api/client/orders', requireClient, (req, res) => {
    const client = (req as express.Request & { clientRecord: ClientRecord }).clientRecord;
    const emailLower = client.email.toLowerCase();
    const clientOrders = store.orders.filter(
      (o) => o.clientId === client.id || (o.customerEmail && o.customerEmail.toLowerCase() === emailLower)
    );
    res.json({ orders: clientOrders });
  });

  app.delete('/api/client/orders/:id', requireClient, (req, res) => {
    const client = (req as express.Request & { clientRecord: ClientRecord }).clientRecord;
    const { id } = req.params;
    const emailLower = client.email.toLowerCase();
    const order = store.orders.find(
      (o) =>
        o.id === id &&
        (o.clientId === client.id ||
          (o.customerEmail && o.customerEmail.toLowerCase() === emailLower))
    );
    if (!order) {
      res.status(404).json({ error: 'Order not found.' });
      return;
    }
    if (!isEmptyUnpaidOrder(order)) {
      res.status(400).json({ error: 'Paid or submitted orders cannot be deleted.' });
      return;
    }
    store.orders = store.orders.filter((o) => o.id !== id);
    saveStore(store);
    res.json({ ok: true });
  });

  app.get('/api/client/tickets', requireClient, (req, res) => {
    const client = (req as express.Request & { clientRecord: ClientRecord }).clientRecord;
    const emailLower = client.email.toLowerCase();
    const clientTickets = store.tickets.filter(
      (t) => t.clientId === client.id || (t.email && t.email.toLowerCase() === emailLower)
    );
    res.json({ tickets: clientTickets });
  });

  // Public: Fetch all client reviews
  app.get('/api/reviews', (_req, res) => {
    res.json({ reviews: store.reviews });
  });

  // Client Self-Service: Fetch own submitted reviews
  app.get('/api/client/reviews', requireClient, (req, res) => {
    const client = (req as express.Request & { clientRecord: ClientRecord }).clientRecord;
    const clientReviews = store.reviews.filter((r) => r.clientId === client.id);
    res.json({ reviews: clientReviews });
  });

  // Client Self-Service: Submit or update a 1-7 star review AFTER work is completed/resolved
  app.post('/api/client/reviews', requireClient, (req, res) => {
    const client = (req as express.Request & { clientRecord: ClientRecord }).clientRecord;
    const targetType =
      req.body?.targetType === 'order' || req.body?.targetType === 'ticket'
        ? req.body.targetType
        : null;
    const targetId = sanitizeString(req.body?.targetId, 80);
    const rawRating = Number(req.body?.rating);
    const rating = Math.round(rawRating);
    const comment = sanitizeString(req.body?.comment, 1000);

    if (!targetType || !targetId) {
      res.status(400).json({ error: 'Please select completed work to review.' });
      return;
    }
    if (!Number.isFinite(rawRating) || rating < 1 || rating > 7) {
      res.status(400).json({ error: 'Please choose a rating between 1 and 7 stars.' });
      return;
    }
    if (comment.length < 3) {
      res.status(400).json({ error: 'Please write a short review comment (min 3 characters).' });
      return;
    }

    const emailLower = client.email.toLowerCase();
    let targetCode = '';
    let workTitle = '';

    if (targetType === 'order') {
      const order = store.orders.find(
        (o) =>
          o.id === targetId &&
          (o.clientId === client.id ||
            (o.customerEmail && o.customerEmail.toLowerCase() === emailLower))
      );
      if (!order) {
        res.status(404).json({ error: 'Matching purchase order not found.' });
        return;
      }
      if (order.status !== 'completed') {
        res.status(400).json({
          error: 'You can submit a review after this purchase order is marked Completed.',
        });
        return;
      }
      targetCode = order.orderCode;
      workTitle =
        order.items.map((item) => item.name).slice(0, 2).join(', ') ||
        `Order ${order.orderCode}`;
    } else {
      const ticket = store.tickets.find(
        (t) =>
          t.id === targetId &&
          (t.clientId === client.id || (t.email && t.email.toLowerCase() === emailLower))
      );
      if (!ticket) {
        res.status(404).json({ error: 'Matching support ticket not found.' });
        return;
      }
      if (ticket.status !== 'resolved') {
        res.status(400).json({
          error: 'You can submit a review after this support request is marked Resolved.',
        });
        return;
      }
      targetCode = ticket.ticketCode;
      workTitle = ticket.topic || `Support ${ticket.ticketCode}`;
    }

    const now = new Date().toISOString();
    const existingIndex = store.reviews.findIndex(
      (r) =>
        r.clientId === client.id &&
        r.targetType === targetType &&
        r.targetId === targetId
    );

    let savedReview: ClientReview;
    if (existingIndex !== -1) {
      savedReview = {
        ...store.reviews[existingIndex],
        clientName: client.fullName,
        company: client.company || '',
        rating,
        comment,
        updatedAt: now,
      };
      store.reviews[existingIndex] = savedReview;
    } else {
      savedReview = {
        id: crypto.randomUUID(),
        clientId: client.id,
        clientName: client.fullName,
        company: client.company || '',
        targetType,
        targetId,
        targetCode,
        workTitle,
        rating,
        comment,
        createdAt: now,
        updatedAt: now,
      };
      store.reviews.unshift(savedReview);
    }

    // Sync into public testimonials so verified client feedback appears live on the website
    const testimonialId = `rev-${savedReview.id}`;
    const syncedTestimonial = {
      id: testimonialId,
      quote: savedReview.comment,
      author: savedReview.clientName,
      role: `${savedReview.workTitle} (${savedReview.targetCode})`,
      organization:
        savedReview.company || client.deliveryAddress || 'Verified Client',
      rating: savedReview.rating,
    };
    const tIndex = store.siteConfig.testimonials.findIndex((t) => t.id === testimonialId);
    if (tIndex !== -1) {
      store.siteConfig.testimonials[tIndex] = syncedTestimonial;
    } else {
      store.siteConfig.testimonials.unshift(syncedTestimonial);
    }

    saveStore(store);
    const clientReviews = store.reviews.filter((r) => r.clientId === client.id);
    res.status(existingIndex !== -1 ? 200 : 201).json({
      review: savedReview,
      reviews: clientReviews,
      siteConfig: store.siteConfig,
    });
  });

  // =========================================================================
  // Admin READ-ONLY Client Inspection APIs (Admins can view details only, never edit)
  // =========================================================================

  app.get('/api/admin/clients', requireTabAccess('clients', 'view'), (req, res) => {
    const tabAccess = (req as express.Request & { tabAccess?: TabPermissionRule }).tabAccess;
    if (!tabAccess?.read) {
      res.json({
        clients: [],
        totalClientsCount: store.clients.length,
        tabAccess,
      });
      return;
    }
    const summaries = store.clients.map((record) => {
      const emailLower = record.email.toLowerCase();
      const clientOrders = store.orders.filter(
        (o) => o.clientId === record.id || (o.customerEmail && o.customerEmail.toLowerCase() === emailLower)
      );
      const clientTickets = store.tickets.filter(
        (t) => t.clientId === record.id || (t.email && t.email.toLowerCase() === emailLower)
      );
      const totalSpent = clientOrders.reduce((sum, o) => sum + o.totalAmount, 0);
      return {
        client: toPublicClient(record),
        orderCount: clientOrders.length,
        totalSpent,
        ticketCount: clientTickets.length,
      };
    });
    res.json({ clients: summaries, tabAccess });
  });

  app.get('/api/admin/clients/:id', requireTabAccess('clients', 'read'), (req, res) => {
    const { id } = req.params;
    const record = store.clients.find((c) => c.id === id);
    if (!record) {
      res.status(404).json({ error: 'Client profile not found.' });
      return;
    }
    const emailLower = record.email.toLowerCase();
    const orders = store.orders.filter(
      (o) => o.clientId === record.id || (o.customerEmail && o.customerEmail.toLowerCase() === emailLower)
    );
    const tickets = store.tickets.filter(
      (t) => t.clientId === record.id || (t.email && t.email.toLowerCase() === emailLower)
    );
    res.json({
      client: toPublicClient(record),
      orders,
      tickets,
    });
  });

  app.delete('/api/admin/clients/:id', requireTabAccess('clients', 'write'), (req, res) => {
    const { id } = req.params;
    const before = store.clients.length;
    store.clients = store.clients.filter((c) => c.id !== id);
    if (store.clients.length === before) {
      res.status(404).json({ error: 'Registered client not found.' });
      return;
    }
    for (const order of store.orders) {
      if (order.clientId === id) {
        delete order.clientId;
      }
    }
    for (const ticket of store.tickets) {
      if (ticket.clientId === id) {
        delete ticket.clientId;
      }
    }
    saveStore(store);
    res.json({ ok: true });
  });

  // =========================================================================
  // Admin-Only Student Management System APIs (Never exposed to public frontend)
  // =========================================================================

  app.get('/api/admin/student-system', requireTabAccess('student', 'view'), (req, res) => {
    const tabAccess = (req as express.Request & { tabAccess?: TabPermissionRule }).tabAccess;
    const sys = store.studentSystem;
    if (!tabAccess?.read) {
      res.json({
        studentSystem: {
          ...structuredClone(DEFAULT_STUDENT_SYSTEM),
          faculties: sys.faculties.map((f) => ({ ...f })),
          classes: sys.classes.map((c) => ({ ...c })),
          settings: {
            ...sys.settings,
          },
        },
        summaryCounts: {
          admissions: sys.admissions.length,
          students: sys.students.length,
          activeStudents: sys.students.filter((s) => s.status === 'active').length,
          guardians: sys.guardians.length,
          classes: sys.classes.length,
          faculties: sys.faculties.length,
          certificates: sys.certificates.length,
          alumni: sys.alumni.length,
          totalFeesCollected: sys.fees.reduce((sum, f) => sum + (Number(f.paidAmount) || 0), 0),
        },
        tabAccess,
      });
      return;
    }
    res.json({ studentSystem: sys, tabAccess });
  });

  app.put('/api/admin/student-system', requireTabAccess('student', 'write'), (req, res) => {
    const incoming = req.body?.studentSystem;
    if (!incoming || typeof incoming !== 'object') {
      res.status(400).json({ error: 'Valid studentSystem payload is required.' });
      return;
    }
    store.studentSystem = normalizeStudentSystem(incoming);
    saveStore(store);
    res.json({ studentSystem: store.studentSystem });
  });

  app.post('/api/admin/student-system/reset', requireTabAccess('student', 'write'), (_req, res) => {
    store.studentSystem = structuredClone(DEFAULT_STUDENT_SYSTEM);
    saveStore(store);
    res.json({ studentSystem: store.studentSystem });
  });

  // =========================================================================
  // Enterprise 15-Module Security Operations Center APIs
  // =========================================================================

  app.get('/api/admin/security', requireTabAccess('security', 'view'), (req, res) => {
    const tabAccess = (req as express.Request & { tabAccess?: TabPermissionRule }).tabAccess;
    const diagnostics = getServerDiagnostics(PORT, DATA_DIR);
    const sanitized = sanitizeSecurityStateForClient(store.security);
    if (!tabAccess?.read) {
      sanitized.users = [];
      sanitized.apiTokens = [];
      sanitized.auditLogs = [];
      sanitized.backups = [];
    }
    res.json({
      security: sanitized,
      diagnostics,
      vulnerability: runVulnerabilityScan(
        store.security,
        diagnostics.hasEnvPasscode,
        path.resolve(process.cwd(), 'package.json')
      ),
      tabAccess,
    });
  });

  app.put('/api/admin/security/settings', requireTabAccess('security', 'write'), (req, res) => {
    const incoming = req.body?.settings as Partial<SecuritySettingsConfig> | undefined;
    if (!incoming || typeof incoming !== 'object') {
      res.status(400).json({ error: 'Valid security settings object required.' });
      return;
    }
    const prev = store.security.settings;
    // Preserve encrypted TOTP secret unless explicitly cleared through /2fa/disable
    const nextMerged = normalizeSecurityState({
      ...store.security,
      settings: {
        ...prev,
        ...incoming,
        twoFactorSecretEnc: prev.twoFactorSecretEnc,
        twoFactorEnabled:
          incoming.twoFactorEnabled !== undefined
            ? Boolean(incoming.twoFactorEnabled && prev.twoFactorSecretEnc)
            : prev.twoFactorEnabled,
      },
    });
    store.security.settings = nextMerged.settings;

    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    recordSecurityEvent(store.security, {
      category: 'security',
      severity: 'info',
      actor: session?.adminName || 'Super Admin',
      role: session?.role || 'super_admin',
      ip: normalizeClientIp(req.ip),
      action: 'Updated security configuration policies',
      details: `WAF:${nextMerged.settings.wafEnabled ? 'ON' : 'OFF'} · RateLimit:${nextMerged.settings.rateLimitEnabled ? 'ON' : 'OFF'} · HSTS:${nextMerged.settings.hstsEnabled ? 'ON' : 'OFF'}`,
    });
    saveStore(store);
    res.json({
      security: sanitizeSecurityStateForClient(store.security),
      vulnerability: runVulnerabilityScan(
        store.security,
        Boolean(process.env.ADMIN_PASSCODE?.trim()),
        path.resolve(process.cwd(), 'package.json')
      ),
    });
  });

  // Module 01: Two-Factor Authentication Setup / Verify / Disable
  app.post('/api/admin/security/2fa/setup', requireTabAccess('security', 'write'), async (req, res) => {
    const secret = generateTotpSecretBase32();
    const accountLabel = store.security.settings.adminUsername || 'admin';
    const issuer = store.siteConfig.brand.name || 'AB IT Support';
    const otpauthUrl = buildOtpAuthUri(accountLabel, issuer, secret);
    const qrDataUrl = await QRCode.toDataURL(otpauthUrl, { width: 200, margin: 1 });
    const setupId = crypto.randomUUID();
    pending2faSecrets.set(setupId, { secret, exp: Date.now() + 10 * 60 * 1000 });
    res.json({ setupId, secret, otpauthUrl, qrDataUrl });
  });

  app.post('/api/admin/security/2fa/verify', requireTabAccess('security', 'write'), (req, res) => {
    const setupId = sanitizeString(req.body?.setupId, 80);
    const code = sanitizeString(req.body?.code, 12);
    const pending = pending2faSecrets.get(setupId);
    if (!pending || pending.exp < Date.now()) {
      res.status(400).json({ error: '2FA setup session expired. Please generate a new QR code.' });
      return;
    }
    if (!verifyTotpCode(pending.secret, code)) {
      res.status(400).json({ error: 'Verification code does not match. Check device time and retry.' });
      return;
    }
    store.security.settings.twoFactorSecretEnc = encryptSensitiveText(
      pending.secret,
      PERSISTENT_ENCRYPTION_KEY
    );
    store.security.settings.twoFactorEnabled = true;
    pending2faSecrets.delete(setupId);

    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    recordSecurityEvent(store.security, {
      category: 'security',
      severity: 'info',
      actor: session?.adminName || 'Super Admin',
      role: session?.role || 'super_admin',
      ip: normalizeClientIp(req.ip),
      action: 'Enabled & verified TOTP 2FA protection',
      details: 'Encrypted TOTP secret stored securely with AES-256-GCM.',
    });
    saveStore(store);
    res.json({ security: sanitizeSecurityStateForClient(store.security) });
  });

  app.post('/api/admin/security/2fa/disable', requireTabAccess('security', 'write'), (req, res) => {
    store.security.settings.twoFactorEnabled = false;
    store.security.settings.twoFactorSecretEnc = '';
    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    recordSecurityEvent(
      store.security,
      {
        category: 'security',
        severity: 'warning',
        actor: session?.adminName || 'Super Admin',
        role: session?.role || 'super_admin',
        ip: normalizeClientIp(req.ip),
        action: 'Disabled Two-Factor Authentication',
        details: 'Portal 2FA protection turned off.',
      },
      {
        type: 'policy',
        title: 'Two-Factor Authentication Disabled',
        message: '2FA was turned off on the Management Portal.',
      }
    );
    saveStore(store);
    res.json({ security: sanitizeSecurityStateForClient(store.security) });
  });

  // Module 02: RBAC Users & Role Permissions
  app.post('/api/admin/security/users', requireTabAccess('security', 'write'), (req, res) => {
    const username = sanitizeString(req.body?.username, 50).toLowerCase().replace(/[^a-z0-9._-]/g, '');
    const fullName = sanitizeString(req.body?.fullName, 100);
    const email = sanitizeString(req.body?.email, 140).toLowerCase();
    const role = (['super_admin', 'admin', 'staff', 'technician', 'student'].includes(req.body?.role)
      ? req.body.role
      : 'staff') as SecurityRole;
    const password = typeof req.body?.password === 'string' ? req.body.password : '';
    const useCustomTabPermissions = Boolean(req.body?.useCustomTabPermissions);
    const customTabPermissions: Partial<Record<PortalTabKey, TabPermissionRule>> = {};
    if (req.body?.customTabPermissions && typeof req.body.customTabPermissions === 'object') {
      const rawCustom = req.body.customTabPermissions as Partial<
        Record<PortalTabKey, Partial<TabPermissionRule>>
      >;
      for (const key of ALL_PORTAL_TAB_KEYS) {
        if (rawCustom[key]) {
          customTabPermissions[key] = normalizeTabRule(rawCustom[key]);
        }
      }
    }

    if (username.length < 3 || fullName.length < 2) {
      res.status(400).json({ error: 'Username (min 3 chars) and Full Name are required.' });
      return;
    }
    if (password.length < 8) {
      res.status(400).json({ error: 'Password must be at least 8 characters.' });
      return;
    }
    if (
      username === (store.security.settings.adminUsername || 'admin').toLowerCase() ||
      store.security.users.some((u) => u.username.toLowerCase() === username)
    ) {
      res.status(409).json({ error: 'Username already exists.' });
      return;
    }

    const { salt, hash } = hashPassword(password);
    const record: SecurityUserCredentialRecord = {
      id: crypto.randomUUID(),
      username,
      fullName,
      email,
      role,
      status: 'active',
      twoFactorEnabled: false,
      useCustomTabPermissions,
      customTabPermissions,
      salt,
      hash,
      createdAt: new Date().toISOString(),
    };
    store.security.users.unshift(record);
    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    recordSecurityEvent(store.security, {
      category: 'admin',
      severity: 'info',
      actor: session?.adminName || 'Super Admin',
      role: session?.role || 'super_admin',
      ip: normalizeClientIp(req.ip),
      action: `Created portal user ${username}`,
      details: `Assigned role: ${role}${useCustomTabPermissions ? ' (custom tab permissions)' : ''}`,
    });
    saveStore(store);
    res.status(201).json({
      user: toPublicSecurityUser(record),
      security: sanitizeSecurityStateForClient(store.security),
    });
  });

  app.patch('/api/admin/security/users/:id', requireTabAccess('security', 'write'), (req, res) => {
    const user = store.security.users.find((u) => u.id === req.params.id);
    if (!user) {
      res.status(404).json({ error: 'Portal user not found.' });
      return;
    }
    if (['super_admin', 'admin', 'staff', 'technician', 'student'].includes(req.body?.role)) {
      user.role = req.body.role as SecurityRole;
    }
    if (req.body?.status === 'active' || req.body?.status === 'suspended') {
      user.status = req.body.status;
    }
    if (typeof req.body?.fullName === 'string' && req.body.fullName.trim().length >= 2) {
      user.fullName = sanitizeString(req.body.fullName, 100);
    }
    if (typeof req.body?.password === 'string' && req.body.password.length >= 8) {
      const { salt, hash } = hashPassword(req.body.password);
      user.salt = salt;
      user.hash = hash;
    }
    if (req.body?.useCustomTabPermissions !== undefined) {
      user.useCustomTabPermissions = Boolean(req.body.useCustomTabPermissions);
    }
    if (req.body?.customTabPermissions && typeof req.body.customTabPermissions === 'object') {
      const rawCustom = req.body.customTabPermissions as Partial<
        Record<PortalTabKey, Partial<TabPermissionRule>>
      >;
      const nextCustom: Partial<Record<PortalTabKey, TabPermissionRule>> = {};
      for (const key of ALL_PORTAL_TAB_KEYS) {
        if (rawCustom[key]) {
          nextCustom[key] = normalizeTabRule(rawCustom[key]);
        }
      }
      user.customTabPermissions = nextCustom;
    }
    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    recordSecurityEvent(store.security, {
      category: 'admin',
      severity: 'info',
      actor: session?.adminName || 'Super Admin',
      role: session?.role || 'super_admin',
      ip: normalizeClientIp(req.ip),
      action: `Updated portal user permissions (${user.username})`,
      details: `Role: ${user.role} · Status: ${user.status} · Custom Tabs: ${user.useCustomTabPermissions ? 'Yes' : 'Role Default'}`,
    });
    saveStore(store);
    res.json({ security: sanitizeSecurityStateForClient(store.security) });
  });

  app.delete('/api/admin/security/users/:id', requireTabAccess('security', 'write'), (req, res) => {
    const before = store.security.users.length;
    store.security.users = store.security.users.filter((u) => u.id !== req.params.id);
    if (store.security.users.length === before) {
      res.status(404).json({ error: 'Portal user not found.' });
      return;
    }
    saveStore(store);
    res.json({ security: sanitizeSecurityStateForClient(store.security) });
  });

  app.put('/api/admin/security/roles', requireTabAccess('security', 'write'), (req, res) => {
    const incoming = req.body?.rolePermissions as Partial<Record<SecurityRole, RolePermissionSet>> | undefined;
    if (!incoming || typeof incoming !== 'object') {
      res.status(400).json({ error: 'Invalid rolePermissions object.' });
      return;
    }
    for (const r of ['super_admin', 'admin', 'staff', 'technician', 'student'] as SecurityRole[]) {
      const defaults = DEFAULT_ROLE_PERMISSIONS[r];
      const rawRole = incoming[r];
      const nextTabs = {} as Record<PortalTabKey, TabPermissionRule>;
      for (const tabKey of ALL_PORTAL_TAB_KEYS) {
        nextTabs[tabKey] = normalizeTabRule(rawRole?.tabs?.[tabKey] ?? defaults.tabs[tabKey]);
      }
      store.security.settings.rolePermissions[r] = syncLegacyFlagsFromTabs(
        {
          ...defaults,
          ...(rawRole ?? {}),
          tabs: nextTabs,
        },
        nextTabs
      );
    }
    // Guarantee super_admin always retains security control so nobody can lock out Super Admin
    store.security.settings.rolePermissions.super_admin.tabs.security = {
      view: true,
      read: true,
      write: true,
    };
    store.security.settings.rolePermissions.super_admin.manageSecurity = true;
    store.security.settings.rolePermissions.super_admin.manageUsers = true;
    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    recordSecurityEvent(store.security, {
      category: 'security',
      severity: 'info',
      actor: session?.adminName || 'Super Admin',
      role: session?.role || 'super_admin',
      ip: normalizeClientIp(req.ip),
      action: 'Updated RBAC role & tab permission matrix',
      details: 'Updated Student, Sales, and portal tab View/Read/Write rules.',
    });
    saveStore(store);
    res.json({ security: sanitizeSecurityStateForClient(store.security) });
  });

  // Module 04: Firewall Quick Block / Unblock IP
  app.post('/api/admin/security/firewall/block-ip', requireTabAccess('security', 'write'), (req, res) => {
    const ip = normalizeClientIp(sanitizeString(req.body?.ip, 64));
    if (!ip || ip === 'unknown') {
      res.status(400).json({ error: 'Valid IP address required.' });
      return;
    }
    if (!store.security.settings.blockedIps.includes(ip)) {
      store.security.settings.blockedIps.unshift(ip);
    }
    recordSecurityEvent(store.security, {
      category: 'firewall',
      severity: 'warning',
      actor: 'Firewall Admin',
      role: 'super_admin',
      ip: normalizeClientIp(req.ip),
      action: `Blocked IP ${ip}`,
      details: 'Manual IP firewall block applied.',
    });
    saveStore(store);
    res.json({ security: sanitizeSecurityStateForClient(store.security) });
  });

  app.post('/api/admin/security/firewall/unblock-ip', requireTabAccess('security', 'write'), (req, res) => {
    const ip = normalizeClientIp(sanitizeString(req.body?.ip, 64));
    store.security.settings.blockedIps = store.security.settings.blockedIps.filter((item) => item !== ip);
    saveStore(store);
    res.json({ security: sanitizeSecurityStateForClient(store.security) });
  });

  // Module 05: Database Security Verification Check
  app.post('/api/admin/security/database-verify', requireTabAccess('security', 'write'), (_req, res) => {
    const rawStore = fs.existsSync(STORE_PATH) ? fs.readFileSync(STORE_PATH, 'utf8') : '';
    const storeHash = crypto.createHash('sha256').update(rawStore, 'utf8').digest('hex');
    const sizeBytes = Buffer.byteLength(rawStore, 'utf8');
    recordSecurityEvent(store.security, {
      category: 'security',
      severity: 'info',
      actor: 'Database Integrity Check',
      role: 'super_admin',
      ip: '127.0.0.1',
      action: 'Database integrity & AES keystore verified',
      details: `SHA-256 ${storeHash.slice(0, 16)}... (${(sizeBytes / 1024).toFixed(1)} KB)`,
    });
    saveStore(store);
    res.json({
      verifiedAt: new Date().toISOString(),
      sha256: storeHash,
      sizeBytes,
      encryptionAlgorithm: 'AES-256-GCM',
      scryptKdf: 'N=16384, r=8, p=1',
      security: sanitizeSecurityStateForClient(store.security),
    });
  });

  // Module 06: Malware & Virus Scan
  app.post('/api/admin/security/scan-malware', requireTabAccess('security', 'write'), (req, res) => {
    const report = runDiskMalwareScan(UPLOADS_DIR, BACKUPS_DIR);
    store.security.lastMalwareScan = report;
    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    recordSecurityEvent(
      store.security,
      {
        category: 'malware',
        severity: report.threatsFound > 0 ? 'critical' : 'info',
        actor: session?.adminName || 'Security Scanner',
        role: session?.role || 'super_admin',
        ip: normalizeClientIp(req.ip),
        action: report.threatsFound > 0 ? 'Malware scan flagged suspicious files' : 'Full disk malware scan passed clean',
        details: `Scanned ${report.filesScanned} files · ${report.threatsFound} threats found.`,
      },
      report.threatsFound > 0
        ? {
            type: 'malware',
            title: 'Malware Scan Flagged Threats',
            message: `${report.threatsFound} suspicious file(s) detected in server storage.`,
          }
        : undefined
    );
    saveStore(store);
    res.json({ report, security: sanitizeSecurityStateForClient(store.security) });
  });

  // Module 07: Backup & Recovery
  app.post('/api/admin/security/backups', requireTabAccess('security', 'write'), (req, res) => {
    const rawScope = req.body?.scope;
    const scope: BackupSnapshotMeta['scope'] =
      rawScope === 'database' || rawScope === 'files' ? rawScope : 'full';
    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    const { meta } = createBackupSnapshotOnDisk(
      BACKUPS_DIR,
      store as unknown as Record<string, unknown>,
      UPLOADS_DIR,
      {
        scope,
        createdBy: session?.adminName || 'Super Admin',
        automatic: false,
        retentionCount: store.security.settings.backupRetentionCount || 14,
      }
    );
    store.security.backups.unshift(meta);
    store.security.backups = store.security.backups.slice(
      0,
      Math.max(3, store.security.settings.backupRetentionCount || 14)
    );
    store.security.settings.lastBackupAt = meta.createdAt;
    recordSecurityEvent(store.security, {
      category: 'backup',
      severity: 'info',
      actor: session?.adminName || 'Super Admin',
      role: session?.role || 'super_admin',
      ip: normalizeClientIp(req.ip),
      action: `Created ${scope} backup snapshot`,
      details: `${meta.filename} (${meta.recordSummary})`,
    });
    saveStore(store);
    res.status(201).json({ backup: meta, security: sanitizeSecurityStateForClient(store.security) });
  });

  app.get('/api/admin/security/backups/:id/download', requireTabAccess('security', 'write'), (req, res) => {
    const meta = store.security.backups.find((b) => b.id === req.params.id);
    if (!meta) {
      res.status(404).json({ error: 'Backup record not found.' });
      return;
    }
    const read = readBackupSnapshotFromDisk(BACKUPS_DIR, meta.filename, meta.checksumSha256);
    if (!read.ok) {
      res.status(404).json({ error: read.error });
      return;
    }
    res.setHeader('Content-Type', 'application/json');
    res.setHeader('Content-Disposition', `attachment; filename="${meta.filename}"`);
    res.send(read.raw);
  });

  app.post('/api/admin/security/backups/:id/restore', requireTabAccess('security', 'write'), (req, res) => {
    const meta = store.security.backups.find((b) => b.id === req.params.id);
    if (!meta) {
      res.status(404).json({ error: 'Backup record not found.' });
      return;
    }
    const read = readBackupSnapshotFromDisk(BACKUPS_DIR, meta.filename, meta.checksumSha256);
    if (!read.ok) {
      res.status(400).json({ error: read.error });
      return;
    }
    const restoredStore = read.parsed.store as Partial<PortalStore> | undefined;
    if (!restoredStore || typeof restoredStore !== 'object') {
      res.status(400).json({ error: 'This backup is a file-manifest only and does not include database records.' });
      return;
    }

    // Create automatic safety snapshot before overwriting live store
    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    createBackupSnapshotOnDisk(
      BACKUPS_DIR,
      store as unknown as Record<string, unknown>,
      UPLOADS_DIR,
      {
        scope: 'database',
        createdBy: 'Pre-Restore Safety Snapshot',
        automatic: true,
        retentionCount: store.security.settings.backupRetentionCount || 14,
      }
    );

    if (restoredStore.siteConfig) store.siteConfig = restoredStore.siteConfig;
    if (Array.isArray(restoredStore.tickets)) store.tickets = restoredStore.tickets;
    if (Array.isArray(restoredStore.orders)) store.orders = restoredStore.orders;
    if (Array.isArray(restoredStore.reviews)) store.reviews = restoredStore.reviews;
    if (restoredStore.studentSystem) {
      store.studentSystem = normalizeStudentSystem(restoredStore.studentSystem);
    }

    recordSecurityEvent(store.security, {
      category: 'backup',
      severity: 'warning',
      actor: session?.adminName || 'Super Admin',
      role: session?.role || 'super_admin',
      ip: normalizeClientIp(req.ip),
      action: `Restored system data from ${meta.filename}`,
      details: `SHA-256 verified (${meta.checksumSha256.slice(0, 12)}...).`,
    });
    saveStore(store);
    res.json({
      ok: true,
      siteConfig: store.siteConfig,
      security: sanitizeSecurityStateForClient(store.security),
    });
  });

  app.delete('/api/admin/security/backups/:id', requireTabAccess('security', 'write'), (req, res) => {
    const meta = store.security.backups.find((b) => b.id === req.params.id);
    if (!meta) {
      res.status(404).json({ error: 'Backup record not found.' });
      return;
    }
    deleteBackupSnapshotOnDisk(BACKUPS_DIR, meta.filename);
    store.security.backups = store.security.backups.filter((b) => b.id !== req.params.id);
    saveStore(store);
    res.json({ security: sanitizeSecurityStateForClient(store.security) });
  });

  // Module 10: Vulnerability Scan
  app.post('/api/admin/security/vulnerability-scan', requireTabAccess('security', 'write'), (_req, res) => {
    const scan = runVulnerabilityScan(
      store.security,
      Boolean(process.env.ADMIN_PASSCODE?.trim()),
      path.resolve(process.cwd(), 'package.json')
    );
    res.json({ vulnerability: scan });
  });

  // Module 11: Scoped API Tokens (SHA-256 hashed, secret returned ONCE at creation)
  app.post('/api/admin/security/api-tokens', requireTabAccess('security', 'write'), (req, res) => {
    const name = sanitizeString(req.body?.name, 80);
    const role = (['admin', 'staff', 'technician', 'super_admin'].includes(req.body?.role)
      ? req.body.role
      : 'admin') as SecurityRole;
    const expiryDays = Math.max(1, Math.min(365, Number(req.body?.expiryDays || 90)));
    const scopes = Array.isArray(req.body?.scopes)
      ? (req.body.scopes as unknown[]).map((s) => sanitizeString(s, 40)).filter(Boolean)
      : ['read:tickets', 'read:students'];

    if (name.length < 2) {
      res.status(400).json({ error: 'Token name is required.' });
      return;
    }

    const { rawToken, prefix, tokenHash } = generateApiToken();
    const session = (req as express.Request & { adminSession?: SessionPayload }).adminSession;
    const now = new Date();
    const expiresAt = new Date(now.getTime() + expiryDays * 86400 * 1000).toISOString();

    store.security.apiTokens.unshift({
      id: crypto.randomUUID(),
      name,
      prefix,
      tokenHash,
      role,
      scopes,
      createdBy: session?.adminName || 'Super Admin',
      createdAt: now.toISOString(),
      expiresAt,
      revoked: false,
    });
    recordSecurityEvent(store.security, {
      category: 'api',
      severity: 'info',
      actor: session?.adminName || 'Super Admin',
      role: session?.role || 'super_admin',
      ip: normalizeClientIp(req.ip),
      action: `Issued scoped API token "${name}"`,
      details: `Prefix: ${prefix}... · Role: ${role}`,
    });
    saveStore(store);

    res.status(201).json({
      plaintextToken: rawToken,
      security: sanitizeSecurityStateForClient(store.security),
    });
  });

  app.delete('/api/admin/security/api-tokens/:id', requireTabAccess('security', 'write'), (req, res) => {
    const tokenItem = store.security.apiTokens.find((t) => t.id === req.params.id);
    if (!tokenItem) {
      res.status(404).json({ error: 'API token not found.' });
      return;
    }
    tokenItem.revoked = true;
    saveStore(store);
    res.json({ security: sanitizeSecurityStateForClient(store.security) });
  });

  // Module 14: Security Alerts Inbox Management
  app.post('/api/admin/security/alerts/mark-read', requireTabAccess('security', 'write'), (_req, res) => {
    for (const a of store.security.alerts) {
      a.read = true;
    }
    saveStore(store);
    res.json({ security: sanitizeSecurityStateForClient(store.security) });
  });

  app.post('/api/admin/security/alerts/clear', requireTabAccess('security', 'write'), (_req, res) => {
    store.security.alerts = [];
    saveStore(store);
    res.json({ security: sanitizeSecurityStateForClient(store.security) });
  });

  // Public: QR Verification lookup by Certificate Number (returns non-sensitive certificate summary only)
  app.get('/api/certificates/verify/:certificateNumber', (req, res) => {
    const rawCertNo = sanitizeString(req.params.certificateNumber, 80).toLowerCase();
    if (!rawCertNo) {
      res.status(400).json({ found: false, error: 'Certificate number is required.' });
      return;
    }
    const cert = store.studentSystem.certificates.find(
      (c) => c.certificateNumber.trim().toLowerCase() === rawCertNo
    );
    if (!cert) {
      res.status(404).json({ found: false, error: 'Certificate record not found.' });
      return;
    }
    const stu = store.studentSystem.students.find((s) => s.id === cert.studentId);
    const fac = store.studentSystem.faculties.find((f) => f.id === stu?.facultyId);

    res.json({
      found: true,
      certificate: {
        certificateNumber: cert.certificateNumber,
        certificateType: cert.certificateType,
        studentCode: cert.studentCode || stu?.studentCode || '',
        studentName: cert.studentName || stu?.fullName || '',
        courseName: cert.courseName || fac?.name || '',
        courseDuration: cert.courseDuration || fac?.duration || '',
        gradeOrGpa: cert.gradeOrGpa || '',
        issueDate: cert.issueDate,
        panNumber: cert.panNumber || store.studentSystem.settings.panNumber || '',
        directorName: cert.issuedBy || store.studentSystem.settings.certificateSignatory || '',
        directorTitle: cert.directorTitle || store.studentSystem.settings.signatoryTitle || 'Director',
        status: cert.status,
        institutionName:
          store.studentSystem.settings.institutionName || store.siteConfig.brand.name,
      },
    });
  });

  // Vite dev middleware or production static assets
  if (process.env.NODE_ENV !== 'production') {
    const vite = await createViteServer({
      server: { middlewareMode: true },
      appType: 'spa',
    });
    app.use(vite.middlewares);
  } else {
    const distDir = path.resolve(process.cwd(), 'dist');
    app.use(express.static(distDir));
    app.get('*', (_req, res) => {
      res.sendFile(path.resolve(distDir, 'index.html'));
    });
  }

  app.listen(PORT, '0.0.0.0', () => {
    console.log(`AB IT SUPPORT server running on http://0.0.0.0:${PORT}`);
  });
}

startServer();
