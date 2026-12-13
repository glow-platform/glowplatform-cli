#!/usr/bin/env node
import { chmodSync, closeSync, copyFileSync, existsSync, fsyncSync, lstatSync, mkdirSync, openSync, readdirSync, readFileSync, realpathSync, renameSync, rmdirSync, rmSync, watch, writeFileSync, writeSync } from "node:fs";
import { createHash, createHmac, randomBytes, timingSafeEqual } from "node:crypto";
import { homedir, hostname, userInfo } from "node:os";
import { createInterface } from "node:readline";
import { dirname, isAbsolute, join } from "node:path";
import { spawn } from "node:child_process";
import net from "node:net";
import { fileURLToPath, pathToFileURL } from "node:url";
export const VERSION = "0.5.0";
const SURVEY_ANSWER = 2;
export const DEFAULT_API = "https://api.glowplatform.app";
export const SECRET_MAX_BYTES = 64 * 1024;
const WARN_EXPIRY_MS = 3 * 86_400_000;
export class CliError extends Error {
  code        ;
  retryAfterMs         ;
  constructor(message        , code = 1, retryAfterMs         ) {
    super(message);
    this.code = code;
    this.retryAfterMs = retryAfterMs;
  }
}
const usage = (message        ) => new CliError(message, 2);
export function clean(s         )         {
  return String(s ?? "").replace(/[\u0000-\u0008\u000b-\u001f\u007f-\u009f]/g, "?");
}
export function jsonOut(v         )         {
  return JSON.stringify(v, null, 2).replace(/[\u007f-\u009f]/g, (c) => `\\u${c.charCodeAt(0).toString(16).padStart(4, "0")}`);
}
function table(rows            )           {
  const w = rows[0]?.map((_, i) => Math.max(...rows.map((r) => (r[i] ?? "").length))) ?? [];
  return rows.map((r) => r.map((c, i) => (i === r.length - 1 ? c : c.padEnd(w[i]))).join("  ").trimEnd());
}
function every(seconds        )         {
  if (!Number.isFinite(seconds) || seconds <= 0) return "hour";
  if (seconds % 3600 === 0) return seconds === 3600 ? "hour" : `${seconds / 3600} hours`;
  if (seconds % 60 === 0) return seconds === 60 ? "minute" : `${seconds / 60} minutes`;
  return `${seconds} seconds`;
}
function when(s         )         {
  if (!s) return "-";
  const t = new Date(String(s));
  return Number.isNaN(t.getTime()) ? clean(s) : t.toISOString().replace(/\.\d{3}Z$/, "Z");
}
async function billingClient(c     )                  {
  const asked = flag(c.args, "client");
  if (asked !== undefined) {
    if (!/^[a-z][a-z0-9]{2,39}$/.test(asked)) throw usage("--client takes a Client id, such as acme.");
    return asked;
  }
  const w = await c.api().ok("GET", "/whoami");
  const mine           = Array.isArray(w.creatorOf) ? w.creatorOf : [];
  if (mine.length === 1) return mine[0];
  throw usage(mine.length ? `You create Apps for ${mine.join(", ")}: name one with --client.` : "Name the Client with --client <client>.");
}
function subscribedLine(b     )         {
  if (b.already) return `${clean(b.app)} already has subscription ${clean(b.subscription)} (${clean(b.status)}); nothing was charged.`;
  const what = b.extra ? `as an extra App, ${clean(b.extra)}` : `on the ${clean(b.plan)} plan`;
  return `${clean(b.app)}: subscribed ${what} (${clean(b.subscription)}, ${clean(b.status)}); the rest of this month was charged to the card now${b.invoice ? ` (${clean(b.invoice)})` : ""}${b.coupon ? `, with ${clean(b.coupon)}` : ""}.`;
}
async function billingSetup(c     , client        )                {
  const ask = async (q        ) => (c.io.ask ? c.io.ask(q) : c.io.prompt(q));
  const yes = async (q        ) => /^(y|yes)$/i.test((await ask(q)).trim());
  const b = await c.api().ok("GET", `/clients/${client}/billing`);
  const row = b.billing;
  if (!row || row.mode !== "stripe") throw new CliError(`${client} is not billed by card${row ? " (it is billed by invoice)" : ""}: move it first with glow client billing ${client} --card.`);
  c.io.out(`Setting up card billing for ${clean(client)} (billed to ${clean(row.name)} <${clean(row.email)}>). Nothing stops while you do: its Apps keep serving.`);
  const s = await c.api().ok("GET", `/clients/${client}/billing/card`);
  if (s.status === "card") {
    c.io.out(`1. Card: on file. Change it any time with glow billing portal --client ${clean(client)}.`);
  } else {
    if (!(await yes("1. Card: none yet. Open Stripe's page to add it, with its billing address? [y/N] "))) {
      c.io.out(`Stopped before the card. Run glow billing setup --client ${clean(client)} when you are ready; nothing was changed.`);
      return;
    }
    const k = await c.api().ok("POST", `/clients/${client}/billing/checkout`, { name: row.name, email: row.email });
    if (k.status === "none") {
      const url = String(k.checkout?.url ?? "");
      c.io.out(`   Add the card on Stripe's page (it expires ${when(k.checkout?.expiresAt)}):`);
      c.io.out(`     ${clean(url)}`);
      if (c.io.stdoutIsTty && /^https:\/\/checkout\.stripe\.com\//.test(url)) c.io.openUrl(url);
      c.io.out("   Waiting for Stripe to confirm the card...");
      const until = Date.parse(String(k.checkout?.expiresAt ?? "")) || Date.now() + 30 * 60_000;
      for (;;) {
        if (Date.now() >= until) throw new CliError(`Stripe did not confirm a card for ${client} before the page expired. Run glow billing setup --client ${client} again.`);
        await c.sleep(3_000);
        if ((await c.api().ok("GET", `/clients/${client}/billing/card`)).status === "card") break;
      }
    }
    c.io.out("   The card is on file.");
  }
  const apps        = Array.isArray(b.apps) ? b.apps : [];
  const unbilled           = [];
  let waiting = 0;
  for (const a of apps) {
    const label = a.name ? `${clean(a.name)} (${clean(a.app)})` : clean(a.app);
    if (a.subscription) {
      c.io.out(`2. ${label}: already subscribed (${clean(a.subscription.id)}).`);
      continue;
    }
    waiting++;
    const plan = a.plan ? `its ${clean(a.plan)} plan` : "its plan";
    if (await yes(`2. ${label}: subscribe it on ${plan} now? The card is charged for the rest of this month. (n leaves it unbilled) [y/N] `)) {
      c.io.out(`   ${subscribedLine(await c.api().ok("POST", `/apps/${a.app}/billing/subscribe`, {}))}`);
    } else {
      unbilled.push(a.app);
      c.io.out(`   ${label} stays unbilled. Subscribe it later with glow billing subscribe ${clean(a.app)}.`);
    }
  }
  if (!waiting) c.io.out("2. No App is waiting for a subscription.");
  await c.api().ok("POST", `/clients/${client}/billing/setup`, { done: true, unbilled });
  c.io.out(`${clean(client)}'s card billing is set up. See each App with glow billing status <app>; change a plan with glow billing plan <app> <plan>.`);
}
const usdOf = (cents         ) => `US$${(Number(cents ?? 0) / 100).toFixed(2)}`;
const moneyOf = (cents         , currency         ) => `${currency === "cad" ? "CA$" : "US$"}${(Number(cents ?? 0) / 100).toFixed(2)}`;
function quoteText(q     )           {
  const card = q.card ? `card: ${clean(q.card.brand)} ending ${clean(q.card.last4)}` : `payment method: ${q.method && q.method !== "card" ? `${clean(q.method)}, ` : ""}the one on file`;
  const what = q.addon ? `${q.addon.quantity === 1 ? "An extra Dev Environment" : `${clean(q.addon.quantity)} extra Dev Environments`}` : q.worker ? "The always-awake job worker, on top of the Standard plan" : q.extra ? `An extra App, ${clean(q.extra)}` : `The ${clean(q.plan)} plan${q.from ? ` (from ${clean(q.from)})` : ""}${q.contract ? " at its contract price" : ""}`;
  const usdOf = (cents         ) => moneyOf(cents, q.currency);
  return [
    ...(q.why ? [clean(q.why)] : []),
    `Client: ${clean(q.client)}; ${card}.`,
    `${what}: ${usdOf(q.monthlyCents)} a month${q.addon || q.worker ? " from the next renewal, before tax" : ""}.`,
    `Charged today: ${usdOf(q.todayCents)}${q.discountCents ? `, after a ${usdOf(q.discountCents)} discount` : ""}${q.balanceCents ? `, ${usdOf(Math.abs(q.balanceCents))} from the Client's balance` : ""}, with ${usdOf(q.taxCents)} tax.`,
    `Next renewal: ${clean(String(q.renewsAt ?? "").slice(0, 10))}.`,
    ...(q.contract ? [`All usage is included, fixed for ${clean(q.contract.termMonths)} months from today.`] : []),
    `Quote ${clean(q.id)}, good for 30 minutes.`,
  ];
}
async function yesTo(c     , line        , ask                    , question                    )                         {
  const given = flag(c.args, "yes-quote");
  if (given) return given;
  if (has(c.args, "yes")) throw usage(`--yes takes the quote's id (q_...), the one ${line} shows: a bare --yes is not a yes to a price.`);
  const q = await ask();
  if (!c.io.stdinIsTty || c.json) {
    if (c.json) c.io.out(jsonOut({ confirmed: false, quote: q }));
    else for (const l of quoteText(q)) c.io.out(l);
    throw new CliError(`Nothing was charged. To agree to this price without a terminal: ${line} --yes ${clean(q.id)}`, 2);
  }
  for (const l of quoteText(q)) c.io.err(l);
  const a = (await (c.io.ask ? c.io.ask(`${question(q)} (y/N) `) : c.io.prompt(`${question(q)} (y/N) `))).trim().toLowerCase();
  if (a !== "y" && a !== "yes") {
    c.io.err("Nothing was charged.");
    return null;
  }
  return String(q.id);
}
export const PLATFORM_TERMS = Object.freeze({ version: "2026-12-10", url: "https://glowplatform.app/terms" });
const BOOLEAN = new Set(["agree-terms", "confirm-addon", "yes", "once", "json", "wait", "print", "editor", "help", "version", "operator", "shopify", "rw", "accept-webhook-loss", "offline", "no-migrate", "no-shopify", "invite", "new-client", "revoke", "clients-own", "agency", "pre", "post", "app-deleted", "no-app", "no-store", "files", "now", "external", "card", "list", "dry-run", "full", "unused", "with-extras", "client-asked", "restart", "proven"]);
const QUOTE_ARG = /^q_[A-Za-z0-9]{20}$/;
const ALIASES                         = { a: "app", h: "help", v: "version", m: "message" };
export function parseArgs(argv          )       {
  const out       = { positionals: [], flags: new Map(), rest: null, valued: [] };
  const add = (k        , v        ) => out.flags.set(k, [...(out.flags.get(k) ?? []), v]);
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--") {
      out.rest = argv.slice(i + 1);
      break;
    }
    let m = /^--([a-z][a-z0-9-]*)(?:=(.*))?$/s.exec(a) ?? /^-([a-z])$/.exec(a);
    if (!m) {
      if (a.startsWith("-") && a !== "-") throw usage(`Unknown option ${clean(a)}.`);
      out.positionals.push(a);
      continue;
    }
    const name = ALIASES[m[1]] ?? m[1];
    if (name === "yes" && (m[2] !== undefined ? QUOTE_ARG.test(m[2]) : QUOTE_ARG.test(argv[i + 1] ?? ""))) {
      add("yes-quote", m[2] ?? argv[++i]);
      add(name, "true");
    } else if (m[2] !== undefined) {
      if (BOOLEAN.has(name)) out.valued.push(name);
      add(name, m[2]);
    } else if (BOOLEAN.has(name)) {
      add(name, "true");
    } else {
      if (i + 1 >= argv.length) throw usage(`--${name} needs a value.`);
      add(name, argv[++i]);
    }
  }
  return out;
}
const flag = (a      , name        )                     => a.flags.get(name)?.at(-1);
const has = (a      , name        ) => a.flags.has(name);
export function configDir(env                    = process.env, platform = process.platform)         {
  if (env.GLOW_CONFIG_DIR && isAbsolute(env.GLOW_CONFIG_DIR)) return env.GLOW_CONFIG_DIR;
  if (platform === "win32" && env.APPDATA) return join(env.APPDATA, "glow");
  const base = env.XDG_CONFIG_HOME && isAbsolute(env.XDG_CONFIG_HOME) ? env.XDG_CONFIG_HOME : join(homedir(), ".config");
  return join(base, "glow");
}
export function readCredentials(dir        , warn                      = () => {})              {
  const file = join(dir, "credentials.json");
  let st;
  try {
    st = lstatSync(file);
  } catch {
    return {};
  }
  if (!st.isFile()) throw new CliError(`${file} is not a regular file; remove it and run glow login.`);
  if (process.platform !== "win32" && (st.mode & 0o077) !== 0) {
    chmodSync(file, 0o600);
    warn(`glow: ${file} was readable by others (mode ${(st.mode & 0o777).toString(8)}); it is 0600 now. If anyone else could have read it, run \`glow sessions\` and revoke what you do not recognise.`);
  }
  try {
    const parsed = JSON.parse(readFileSync(file, "utf8"));
    return parsed && typeof parsed === "object" ? parsed : {};
  } catch {
    throw new CliError(`${file} is not readable JSON; remove it and run glow login.`);
  }
}
export function writeCredentials(dir        , creds             )       {
  writePrivateJson(dir, "credentials.json", creds);
}
function writePrivateJson(dir        , name        , value         )       {
  mkdirSync(dir, { recursive: true, mode: 0o700 });
  if (process.platform !== "win32") chmodSync(dir, 0o700);
  const file = join(dir, name);
  const tmp = `${file}.${process.pid}.tmp`;
  rmSync(tmp, { force: true });
  const fd = openSync(tmp, "wx", 0o600);
  try {
    writeSync(fd, `${JSON.stringify(value, null, 2)}\n`);
    fsyncSync(fd);
  } finally {
    closeSync(fd);
  }
  if (process.platform !== "win32") chmodSync(tmp, 0o600);
  renameSync(tmp, file);
}
const EXPIRY_FILE = "session-expiry.json";
export const tokenHash = (token        )         => createHash("sha256").update(token).digest("hex");
export function readSessionExpiry(dir        )                {
  try {
    const parsed = JSON.parse(readFileSync(join(dir, EXPIRY_FILE), "utf8"));
    return parsed && typeof parsed === "object" && !Array.isArray(parsed) ? parsed : {};
  } catch {
    return {};
  }
}
export function withSlide(dir        , base        , s               )                {
  if (!s) return s;
  const e = readSessionExpiry(dir)[base];
  if (!e || e.tokenHash !== tokenHash(s.token) || Number.isNaN(Date.parse(e.expiresAt)) || Number.isNaN(Date.parse(e.endsBy))) return s;
  return { ...s, expiresAt: e.expiresAt, endsBy: e.endsBy };
}
export function apiBase(raw        )         {
  let u     ;
  try {
    u = new URL(raw);
  } catch {
    throw usage(`--api ${clean(raw)} is not a URL.`);
  }
  const local = ["localhost", "127.0.0.1", "[::1]"].includes(u.hostname);
  if (u.protocol !== "https:" && !(u.protocol === "http:" && local)) throw usage(`--api must be https:// (plain http only to this machine): ${clean(raw)}.`);
  if (u.username || u.password || u.search || u.hash) throw usage("--api takes no credentials, query or fragment.");
  return `${u.origin}${u.pathname.replace(/\/+$/, "")}`;
}
function retryAfter(value               , now        )                     {
  if (value === null) return undefined;
  const v = value.trim();
  if (/^\d+$/.test(v)) {
    const ms = Number(v) * 1000;
    return Number.isSafeInteger(ms) ? ms : undefined;
  }
  if (!/[a-z]{3}/i.test(v)) return undefined;
  const date = Date.parse(v);
  return Number.isFinite(date) ? Math.max(0, date - now) : undefined;
}
function clientFlag(c     )         {
  const client = flag(c.args, "client") ?? "";
  if (!/^[a-z][a-z0-9]{2,39}$/.test(client)) throw usage("Name the Client: --client <client id>.");
  return client;
}
const RESET_FOLLOW_MS = 40 * 60_000;
const RESET_POLL_MS = 1_000;
const RESET_STEPS                         = {
  "waiting-for-prepare": "Waiting for the App's database to finish being prepared...",
  "stopping-app": "Stopping the App...",
  rebuilding: "Dropping the database and rebuilding it from the migrations and seed...",
};
async function sleepFor(sleep                               , ms        )                {
  while (ms > 0) {
    const part = Math.min(ms, 2_147_483_647);
    await sleep(part);
    ms -= part;
  }
}
export class Api {
  base        ;
  bearer               ;
  fetch              ;
  now              ;
  session                                               = null;
  constructor(base        , bearer               , f               = fetch, now = Date.now) {
    this.base = base;
    this.bearer = bearer;
    this.fetch = f;
    this.now = now;
  }
  async call(method                , path        , body          , query                                     )                 {
    const qs = new URLSearchParams();
    for (const [k, v] of Object.entries(query ?? {})) if (v !== undefined) qs.set(k, v);
    const url = `${this.base}/cli/v1${path}${qs.size ? `?${qs}` : ""}`;
    const headers                         = { "user-agent": `glow-cli/${VERSION}`, accept: "application/json" };
    if (this.bearer) headers.authorization = `Bearer ${this.bearer}`;
    if (body !== undefined) headers["content-type"] = "application/json";
    let res          ;
    let text        ;
    try {
      res = await this.fetch(url, { method, headers, body: body === undefined ? undefined : JSON.stringify(body), redirect: "error", signal: AbortSignal.timeout(120_000) });
      text = await res.text();
    } catch (error) {
      throw new CliError(`Could not reach ${this.base}: ${clean((error         ).message)}.`);
    }
    const retryAfterMs = retryAfter(res.headers.get("retry-after"), this.now());
    const exp = res.headers.get("glow-session-expires");
    const cap = res.headers.get("glow-session-ends-by");
    if (exp && cap && !Number.isNaN(Date.parse(exp)) && !Number.isNaN(Date.parse(cap))) this.session = { expiresAt: exp, endsBy: cap };
    let json      = null;
    try {
      json = text ? JSON.parse(text) : null;
    } catch {
      json = null;
    }
    return { status: res.status, body: json, retryAfterMs };
  }
  async ok(method                , path        , body          , query                                     )               {
    const r = await this.call(method, path, body, query);
    if (r.status >= 200 && r.status < 300) return r.body;
    throw refusal(r);
  }
}
export function refusal(r       )           {
  const code = r.body?.error ? ` (${clean(r.body.error)})` : "";
  const msg = r.body?.message ? clean(r.body.message) : `the Glow Platform API answered HTTP ${r.status}`;
  return new CliError(`${msg}${code}`, 1, r.retryAfterMs);
}
const LINK_POLL_MS = 5_000;
const CREATE_WAIT_MS = 60 * 60_000;
const PLAN_FROM                                             = {
  flag: () => "from --plan.",
  client: (client) => `the plan picked for ${client} on its billing page. Give --plan to use another.`,
  default: () => "the default. Give --plan to use another.",
};
const CREATE_POLL_MS = 5_000;
const CREATE_UNREACHED_TRIES = 3;
const FOLLOWED = new Set(["link", "checkout", "install", "shopify", "provisioning", "registry"]);
const ON_A_PERSON = new Set(["link", "checkout", "install"]);
const OPENABLE                         = {
  link: /^https?:\/\/[A-Za-z0-9.:-]+\/link\/[0-9a-f-]{36}#[A-Za-z0-9_-]{43}$/,
  checkout: /^https:\/\/checkout\.stripe\.com\//,
  install: /^https:\/\/github\.com\/apps\/[a-z0-9-]+\/installations\/new$/,
};
const LINK_WAIT_MS = 10 * 60_000;
const APP_ARG = /^[a-z0-9][a-z0-9-]{1,40}$/;
async function createCompletion(c     , v     ) {
  const completion = [];
  for (const env of ["prod", "dev"]) {
    const app = v.apps?.[env];
    const entry = v.environments?.find((e     ) => e.env === env && e.app === app);
    let base                = null;
    try { base = entry?.local === true ? c.base : typeof entry?.api === "string" ? apiBase(entry.api) : null; } catch {   }
    const follow = base && typeof app === "string" && APP_ARG.test(app) ? `glow status ${app} --api ${base}` : null;
    const unavailable = { env, app, url: null, release: null, follow, message: "status unavailable: this API did not name an accessible environment API. Run create again through the production API to observe both Apps." };
    if (!follow || !base) { completion.push(unavailable); continue; }
    try {
      const api = c.apiAt(base);
      if (!api) {
        completion.push({ ...unavailable, message: `status unavailable: sign in with glow login --api ${base}, then run ${follow}.` });
        continue;
      }
      const status = await api.ok("GET", `/apps/${encodeURIComponent(app)}/status`);
      const release = status.releases?.[0] ?? null;
      completion.push({ env, app, url: status.url ?? null, release, follow,
        message: release ? `release ${release.state} at ${release.step}${release.message || release.error ? `: ${release.message || release.error}` : ""}` : "first release pending: the template push has not appeared in release status yet." });
    } catch {
      completion.push({ ...unavailable, message: `status unavailable: the environment could not be read. Follow it with ${follow}.` });
    }
  }
  return completion;
}
async function siblingOf(c     , info     )                                                                                    {
  const sib = info?.sibling;
  if (!sib || typeof sib.app !== "string" || !APP_ARG.test(sib.app) || (sib.env !== "prod" && sib.env !== "dev")) return null;
  let base        ;
  try {
    base = apiBase(String(sib.api));
  } catch {
    return null;
  }
  const retry = `glow shopify deploy-token set ${sib.app} --env ${sib.env} --api ${base}`;
  const skip = (why        ) => {
    c.io.err(`glow: ${why}, so this stores the token for ${clean(info.env)} only. Then run: ${retry}`);
    return null;
  };
  const api = c.apiAt(base);
  if (!api) return skip(c.env.GLOW_TOKEN?.trim() ? `GLOW_TOKEN is for ${c.base}, not ${base}` : `Not signed in to ${base} (glow login --api ${base})`);
  try {
    const got = await api.ok("GET", `/apps/${sib.app}/shopify/deploy-token`, undefined, { env: sib.env });
    if (got?.env !== sib.env) return skip(`${base} answered for ${clean(got?.env)}, not ${sib.env}`);
    if (typeof got.organizationId !== "string" || !got.organizationId) return skip(`${base} names no Shopify organization for ${sib.app}`);
    if (got.organizationId !== info.organizationId)
      return skip(`${sib.app} is in Shopify organization ${clean(got.organizationId)}, not ${clean(info.organizationId)}`);
    return { api, base, app: sib.app, info: got, retry };
  } catch (error) {
    if (!(error instanceof CliError)) throw error;
    return skip(`${base} refused ${sib.app} (${error.message})`);
  }
}
function recordsToDelete(left                                            )           {
  if (!left.length) return [];
  return [
    "",
    `Shopify app record${left.length === 1 ? "" : "s"} left by deleted Dev Environments (Shopify's CLI cannot delete them; delete each on its page):`,
    ...left.map((l) => `  ${clean(l.record)}  ${clean(l.deleteAt)}`),
  ];
}
const ENV_ARG = /^e[a-z0-9]{11}$/;
const ENV_CREATE_WAIT_MS = 15 * 60_000;
const ENV_POLL_MS = 3_000;
const ENV_STEP_TRIES = 3;
function onlyAppNamed(c     )       {
  const p = c.args.positionals;
  if (p.length === 1 && !ENV_ARG.test(p[0])) throw usage(`Name the Dev Environment too: ${clean(p[0])} <env> (glow env list ${clean(p[0])} shows them).`);
}
function envArg(v                    )         {
  if (!v) throw usage("Name the Dev Environment (glow env list shows them).");
  if (!ENV_ARG.test(v)) throw usage(`${clean(v)} is not a Dev Environment id (glow env list shows them).`);
  return v;
}
function notAKey(v                    , what        )       {
  if (v !== undefined && /^gsk-/i.test(v)) throw usage(`That is a Gadget key, not ${what}. A key is accepted only at a command's hidden prompt; delete this one in Gadget if it was shared.`);
}
async function appOf(c     , own                  )                                           {
  for (const v of [c.args.positionals[0], flag(c.args, "app"), c.env.GLOW_APP]) notAKey(v, "an App id");
  const p = [...c.args.positionals];
  let app                    ;
  if (p.length && APP_ARG.test(p[0]) && (own === "names" ? /[a-z]/.test(p[0]) && !p[0].includes("=") : p.length > own)) app = p.shift();
  app ??= flag(c.args, "app") ?? c.env.GLOW_APP;
  if (own !== "names" && p.length > own) throw usage(`Too many arguments: ${clean(p.slice(own).join(" "))}.`);
  if (app) {
    if (!APP_ARG.test(app)) throw usage(`${clean(app)} is not an App id.`);
    return { app, rest: p };
  }
  const apps = ((await c.api().ok("GET", "/apps")).apps ?? []).filter((a     ) => a.role === "developer" || a.role === "maintainer");
  if (apps.length === 1) return { app: apps[0].id, rest: p };
  throw usage(apps.length ? `Which App? Name one: ${apps.map((a     ) => clean(a.id)).join(", ")} (or set GLOW_APP).` : "You have no App to act on (glow apps lists them).");
}
async function kitWrite(c     , app        , what                                  , id        )                         {
  return started(c, app, await c.api().ok("POST", `/apps/${app}/${what}`, { id }));
}
async function started(c     , app        , b     )                         {
  print(c, b, () => [clean(b.message), `Logs: glow logs ${app} --source task --execution ${clean(b.execution)}`, `State: glow run status ${app} ${clean(b.run)}`]);
  if (!has(c.args, "wait")) return;
  return follow(
    c,
    `Run ${b.run}`,
    async () => {
      const r = await c.api().ok("GET", `/apps/${app}/runs/${encodeURIComponent(b.run)}`);
      return { state: r.state === "running" ? "running" : r.state, line: `${clean(r.execution ?? b.execution)}: ${clean(r.state)}${r.error ? `: ${clean(r.error)}` : ""}` };
    },
    5_000,
  );
}
function prArg(v                    )         {
  if (!v || !/^[1-9][0-9]{0,6}$/.test(v)) throw usage("Name the pull request by its number, such as 7.");
  return v;
}
async function domainArgs(c     , verb        )                                         {
  const { app, rest } = await appOf(c, 1);
  if (rest.length !== 1 || !rest[0].includes(".")) throw usage(`glow domains ${verb} [app] <host>, with a host like shop.example.com.`);
  return { app, host: rest[0] };
}
const DOMAIN_STATE                         = { requested: "requested", record1: "waiting for record 1", certificate: "certificate issued", attached: "ready for record 2", removing: "being removed", failed: "not set up" };
const domainState = (b     )         => DOMAIN_STATE[b.state] ?? clean(b.state);
function domainLines(b     )           {
  const record = (n        , r     ) => (r ? [`record ${n}:  ${clean(r.name)}  ${clean(r.type)}  ${clean(r.value)}`] : []);
  return [`state:     ${domainState(b)}`, ...record(1, b.record1), ...record(2, b.record2), clean(b.message)];
}
function print(c     , body         , human                )       {
  if (c.json) c.io.out(jsonOut(body));
  else for (const l of human()) c.io.out(l);
}
const TERMINAL = new Set(["succeeded", "failed", "refused", "superseded", "rolled_back"]);
async function follow(c     , what        , poll                                                , everyMs = 10_000, maxMs = 30 * 60_000)                  {
  const until = c.now() + maxMs;
  let last = "";
  for (;;) {
    const s = await poll();
    if (s.line !== last) c.io.err(s.line);
    last = s.line;
    if (TERMINAL.has(s.state)) return s.state === "succeeded" ? 0 : 1;
    if (c.now() > until) throw new CliError(`${what} is still ${s.state} after ${maxMs / 60_000} minutes; follow it with glow status.`);
    await c.sleep(everyMs);
  }
}
async function secretValue(c     , name        )                  {
  const file = flag(c.args, "from-file");
  let v        ;
  if (file !== undefined) {
    try {
      v = readFileSync(file);
    } catch (error) {
      throw new CliError(`Cannot read ${clean(file)}: ${clean((error                         ).code ?? (error         ).message)}.`);
    }
  } else if (!c.io.stdinIsTty) {
    v = stripNewline(await c.io.readStdin());
  } else {
    v = stripNewline(Buffer.from(await c.io.prompt(`Value for ${name} (not shown): `), "utf8"));
  }
  if (!v.length) throw usage("The value is empty.");
  if (v.length > SECRET_MAX_BYTES) throw usage(`The value is over ${SECRET_MAX_BYTES / 1024} KiB, Secret Manager's limit.`);
  return v;
}
export function stripNewline(b        )         {
  if (b.at(-1) === 0x0a) b = b.subarray(0, b.at(-2) === 0x0d ? -2 : -1);
  return b;
}
function configLines(cfg     )           {
  return [
    `Config release ${clean(cfg.id)} (${clean(cfg.kind)}): ${clean(cfg.state)}${cfg.step ? ` at ${clean(cfg.step)}` : ""}.`,
    `  changes: ${(cfg.changes ?? []).map(clean).join(", ") || "-"}`,
    ...(cfg.waiting ? [`  ${clean(cfg.waiting)}`] : []),
    ...(cfg.error ? [`  error: ${clean(cfg.error)}`] : []),
  ];
}
async function followConfig(c     , app        , id        )                  {
  return follow(c, `Config release ${id}`, async () => {
    const r = (await c.api().ok("GET", `/apps/${app}/config/${encodeURIComponent(id)}`)).config;
    return { state: r.state, line: `${clean(r.state)}${r.step ? ` at ${clean(r.step)}` : ""}${r.waiting ? `: ${clean(r.waiting)}` : ""}${r.error ? `: ${clean(r.error)}` : ""}` };
  });
}
function slid(dir        , base        , s        , seen                                       , warn                     )         {
  if (s.expiresAt === seen.expiresAt && s.endsBy === seen.endsBy) return s;
  try {
    const all = readSessionExpiry(dir);
    all[base] = { tokenHash: tokenHash(s.token), expiresAt: seen.expiresAt, endsBy: seen.endsBy };
    writePrivateJson(dir, EXPIRY_FILE, all);
  } catch (error) {
    warn(`glow: could not record the session's new expiry in ${join(dir, EXPIRY_FILE)} (${clean((error         ).message)}).`);
  }
  return { ...s, expiresAt: seen.expiresAt, endsBy: seen.endsBy };
}
function storedFor(c     )                {
  return withSlide(c.dir, c.base, readCredentials(c.dir, c.io.err)[c.base] ?? null);
}
const CHECKOUT_FILES                                               = null;
const inCheckout = (rel                    )                => (rel ? fileURLToPath(new URL(rel, import.meta.url)) : null);
export const DEVSLOTS_FILE = inCheckout(CHECKOUT_FILES?.devslots);
const DEV_PRODUCT = /^[a-z][a-z0-9]{2,19}$/;
const DEV_SLOTS = ["a", "b", "c", "d", "e"];
const DEV_ENV_NAME = /^[A-Z][A-Z0-9_]{0,63}$/;
const DEV_ENV_DENIED = /^(PATH|HOME|SHELL|USER|LOGNAME|TMPDIR|PWD|ENV|IFS|PS[0-9]|NODE_.*|LD_.*|DYLD_.*|NPM_.*|BASH_.*|GIT_.*|SSH_.*|XDG_.*|SHOPIFY_CLI_.*|GLOW_.*|KIT_SERVICE_SECRET|TUNNEL_.*|CLOUDFLARED_.*)$/;
const DEV_HOST = /^[a-z][a-z0-9]{2,19}-[a-e]-dev\.[a-z0-9.-]+$/;
const DEV_STORE = /^[a-z0-9][a-z0-9-]*\.myshopify\.com$/;
export function relayMacInput(f                                                                                                                                                                                           )         {
  const attrs = Object.entries(f.attributes ?? {}).sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0));
  return JSON.stringify([f.t, f.seq, f.messageId ?? "", f.publishTime ?? "", attrs, f.data ?? "", f.sub ?? "", f.slot ?? "", f.nonce ?? "", f.challenge ?? ""]);
}
export function relayMac(key        , f                                     )         {
  return createHmac("sha256", key).update(relayMacInput(f)).digest("base64");
}
export function relayMacOk(key        , f                                     , mac         )          {
  if (typeof mac !== "string") return false;
  const want = Buffer.from(relayMac(key, f));
  const got = Buffer.from(mac);
  return want.length === got.length && timingSafeEqual(want, got);
}
export function devPort(index        , slot        )         {
  const s = DEV_SLOTS.indexOf(slot);
  if (!Number.isInteger(index) || index < 0 || index > 9 || s < 0) throw usage(`No port for index ${clean(index)} in slot ${clean(slot)}.`);
  return Number(`31${s}${index}`);
}
export function offlinePortIndex(product        , given                    , file               )         {
  if (given !== undefined) {
    if (!/^[0-9]$/.test(given)) throw usage("--port-index (or GLOW_DEV_PORT_INDEX) is one digit, 0 to 9.");
    return Number(given);
  }
  if (!file) throw usage(`--offline needs ${product}'s port index: this glow is not the Platform's own checkout, so pass --port-index <0-9> (or set GLOW_DEV_PORT_INDEX).`);
  let reg     ;
  try {
    reg = JSON.parse(readFileSync(file, "utf8"));
  } catch (error) {
    if ((error                         ).code === "ENOENT") {
      throw usage(`--offline needs ${product}'s port index: run glow from the Platform's own checkout (it reads ${file}), or pass --port-index <0-9> (or set GLOW_DEV_PORT_INDEX).`);
    }
    throw new CliError(`Cannot read the dev-slot registry ${file}: ${clean((error         ).message)}.`);
  }
  const products = reg && typeof reg.products === "object" && reg.products ? reg.products : {};
  const index = Object.hasOwn(products, product) ? products[product] : undefined;
  if (!Number.isInteger(index) || index < 0 || index > 9) {
    throw usage(`${file} gives ${product} no port index. Name a product it lists (${Object.keys(products).map(clean).join(", ") || "none"}), or pass --port-index <0-9>.`);
  }
  return index;
}
export function leaseEnv(env         )                         {
  if (!env || typeof env !== "object" || Array.isArray(env)) throw new CliError("The API sent no env object for the dev App.");
  const out                         = {};
  for (const [k, v] of Object.entries(env                           )) {
    if (!DEV_ENV_NAME.test(k) || DEV_ENV_DENIED.test(k) || typeof v !== "string") throw new CliError(`The API sent an env name this CLI will not set (${clean(k.slice(0, 40))}); refusing to start.`);
    out[k] = v;
  }
  return out;
}
export function processDevDeps()          {
  return {
    spawn(cmd, args, o) {
      let err                = null;
      const child = spawn(cmd, args, { env: o.env, stdio: o.inherit ? "inherit" : ["ignore", "pipe", "pipe"] });
      if (!o.inherit) {
        for (const s of [child.stdout, child.stderr]) {
          let buf = "";
          s?.on("data", (d        ) => {
            buf += d.toString("utf8");
            let i        ;
            while ((i = buf.indexOf("\n")) >= 0) {
              o.onLine?.(buf.slice(0, i));
              buf = buf.slice(i + 1);
            }
            if (buf.length > 8192) buf = buf.slice(-4096);
          });
        }
      }
      const exited = new Promise               ((resolve) => {
        child.on("error", (e                       ) => {
          err = e.code === "ENOENT" ? "not found on your PATH" : e.message;
          resolve(null);
        });
        child.on("close", (code) => resolve(code));
      });
      return { exited, startError: () => err, kill: () => void child.kill("SIGTERM") };
    },
    webSocket: (url, protocols) => new (globalThis       ).WebSocket(url, protocols),
    fetch: (...a) => fetch(...a),
    pidAlive(pid) {
      try {
        process.kill(pid, 0);
        return true;
      } catch (error) {
        return (error                         ).code === "EPERM";
      }
    },
  };
}
function childEnv(base                   , extra                        )                         {
  const out                         = {};
  for (const [k, v] of Object.entries(base)) if (typeof v === "string" && k !== "GLOW_TOKEN") out[k] = v;
  return { ...out, ...extra };
}
const RELEASE_MIGRATE = inCheckout(CHECKOUT_FILES?.migrate);
const DEV_DB_ROLE = /^[a-z_][a-z0-9_]{0,62}$/;
function devMigration(c     , dev         , env                        )                                                 {
  const given = flag(c.args, "migrate");
  if (given !== undefined) return { cmd: splitCommand(given), env };
  const appDir = dev.appDir ?? process.cwd();
  if (!existsSync(join(appDir, "db", "migrations"))) return { cmd: splitCommand("npx --no-install glow-kit migrate-jobs"), env };
  const script = dev.migrateScript ?? RELEASE_MIGRATE;
  if (!script) throw new CliError(`This App has db/migrations, and this glow is not the Platform's own checkout, which has the release migrate script. Pass --migrate "<command>".`);
  if (!existsSync(script)) {
    throw new CliError(`This App has db/migrations, but the release migrate script (${script}) is not beside this glow. Run glow from the Platform's own checkout, or pass --migrate "<command>".`);
  }
  const role = (c.env.DB_ROLE ?? userInfo().username).trim();
  if (!DEV_DB_ROLE.test(role)) throw new CliError(`Cannot migrate as database role ${JSON.stringify(role)}: set DB_ROLE to the Postgres role your database URL logs in as (lowercase letters, digits, underscore).`);
  const copy = join(appDir, "node_modules", ".glow", "migrate.mjs");
  mkdirSync(join(appDir, "node_modules", ".glow"), { recursive: true });
  copyFileSync(script, copy);
  return { cmd: ["node", copy, "--dev"], env: { ...env, GLOW_APP_ROOT: appDir, DB_ROLE: role } };
}
const splitCommand = (s        )           => s.trim().split(/\s+/).filter(Boolean);
function napper(c     , stopped               ) {
  return (ms        ) => Promise.race([sleepFor(c.sleep, ms), stopped]);
}
function checkLease(l     , slot        )           {
  const p = l?.plan;
  const ok =
    l?.lease?.slot === slot &&
    typeof l.lease.id === "string" &&
    typeof p?.host === "string" &&
    DEV_HOST.test(p.host) &&
    Number.isInteger(p.port) &&
    p.port >= 3100 &&
    p.port <= 3499 &&
    Number.isInteger(p.themePort) &&
    typeof p.store === "string" &&
    DEV_STORE.test(p.store) &&
    typeof p.database === "string" &&
    /^[a-z][a-z0-9_]{2,40}$/.test(p.database) &&
    typeof l.tunnel?.token === "string" &&
    l.tunnel.token.length > 20 &&
    typeof l.relay?.ticket === "string" &&
    typeof l.relay?.key === "string" &&
    Buffer.from(l.relay.key, "base64").length === 32 &&
    typeof l.relay?.path === "string" &&
    l.relay.path.startsWith("/cli/v1/apps/");
  if (!ok) throw new CliError("The API's answer to the lease request is not the shape this glow expects; upgrade glow or ask whoever runs the Platform.");
  return { ...l, env: leaseEnv(l.env) }            ;
}
function wsUrl(base        , path        )         {
  const u = new URL(base);
  return `${u.protocol === "https:" ? "wss:" : "ws:"}//${u.host}${u.pathname.replace(/\/+$/, "")}${path}`;
}
function takeLock(c     , dev         , product        , slot        )             {
  mkdirSync(c.dir, { recursive: true, mode: 0o700 });
  const file = join(c.dir, `dev-${product}-${slot}.lock`);
  const mine = JSON.stringify({ pid: process.pid, host: hostname(), at: new Date(c.now()).toISOString() });
  for (let attempt = 0; attempt < 2; attempt++) {
    try {
      const fd = openSync(file, "wx", 0o600);
      try {
        writeSync(fd, mine);
      } finally {
        closeSync(fd);
      }
      return () => rmSync(file, { force: true });
    } catch (error) {
      if ((error                         ).code !== "EEXIST") throw error;
      let held      = null;
      try {
        held = JSON.parse(readFileSync(file, "utf8"));
      } catch {
      }
      if (held && held.host === hostname() && Number.isInteger(held.pid) && dev.pidAlive(held.pid)) {
        throw new CliError(`Slot ${slot} of ${product} is already running here (pid ${held.pid}, since ${clean(held.at)}).`);
      }
      if (held && held.host !== hostname()) throw new CliError(`Slot ${slot} of ${product} is locked by another machine (${clean(held.host)}); remove ${file} if that is wrong.`);
      rmSync(file, { force: true });
    }
  }
  throw new CliError(`Could not take the lock ${file}.`);
}
async function devRun(c     , dev         )                  {
  const slot = flag(c.args, "slot") ?? c.env.GLOW_SLOT;
  if (!slot || !DEV_SLOTS.includes(slot)) throw usage("Which slot? glow dev --slot <a-e> (or set GLOW_SLOT); glow dev slots shows whose each one is.");
  const offline = has(c.args, "offline");
  if (c.args.positionals.length > 1) throw usage("glow dev [app] --slot <a-e> [--offline [--port-index <0-9>]] [--store <domain>] [--migrate <command>] [--no-migrate] [--database-url <url>] [-- extra shopify args]");
  if (!offline && has(c.args, "port-index")) throw usage("--port-index goes with --offline: online, the API gives the port.");
  const extra = c.args.rest ?? [];
  let lease                  = null;
  let product        ;
  let port        ;
  let themePort        ;
  let store                     = flag(c.args, "store");
  let database        ;
  const cleanups                                 = [];
  let stop             ;
  const stopped = new Promise      ((r) => (stop = r));
  const nap = napper(c, stopped);
  let leaseLost = false;
  let finishing = false;
  stopped.then(() => (finishing = true));
  process.on("SIGINT", stop);
  process.on("SIGTERM", stop);
  try {
    if (offline) {
      product = c.args.positionals[0] ?? flag(c.args, "app") ?? c.env.GLOW_APP ?? "";
      if (!DEV_PRODUCT.test(product)) throw usage(`--offline needs the product name: glow dev <product> --slot ${slot} --offline [--port-index <0-9>].`);
      port = devPort(offlinePortIndex(product, flag(c.args, "port-index") ?? c.env.GLOW_DEV_PORT_INDEX, dev.devslotsFile ?? DEVSLOTS_FILE), slot);
      themePort = port + 100;
      database = `${product}_${slot}`;
      cleanups.push(takeLock(c, dev, product, slot));
      c.io.err(`glow dev (offline): ${product} slot ${slot}, port ${port}. No tunnel and no webhook relay: webhooks do not reach this machine.`);
    } else {
      const { app } = await appOf(c, 0);
      lease = checkLease(await c.api().ok("POST", `/apps/${app}/dev/lease`, { slot }), slot);
      const taken = lease;
      product = taken.plan.product ?? app;
      port = taken.plan.port;
      themePort = taken.plan.themePort;
      store = taken.plan.store;
      database = taken.plan.database;
      cleanups.push(async () => {
        await c.api().call("POST", `/apps/${app}/dev/slots/${slot}/release`, { lease: taken.lease.id }).catch(() => {});
      });
      c.io.err(`glow dev: slot ${slot} of ${clean(product)} is yours until you stop: ${clean(taken.plan.url)} -> localhost:${port}, store ${clean(taken.plan.store)}.`);
      void (async () => {
        const every = Math.max(5, Number(taken.lease.renewEverySeconds) || 60) * 1000;
        for (;;) {
          await nap(every);
          if (leaseLost || finishing) return;
          const r = await c.api().call("POST", `/apps/${app}/dev/lease/${taken.lease.id}/renew`).catch(() => null);
          if (r && r.status === 404) {
            leaseLost = true;
            c.io.err(`glow dev: ${clean(r.body?.message ?? "the lease ended")} Stopping.`);
            stop();
            return;
          }
        }
      })();
    }
    const secret = randomBytes(24).toString("hex");
    const dbUrl = flag(c.args, "database-url") ?? `postgres://localhost:5432/${database}`;
    const env = childEnv(c.env, {
      ...(lease?.env ?? {}),
      DATABASE_URL: dbUrl,
      GLOW_ENV: "dev",
      GLOW_ADAPTER: "local",
      KIT_SERVICE_SECRET: secret,
    });
    if (lease) {
      const lines           = [];
      let ready             ;
      const up = new Promise      ((r) => (ready = r));
      const tunnel = dev.spawn("cloudflared", ["tunnel", "--no-autoupdate", "run"], {
        env: childEnv(c.env, { TUNNEL_TOKEN: lease.tunnel.token }),
        inherit: false,
        onLine: (l) => {
          lines.push(l);
          if (lines.length > 20) lines.shift();
          if (/Registered tunnel connection|Connection [0-9a-f-]+ registered/i.test(l)) ready();
        },
      });
      cleanups.push(() => tunnel.kill());
      const died = tunnel.exited.then((code) => {
        throw new CliError(
          tunnel.startError()
            ? `cloudflared ${tunnel.startError()}: install it (brew install cloudflared) and run glow dev again.`
            : `cloudflared stopped (${code}): ${clean(lines.slice(-3).join(" | ").slice(0, 300))}`,
        );
      });
      died.catch(() => {});
      await Promise.race([up, died, c.sleep(30_000).then(() => Promise.reject(new CliError("cloudflared did not connect within 30 seconds.")))]);
      c.io.err(`glow dev: tunnel ${clean(lease.tunnel.name)} is up at ${clean(lease.plan.url)}.`);
      void died.catch((e          ) => {
        if (!leaseLost && !finishing) c.io.err(`glow dev: ${e.message}`);
      });
    }
    if (!flag(c.args, "database-url")) {
      const made = dev.spawn("createdb", [database], { env: childEnv(c.env, {}), inherit: false });
      await made.exited;
    }
    if (!has(c.args, "no-migrate")) {
      const m = devMigration(c, dev, env);
      const cmd = m.cmd;
      if (!cmd.length) throw usage("--migrate takes a command.");
      c.io.err(`glow dev: migrating ${database}: ${cmd.join(" ")}`);
      const code = await dev.spawn(cmd[0], cmd.slice(1), { env: m.env, inherit: true }).exited;
      if (code !== 0) throw new CliError(`The migration (${cmd.join(" ")}) ended with ${code === null ? "an error" : `exit code ${code}`}.`);
    }
    if (lease) void relayLoop(c, dev, lease, port, secret, stopped, nap, () => leaseLost);
    if (!existsSync(join(dev.appDir ?? process.cwd(), "shopify.web.toml"))) {
      c.io.err("glow dev: no shopify.web.toml here, so shopify app dev starts only its proxy and relayed webhooks get a 500. Add one to the App's folder (the Kit's hello example has one to copy).");
    }
    const args = ["app", "dev", ...(store ? ["--store", store] : []), ...(lease ? ["--tunnel-url", `${lease.plan.url}:${port}`] : ["--use-localhost"]), "--theme-app-extension-port", String(themePort), ...extra];
    c.io.err(`glow dev: shopify ${args.join(" ")}`);
    const shopify = dev.spawn("shopify", args, { env, inherit: true });
    cleanups.push(() => shopify.kill());
    const code = await Promise.race([shopify.exited, stopped.then(() => null                 )]);
    if (shopify.startError()) throw new CliError(`shopify ${shopify.startError()}: install the Shopify CLI (npm i -g @shopify/cli) and run glow dev again.`);
    return leaseLost ? 1 : code ?? 1;
  } finally {
    finishing = true;
    process.off("SIGINT", stop);
    process.off("SIGTERM", stop);
    stop();
    for (const fn of cleanups.reverse()) await Promise.resolve(fn()).catch(() => {});
    dev.forceExit = true;
  }
}
async function relayLoop(c     , dev         , lease          , port        , secret        , stopped               , nap                                  , lost               )                {
  const key = Buffer.from(lease.relay.key, "base64");
  const appId = /^\/cli\/v1\/apps\/([a-z0-9]+)\//.exec(lease.relay.path) [1];
  let ticket                = lease.relay.ticket;
  let backoff = 1000;
  let done = false;
  stopped.then(() => (done = true));
  while (!done && !lost()) {
    let outcome                   = "again";
    let retryAfterMs = 0;
    let helloAt                    ;
    try {
      if (!ticket) ticket = (await c.api().ok("POST", `/apps/${appId}/dev/lease/${lease.lease.id}/ticket`)).ticket          ;
      if (done || lost()) return;
      outcome = await relaySession(c, dev, lease, key, wsUrl(c.base, lease.relay.path), ticket, port, secret, stopped, nap, () => { helloAt ??= c.now(); });
      if (helloAt !== undefined && c.now() - helloAt >= 30_000) backoff = 1000;
    } catch (error) {
      if (error instanceof CliError) retryAfterMs = error.retryAfterMs ?? 0;
      if (!done) c.io.err(`glow dev: relay: ${clean((error         ).message)}`);
    }
    ticket = null;
    if (outcome === "stop" || done) return;
    await nap(Math.max(backoff, retryAfterMs));
    backoff = Math.min(30_000, backoff * 2);
  }
}
function relaySession(c     , dev         , lease          , key        , url        , ticket        , port        , secret        , stopped               , nap                                  , connected            )                            {
  return new Promise((resolve) => {
    const challenge = randomBytes(32).toString("hex");
    const ws = dev.webSocket(url, [`glow-dev.${ticket}`, `glow-challenge.${challenge}`]);
    let last = -1;
    let nonce                    ;
    let finished = false;
    const end = (how                  , why         ) => {
      if (finished) return;
      finished = true;
      if (why) c.io.err(`glow dev: relay ${why}`);
      try {
        ws.close(1000);
      } catch {
      }
      resolve(how);
    };
    stopped.then(() => end("stop"));
    ws.addEventListener("error", () => end("again", "could not connect; will retry"));
    ws.addEventListener("close", (ev     ) => {
      const code = Number(ev?.code);
      if (code === 4001) end("stop", "ended: the lease is gone");
      else if (code === 4009) end("stop", "ended: another glow dev took over this slot's relay");
      else end("again");
    });
    ws.addEventListener("message", (ev     ) => {
      if (finished) return;
      let f     ;
      try {
        f = JSON.parse(String(ev.data));
      } catch {
        return end("stop", "stopped: a frame was not JSON");
      }
      if (!f || typeof f.t !== "string" || !Number.isInteger(f.seq) || !relayMacOk(key, f, f.mac)) return end("stop", "stopped: a frame failed its signature, so it did not come from this lease's Platform");
      if (f.challenge !== challenge) return end("stop", "stopped: a frame has the wrong client challenge");
      if (nonce === undefined) {
        if (f.t !== "hello" || f.seq !== 0 || typeof f.nonce !== "string" || !/^[a-f0-9]{64}$/.test(f.nonce)) return end("stop", "stopped: missing or invalid connection nonce in hello");
        nonce = f.nonce;
      } else if (f.t === "hello" || f.nonce !== nonce) {
        return end("stop", "stopped: a frame has the wrong connection nonce");
      }
      if (f.seq !== last + 1) return end("stop", `stopped: frame ${f.seq} arrived after ${last}`);
      last = f.seq;
      if (f.t === "hello") {
        connected();
        c.io.err(`glow dev: relaying ${clean(f.sub)} to localhost:${port}.`);
        return;
      }
      if (f.t !== "hook") return;
      void forwardHook(c, dev, lease, f, port, secret).then(async (verdict) => {
        if (verdict === "nack") await nap(5000);
        try {
          ws.send(JSON.stringify({ t: verdict, seq: f.seq }));
        } catch {
        }
      });
    });
  });
}
async function forwardHook(c     , dev         , lease          , f     , port        , secret        )                          {
  const topic = clean((f.attributes ?? {})["X-Shopify-Topic"] ?? "?");
  const shop = clean((f.attributes ?? {})["X-Shopify-Shop-Domain"] ?? "?");
  const body = JSON.stringify({
    message: { data: f.data, attributes: f.attributes ?? {}, messageId: f.messageId, publishTime: f.publishTime },
    subscription: lease.relay.subscription ?? lease.plan.subscription,
  });
  try {
    const res = await dev.fetch(`http://127.0.0.1:${port}/_kit/webhooks/pubsub`, {
      method: "POST",
      headers: { "content-type": "application/json", authorization: `Bearer ${secret}` },
      body,
      signal: AbortSignal.timeout(10_000),
    });
    await res.arrayBuffer().catch(() => {});
    if (res.status >= 500) {
      c.io.err(`glow dev: webhook ${topic} for ${shop}: your App answered ${res.status}; it will be sent again.`);
      return "nack";
    }
    c.io.err(`glow dev: webhook ${topic} for ${shop} -> ${res.status}`);
    return "ack";
  } catch (error) {
    c.io.err(`glow dev: webhook ${topic} for ${shop}: your App is not answering on port ${port} (${clean((error         ).message)}); it will be sent again.`);
    return "nack";
  }
}
export const SYNC_ALWAYS = Object.freeze(["node_modules", ".git", ".DS_Store"]);
export const SYNC_STATE_FILE = ".glow/env-sync.json";
const SYNC_TEMP = /\.glow-sync-\d+$/;
export function syncRule(line        )                  {
  let s = line.replace(/\r$/, "");
  if (!s || s.startsWith("#")) return null;
  s = s.replace(/(?<!\\)\s+$/, "");
  if (!s) return null;
  let negate = false;
  if (s.startsWith("!")) {
    negate = true;
    s = s.slice(1);
  } else if (s.startsWith("\\!") || s.startsWith("\\#")) s = s.slice(1);
  let dirOnly = false;
  if (s.endsWith("/")) {
    dirOnly = true;
    s = s.slice(0, -1);
  }
  if (!s) return null;
  const anchored = s.includes("/");
  if (s.startsWith("/")) s = s.slice(1);
  return { negate, dirOnly, re: new RegExp(`^${anchored ? "" : "(?:.*/)?"}${syncGlob(s)}$`) };
}
function syncGlob(glob        )         {
  const esc = (c        ) => c.replace(/[.*+?^${}()|[\]\\/]/g, "\\$&");
  let out = "";
  for (let i = 0; i < glob.length; i++) {
    const c = glob[i];
    if (c === "*" && glob[i + 1] === "*") {
      const before = i === 0 || glob[i - 1] === "/";
      const after = i + 2 === glob.length || glob[i + 2] === "/";
      if (before && after) {
        if (i + 2 === glob.length) out += ".*";
        else {
          out += "(?:.*/)?";
          i++;
        }
        i++;
        continue;
      }
      out += "[^/]*";
      i++;
    } else if (c === "*") out += "[^/]*";
    else if (c === "?") out += "[^/]";
    else if (c === "[") {
      const end = glob.indexOf("]", i + 2);
      if (end === -1) out += "\\[";
      else {
        let body = glob.slice(i + 1, end);
        if (body.startsWith("!")) body = "^" + body.slice(1);
        out += `[${body.replace(/\\/g, "\\\\")}]`;
        i = end;
      }
    } else if (c === "\\" && i + 1 < glob.length) out += esc(glob[++i]);
    else out += esc(c);
  }
  return out;
}
export function syncIgnorer(root        , read                           = (f) => readFileSync(f, "utf8")) {
  const cache = new Map                    ();
  const rulesIn = (dir        ) => {
    if (!cache.has(dir)) {
      let text = "";
      try {
        text = read(join(root, dir, ".gitignore"));
      } catch {}
      cache.set(dir, text.split("\n").map(syncRule).filter((r)                => r !== null));
    }
    return cache.get(dir) ;
  };
  const own = (rel        , isDir         ) => {
    const parts = rel.split("/");
    if (parts.some((p) => SYNC_ALWAYS.includes(p)) || rel === SYNC_STATE_FILE) return true;
    let verdict = false;
    for (let depth = 0; depth < parts.length; depth++) {
      const sub = parts.slice(depth).join("/");
      for (const r of rulesIn(parts.slice(0, depth).join("/"))) {
        if (r.dirOnly && !isDir) continue;
        if (r.re.test(sub)) verdict = !r.negate;
      }
    }
    return verdict;
  };
  return {
    ignored(rel        , isDir = false)          {
      const parts = rel.split("/");
      for (let i = 1; i < parts.length; i++) if (own(parts.slice(0, i).join("/"), true)) return true;
      return own(rel, isDir);
    },
  };
}
const syncSha = (b        ) => createHash("sha256").update(b).digest("hex");
export function syncScan(root        )                        {
  const ig = syncIgnorer(root);
  const out = new Map                  ();
  const walk = (rel        ) => {
    let names;
    try {
      names = readdirSync(join(root, rel), { withFileTypes: true });
    } catch {
      return;
    }
    for (const d of names) {
      const p = rel ? `${rel}/${d.name}` : d.name;
      if (SYNC_TEMP.test(d.name)) continue;
      if (d.isDirectory()) {
        if (!ig.ignored(p, true)) walk(p);
      } else if (d.isFile() && !ig.ignored(p, false)) {
        try {
          const full = join(root, p);
          out.set(p, { sha256: syncSha(readFileSync(full)), mode: lstatSync(full).mode & 0o111 ? 0o755 : 0o644 });
        } catch {}
      }
    }
  };
  walk("");
  return out;
}
const sameFile = (a           , b           ) => (!a && !b) || (!!a && !!b && a.sha256 === b.sha256 && a.mode === b.mode);
export function syncReconcile(base                       , local                       , remote                       ) {
  const push           = [], pull           = [], conflicts           = [];
  for (const p of new Set([...base.keys(), ...local.keys(), ...remote.keys()])) {
    const l = local.get(p), r = remote.get(p), b = base.get(p);
    if (sameFile(l, r)) continue;
    const mine = !sameFile(l, b), theirs = !sameFile(r, b);
    if (mine && !theirs) push.push(p);
    else if (theirs && !mine) pull.push(p);
    else conflicts.push(p);
  }
  return { push: push.sort(), pull: pull.sort(), conflicts: conflicts.sort() };
}
function syncRefusal(root        , p         )                {
  if (typeof p !== "string" || !p || p.length > 4096 || p.startsWith("/") || p.includes("\\") || p.includes("\0")) return "bad-path";
  if (p.split("/").some((s) => s === "" || s === "." || s === "..")) return "bad-path";
  if (syncIgnorer(root).ignored(p)) return "ignored-path";
  let dir = dirname(join(root, p));
  while (!existsSync(dir)) dir = dirname(dir);
  const real = realpathSync(dir), top = realpathSync(root);
  return real === top || real.startsWith(top + "/") ? null : "bad-path";
}
function syncHoldings(root        , rel        )           {
  const out           = [];
  for (const d of readdirSync(join(root, rel), { withFileTypes: true })) {
    const p = `${rel}/${d.name}`;
    if (d.isDirectory()) out.push(...syncHoldings(root, p));
    else out.push(p);
  }
  return out;
}
export function syncTypeClash(root        , p        , deleting              = new Set())                                      {
  const parts = p.split("/");
  for (let i = 1; i < parts.length; i++) {
    const up = parts.slice(0, i).join("/");
    let st;
    try {
      st = lstatSync(join(root, up));
    } catch {
      break;
    }
    if (st.isDirectory()) continue;
    if (!deleting.has(up)) return { path: p, in: up };
    break;
  }
  let st;
  try {
    st = lstatSync(join(root, p));
  } catch {
    return null;
  }
  if (!st.isDirectory()) return null;
  const kept = syncHoldings(root, p).filter((h) => !deleting.has(h));
  return kept.length ? { path: p, in: kept[0] } : null;
}
function syncEmptyFolders(dir        )           {
  const out           = [];
  for (const d of readdirSync(dir, { withFileTypes: true })) if (d.isDirectory()) out.push(...syncEmptyFolders(join(dir, d.name)));
  out.push(dir);
  return out;
}
function syncPut(root        , p        , content        , mode        ) {
  const full = join(root, p);
  const clash = syncTypeClash(root, p);
  if (clash) throw new CliError(`Not writing ${clean(p)}: ${clean(clash.in)} is in the way.`, 1);
  if (existsSync(full) && lstatSync(full).isDirectory()) for (const d of syncEmptyFolders(full)) rmdirSync(d);
  mkdirSync(dirname(full), { recursive: true });
  const tmp = `${full}.glow-sync-${process.pid}`;
  writeFileSync(tmp, content);
  chmodSync(tmp, mode === 0o755 ? 0o755 : 0o644);
  renameSync(tmp, full);
}
function syncRemove(root        , p        ) {
  const full = join(root, p);
  if (existsSync(full) && lstatSync(full).isDirectory()) return;
  rmSync(full, { force: true });
  for (let d = dirname(p); d && d !== "."; d = dirname(d)) {
    try {
      if (readdirSync(join(root, d)).length) break;
      rmdirSync(join(root, d));
    } catch {
      break;
    }
  }
}
function syncPushRefused(envId        , r                                                )           {
  if (r.error === "type-clash")
    return new CliError(`Sync stopped: ${clean(r.path)} is a file on your laptop, but in ${envId} ${clean(r.in)} is in the way. Nothing was removed or written there. Move it aside in the environment, then run glow env sync again.`, 1);
  return new CliError(`The sync agent refused ${clean(r.path ?? "the push")}: ${clean(r.error)}`, 1);
}
const SYNC_HOLD_WAIT = 330_000;
export function syncWatch(root        , onChange                              , onError                     = () => {}, platform         = process.platform) {
  if (platform !== "linux") {
    const w = watch(root, { recursive: true }, (_event, name) => onChange(name === null ? null : String(name)));
    w.on("error", onError);
    return { close: () => w.close(), folders: ()                  => null };
  }
  const watched = new Map                                  ();
  let closed = false;
  const drop = (rel        ) => {
    for (const [p, w] of watched) {
      if (p !== rel && !p.startsWith(`${rel}/`)) continue;
      watched.delete(p);
      w.close();
    }
  };
  const isFolder = (rel        ) => {
    try {
      return lstatSync(join(root, rel)).isDirectory();
    } catch {
      return false;
    }
  };
  const add = (rel        , ig                                , found         ) => {
    if (!watched.has(rel)) {
      try {
        const w = watch(join(root, rel), (event, name) => changed(rel, event, name === null ? null : String(name)));
        w.on("error", onError);
        watched.set(rel, w);
      } catch (error     ) {
        if (error?.code !== "ENOENT" && error?.code !== "ENOTDIR") onError(error);
        return;
      }
    }
    let names;
    try {
      names = readdirSync(join(root, rel), { withFileTypes: true });
    } catch {
      return;
    }
    for (const d of names) {
      const p = rel ? `${rel}/${d.name}` : d.name;
      if (d.isDirectory()) {
        if (!ig.ignored(p, true)) add(p, ig, found);
      } else if (found) onChange(p);
    }
  };
  const changed = (dir        , event        , name               ) => {
    if (closed) return;
    if (name === null) return onChange(null);
    const p = dir ? `${dir}/${name}` : name;
    if (event === "rename") {
      drop(p);
      if (isFolder(p)) {
        const ig = syncIgnorer(root);
        if (!ig.ignored(p, true)) add(p, ig, true);
      }
    }
    if (name === ".gitignore") {
      const ig = syncIgnorer(root);
      for (const rel of [...watched.keys()]) if (rel && ig.ignored(rel, true)) drop(rel);
      add("", ig, false);
    }
    onChange(p);
  };
  add("", syncIgnorer(root), false);
  return {
    close() {
      closed = true;
      for (const w of watched.values()) w.close();
      watched.clear();
    },
    folders: ()                  => [...watched.keys()].sort(),
  };
}
export class EnvSync {
  version = 0;
  files = new Map                  ();
  connects = 0;
  sent = 0;
  received = 0;
          ws                   = null;
          pending = new Map                          ();
          nextId = 1;
          chain                   = Promise.resolve();
          stopped = false;
          open = false;
          reconnecting = false;
          watcher                           = null;
          timer                                       = null;
          failure                              = null;
           done               ;
          finish                      ;
          o             ;
  constructor(o             ) {
    this.o = o;
    this.done = new Promise      ((resolve, reject) => (this.finish = (e) => (e ? reject(e) : resolve())));
    this.done.catch(() => {});
    const s = this.readState();
    if (s) {
      this.version = s.version;
      this.files = s.files;
    }
  }
          statePath() {
    return join(this.o.dir, SYNC_STATE_FILE);
  }
          readState()                                                           {
    try {
      const s = JSON.parse(readFileSync(this.statePath(), "utf8"));
      if (s.env !== this.o.envId) return null;
      return { version: s.version, files: new Map(Object.entries(s.files                                    ).map(([p, [sha256, mode]]) => [p, { sha256, mode }])) };
    } catch {
      return null;
    }
  }
          saveState() {
    mkdirSync(dirname(this.statePath()), { recursive: true });
    writeFileSync(this.statePath(), JSON.stringify({ env: this.o.envId, version: this.version, files: Object.fromEntries([...this.files].map(([p, f]) => [p, [f.sha256, f.mode]])) }) + "\n");
  }
          serial   (fn                  )             {
    const next = this.chain.then(fn);
    this.chain = next.catch((e) => this.fail(e));
    return next;
  }
          fail(e       ) {
    if (this.stopped) return;
    this.stop(e);
  }
  async start()                {
    mkdirSync(this.o.dir, { recursive: true });
    await this.connect();
    const saved = () => {
      if (this.timer) clearTimeout(this.timer);
      this.timer = setTimeout(() => void this.serial(() => this.localChanges()), this.o.settle ?? 100);
    };
    this.watcher = syncWatch(this.o.dir, saved, (e) => this.o.log(`sync: a folder could not be watched: ${clean(e.message)}`), this.o.platform);
  }
  stop(error        ) {
    if (this.stopped) return;
    this.stopped = true;
    if (this.timer) clearTimeout(this.timer);
    this.watcher?.close();
    this.ws?.close();
    this.finish(error);
  }
          async connect()                {
    const { url, token } = await this.o.link();
    const make = this.o.webSocket ?? ((u, init) => new (globalThis       ).WebSocket(u, init));
    const ws = make(url, { headers: { authorization: `Bearer ${token}` } });
    this.ws = ws;
    const hello = new Promise     ((resolve, reject) => {
      ws.addEventListener("error", () => reject(new CliError(`Cannot reach the Dev Environment's sync (${url}).`, 1)), { once: true });
      ws.addEventListener("message", (e              ) => {
        const m = JSON.parse(String(e.data));
        if (m.event === "hello") resolve(m);
        else if (m.id && this.pending.has(m.id)) {
          this.pending.get(m.id) (m);
          this.pending.delete(m.id);
        } else if (m.event === "changes") void this.serial(() => this.remoteChanges(m));
      });
    });
    ws.addEventListener("close", () => {
      if (this.ws !== ws) return;
      this.open = false;
      for (const answer of this.pending.values()) answer({ ok: false, error: "closed" });
      this.pending.clear();
      if (!this.stopped && !this.reconnecting) void this.reconnect();
    });
    const h = await hello;
    this.open = true;
    if (h.protocol !== 1) throw new CliError(`The Dev Environment's sync speaks protocol ${clean(h.protocol)}; this glow speaks 1. Update glow.`, 1);
    this.connects++;
    await this.serial(() => this.reconcile());
  }
          async reconnect() {
    this.reconnecting = true;
    try {
      await this.reconnectLoop();
    } finally {
      this.reconnecting = false;
    }
  }
          async reconnectLoop() {
    let wait = this.o.backoff?.min ?? 1000;
    const max = this.o.backoff?.max ?? 30_000;
    while (!this.stopped) {
      this.o.log(`sync: connection lost; trying again in ${Math.round(wait / 1000) || "<1"}s`);
      await new Promise((r) => setTimeout(r, wait));
      if (this.stopped) return;
      try {
        await this.connect();
        return;
      } catch (e) {
        if (e instanceof CliError && /protocol|conflict|cancelled/.test(e.message)) return this.fail(e);
        wait = Math.min(wait * 2, max);
      }
    }
  }
          async askSettled(op        , body                          = {})               {
    const giveUp = Date.now() + SYNC_HOLD_WAIT;
    let said = false;
    for (let i = 0; ; i++) {
      const r = await this.ask(op, body);
      if (r.ok || this.stopped) return r;
      if (r.error === "held" && Date.now() < giveUp) {
        if (!said) this.o.log(`Waiting: ${this.o.envId} is being changed by a pull (until ${String(r.until ?? "it ends")}).`);
        said = true;
        const left = Date.parse(String(r.until)) - Date.now();
        await new Promise((res) => setTimeout(res, Math.min(Math.max(Number.isFinite(left) ? left : 1000, 100), 1000)));
        continue;
      }
      if (r.error !== "busy" || i >= 20) return r;
      await new Promise((res) => setTimeout(res, 100));
    }
  }
          ask(op        , body                          = {})               {
    const ws = this.ws;
    if (!ws || !this.open || ws.readyState !== 1) return Promise.resolve({ ok: false, error: "closed" });
    return new Promise((resolve) => {
      const id = this.nextId++;
      this.pending.set(id, resolve);
      ws.send(JSON.stringify({ id, op, ...body }));
    });
  }
          async settle(path        )                    {
    if (this.o.prefer) return this.o.prefer;
    const side = this.o.ask ? await this.o.ask(path) : null;
    if (!side) throw new CliError(this.o.ask ? "Sync cancelled: a conflict was left unsettled." : `Sync conflict on ${path}: it changed on your laptop and in the environment. Run again with --prefer laptop or --prefer env, or in a terminal to choose.`, 1);
    return side;
  }
          async reconcile(attempt = 1)                {
    const h = await this.askSettled("hashes");
    if (!h.ok && h.error === "closed") return;
    if (!h.ok) throw new CliError(`The sync agent refused: ${clean(h.error)}`, 1);
    const remote = new Map                  (Object.entries(h.files                                    ).map(([p, [sha256, mode]]) => [p, { sha256, mode }]));
    const local = syncScan(this.o.dir);
    const { push, pull, conflicts } = syncReconcile(this.files, local, remote);
    for (const p of conflicts) {
      const side = await this.settle(p);
      this.o.log(`sync: conflict on ${p}: keeping the ${side === "laptop" ? "laptop's" : "environment's"}`);
      (side === "laptop" ? push : pull).push(p);
    }
    if (!(await this.pullPaths(pull, remote))) return;
    this.version = h.version;
    if (push.length) {
      const r = await this.pushPaths(push, local);
      if (!r.ok && r.error === "version-mismatch") {
        if (attempt >= 5) throw new CliError("The environment kept changing while sync reconciled; try again.", 1);
        return this.reconcile(attempt + 1);
      }
      if (!r.ok && r.error === "closed") return;
      if (!r.ok) throw syncPushRefused(this.o.envId, r);
    }
    this.files = syncScan(this.o.dir);
    this.saveState();
    this.o.log(`sync: in sync at version ${this.version} (${push.length} up, ${pull.length} down)`);
  }
          async pullPaths(paths          , remote                       ) {
    if (!paths.length) return true;
    const r = await this.askSettled("read", { paths });
    if (!r.ok && r.error === "closed") return false;
    if (!r.ok) throw new CliError(`The sync agent refused a read: ${clean(r.error)}`, 1);
    this.writeBatch(r.files);
    for (const p of paths) {
      const rf = remote.get(p);
      if (rf) this.files.set(p, rf);
      else this.files.delete(p);
    }
    return true;
  }
          writeBatch(files                                                                        ) {
    const deleting = new Set(files.filter((f) => f.deleted).map((f) => f.path));
    for (const f of files) {
      if (f.deleted || syncRefusal(this.o.dir, f.path)) continue;
      const clash = syncTypeClash(this.o.dir, f.path, deleting);
      if (clash)
        throw new CliError(
          `Sync stopped: ${this.o.envId} has a file at ${clean(f.path)}, but on your laptop ${clean(clash.in)} is in the way` +
            (clash.in === f.path ? "." : ` (${clash.in.startsWith(f.path + "/") ? `in a folder named ${clean(f.path)}` : "a file where a folder must be"}).`) +
            ` Nothing was removed or written. Move it aside, then run glow env sync again.`,
          1,
        );
    }
    for (const f of files) if (f.deleted) this.writeLocal(f);
    for (const f of files) if (!f.deleted) this.writeLocal(f);
  }
          writeLocal(f                                                                      ) {
    const why = syncRefusal(this.o.dir, f.path);
    if (why) {
      this.o.log(`sync: not writing ${clean(f.path)} from the environment (${why})`);
      return;
    }
    if (f.deleted) {
      syncRemove(this.o.dir, f.path);
      this.o.log(`sync: ↓ deleted ${f.path}`);
    } else {
      const content = Buffer.from(f.content ?? "", "base64");
      this.received += content.length;
      syncPut(this.o.dir, f.path, content, f.mode ?? 0o644);
      this.o.log(`sync: ↓ ${f.path}`);
    }
  }
          async pushPaths(paths          , local                       ) {
    const changed = [], deleted = [];
    for (const p of paths) {
      const f = local.get(p);
      if (!f) deleted.push(p);
      else {
        const content = readFileSync(join(this.o.dir, p));
        this.sent += content.length;
        changed.push({ path: p, mode: f.mode, content: content.toString("base64") });
      }
    }
    const r = await this.askSettled("push", { expectedVersion: this.version, changed, deleted });
    if (r.ok) {
      this.version = r.version;
      for (const p of paths) {
        const f = local.get(p);
        if (f) this.files.set(p, f);
        else this.files.delete(p);
      }
      this.saveState();
      for (const p of changed) this.o.log(`sync: ↑ ${p.path}`);
      for (const p of deleted) this.o.log(`sync: ↑ deleted ${p}`);
    }
    return r;
  }
          async localChanges() {
    if (this.stopped || !this.open) return;
    const local = syncScan(this.o.dir);
    const moved = [...new Set([...local.keys(), ...this.files.keys()])].filter((p) => !sameFile(local.get(p), this.files.get(p)));
    if (!moved.length) return;
    const r = await this.pushPaths(moved.sort(), local);
    if (!r.ok && r.error === "version-mismatch") return this.reconcile();
    if (!r.ok && r.error !== "closed") throw syncPushRefused(this.o.envId, r);
  }
          async remoteChanges(ev                                                                                                    ) {
    if (ev.version <= this.version) return;
    if (ev.version !== this.version + 1) return this.reconcile();
    const local = syncScan(this.o.dir);
    const keepMine           = [];
    const take                  = [];
    const incoming = [...ev.changed.map((c) => ({ ...c, deleted: false })), ...ev.deleted.map((p) => ({ path: p, deleted: true })       )];
    for (const f of incoming) {
      const theirs                       = f.deleted ? undefined : { sha256: syncSha(Buffer.from(f.content ?? "", "base64")), mode: f.mode === 0o755 ? 0o755 : 0o644 };
      const mine = local.get(f.path), base = this.files.get(f.path);
      if (!sameFile(mine, base) && !sameFile(mine, theirs)) {
        const side = await this.settle(f.path);
        this.o.log(`sync: conflict on ${f.path}: keeping the ${side === "laptop" ? "laptop's" : "environment's"}`);
        if (side === "laptop") {
          keepMine.push(f.path);
          if (theirs) this.files.set(f.path, theirs);
          else this.files.delete(f.path);
          continue;
        }
      }
      take.push(f);
    }
    this.writeBatch(take);
    for (const f of take) {
      if (f.deleted) this.files.delete(f.path);
      else this.files.set(f.path, { sha256: syncSha(Buffer.from(f.content ?? "", "base64")), mode: f.mode === 0o755 ? 0o755 : 0o644 });
    }
    this.version = ev.version;
    this.saveState();
    if (keepMine.length) await this.localChanges();
  }
}
export const COMMANDS            = [
  {
    path: ["login"],
    usage: "glow login [--label <text>]",
    summary: "Sign in with GitHub (device flow); a session for this machine, kept 30 days past each use (90 at most)",
    group: "Session",
    audience: "developer",
    flags: ["label"],
    async run(c) {
      if (c.args.positionals.length) throw usage("glow login takes no arguments.");
      if (c.env.GLOW_TOKEN) c.io.err("glow: GLOW_TOKEN is set, and wins over the session this login stores.");
      const api = c.anon();
      const d = await api.ok("POST", "/login/device");
      c.io.err(`First copy your one-time code: ${clean(d.userCode)}`);
      c.io.err(`Then open ${clean(d.verificationUri)} and enter it. Waiting for GitHub...`);
      const until = c.now() + Number(d.expiresIn || 900) * 1000;
      let interval = Number(d.interval) || 5;
      const label = flag(c.args, "label") ?? `${hostname()} (glow ${VERSION})`;
      for (;;) {
        if (c.now() >= until) throw new CliError("The code expired before GitHub approved it; run glow login again.");
        const started = c.now();
        const r = await api.call("POST", "/login/token", { deviceCode: d.deviceCode, label, interval });
        if (r.status === 202 || ((r.status === 429 || r.status === 503) && r.retryAfterMs !== undefined)) {
          interval = Number(r.body?.interval) || interval;
          if (c.now() > until) throw new CliError("The code expired before GitHub approved it; run glow login again.");
          const left = interval * 1000 - (c.now() - started);
          const wait = Math.max(left, r.retryAfterMs ?? 0);
          if (wait > 0) await sleepFor(c.sleep, Math.min(wait, Math.max(0, until - c.now())));
          continue;
        }
        if (r.status !== 200) throw refusal(r);
        const b = r.body;
        const creds = readCredentials(c.dir, c.io.err);
        const prev = creds[c.base];
        creds[c.base] = { token: b.token, session: b.session, login: b.login, expiresAt: b.expiresAt, ...(b.endsBy ? { endsBy: b.endsBy } : {}), savedAt: new Date(c.now()).toISOString() };
        writeCredentials(c.dir, creds);
        let replaced                = null;
        if (prev?.token && prev.session !== b.session) {
          const old = c.anon();
          old.bearer = prev.token;
          const x = await old.call("POST", "/logout").catch(() => null);
          replaced =
            x?.status === 200 || x?.status === 401
              ? `It replaces session ${clean(prev.session)}, now ended.`
              : `It replaces session ${clean(prev.session)}, which could not be ended from here: glow sessions revoke ${clean(prev.session)}.`;
        }
        print(c, { ...b, token: undefined, stored: join(c.dir, "credentials.json"), replaced }, () => [
          `Signed in to ${c.base} as ${clean(b.login)} until ${when(b.expiresAt)} (session ${clean(b.session)}).`,
          ...(replaced ? [replaced] : []),
          `Stored in ${join(c.dir, "credentials.json")} (mode 0600).`,
          ...((b.apps ?? []).length ? table([["APP", "ROLE"], ...(b.apps ?? []).map((a     ) => [clean(a.app), clean(a.role)])]) : ["No App role yet."]),
          ...(b.invitationPending ? ["You hold an invitation to the developer preview: accept it with glow invite accept <code>."] : []),
          ...(Array.isArray(b.creatorOf) && b.creatorOf.length ? [`You may create Apps for ${b.creatorOf.map(clean).join(", ")}: glow app create "<Name>".`] : []),
          ...(b.packages?.granted === false ? [`Note: ${clean(b.packages.message)}`] : []),
        ]);
        if (!c.json) {
          const due           = await c
            .api()
            .ok("GET", "/whoami")
            .then((w     ) => (Array.isArray(w.billingSetupDue) ? w.billingSetupDue.filter((x         ) => typeof x === "string" && /^[a-z][a-z0-9]{2,39}$/.test(x)) : []))
            .catch(() => []);
          for (const client of due) {
            c.io.out("");
            c.io.out(`${clean(client)} has moved to card billing, and its billing is not set up yet.`);
            c.io.out(`Set it up in your browser: ${c.base}/billing/${clean(client)}`);
            if (c.io.stdinIsTty) {
              const ask = async (q        ) => (c.io.ask ? c.io.ask(q) : c.io.prompt(q));
              if (/^(y|yes)$/i.test((await ask("Or set it up here in the terminal? [y/N] ")).trim())) await billingSetup(c, client);
              else c.io.out(`Or later in a terminal: glow billing setup --client ${clean(client)}`);
            } else c.io.out(`Or in a terminal: glow billing setup --client ${clean(client)}`);
          }
        }
        return;
      }
    },
  },
  {
    path: ["logout"],
    usage: "glow logout",
    summary: "Revoke this machine's session and forget it",
    group: "Session",
    audience: "developer",
    flags: [],
    async run(c) {
      const creds = readCredentials(c.dir, c.io.err);
      const s = creds[c.base];
      if (!s) {
        c.io.err(`Not signed in to ${c.base} on this machine.`);
        return;
      }
      const api = c.anon();
      api.bearer = s.token;
      const r = await api.call("POST", "/logout");
      delete creds[c.base];
      writeCredentials(c.dir, creds);
      if (r.status === 200) c.io.out(`Session ${clean(s.session)} revoked and forgotten.`);
      else if (r.status === 401) c.io.out(`Session ${clean(s.session)} had already ended; forgotten here.`);
      else throw new CliError(`Forgotten here, but the revoke failed: ${refusal(r).message} Revoke it from another session with glow sessions revoke ${clean(s.session)}.`);
    },
  },
  {
    path: ["whoami"],
    usage: "glow whoami",
    summary: "Who this session or GLOW_TOKEN is, and your role on each App",
    group: "Session",
    audience: "developer",
    flags: [],
    async run(c) {
      const b = await c.api().ok("GET", "/whoami");
      print(c, b, () => [
        b.kind === "token"
          ? `GLOW_TOKEN ${clean(b.token?.name)} (${clean(b.id)}), created by ${clean(b.login)}: ${clean(b.token?.role)} on ${clean(b.token?.app)} at most, until ${when(b.expiresAt)}.`
          : `${clean(b.login)} (GitHub user ${clean(b.githubUserId)}), session ${clean(b.id)} until ${when(b.expiresAt)}${b.endsBy ? `, kept 30 days past each use, but never past ${when(b.endsBy)} (then glow login)` : ""}.`,
        ...table([["APP", "ROLE", ""], ...(b.apps ?? []).map((a     ) => [clean(a.id), clean(a.role), clean(a.note ?? "")])]),
        `Roles are read from GitHub at most every ${every(Number(b.permissionTtlSeconds))} (write: developer; maintain or admin: maintainer).`,
        ...(b.packages?.granted === false ? [`Note: ${clean(b.packages.message)}`] : []),
      ]);
    },
  },
  {
    path: ["apps"],
    usage: "glow apps",
    summary: "The Apps you can act on",
    group: "Session",
    audience: "developer",
    flags: [],
    async run(c) {
      const b = await c.api().ok("GET", "/apps");
      print(c, b, () => table([["APP", "ROLE", "REPOSITORY", "PLAN", "NAME"], ...(b.apps ?? []).map((a     ) => [clean(a.id), clean(a.role), `${clean(a.repo)}@${clean(a.branch)}`, clean(a.plan), clean(a.name)])]));
    },
  },
  {
    path: ["sessions"],
    usage: "glow sessions",
    summary: "Your sessions on every machine",
    group: "Session",
    audience: "developer",
    flags: [],
    async run(c) {
      const b = await c.api().ok("GET", "/sessions");
      print(c, b, () =>
        table([
          ["SESSION", "LABEL", "CREATED", "LAST USED", "EXPIRES", "ENDS BY", "STATE"],
          ...(b.sessions ?? []).map((s     ) => [clean(s.id), clean(s.label), when(s.createdAt), when(s.lastUsedAt), when(s.expiresAt), when(s.endsBy), s.revokedAt ? "revoked" : s.current ? "this one" : "live"]),
        ]),
      );
    },
  },
  {
    path: ["link", "shopify"],
    usage: "glow link shopify --client <client> [--print] [--invite [--new-client]]",
    summary: "Link the Client's Shopify Partner organization: confirm a code in the browser and choose the organization there",
    group: "Session",
    audience: "developer",
    flags: ["client", "print", "invite", "new-client"],
    async run(c) {
      if (c.args.positionals.length) throw usage("glow link shopify --client <client> [--invite]");
      const client = clientFlag(c);
      if (has(c.args, "invite")) {
        const b = await c.api().ok("POST", `/clients/${client}/links/invitations`, has(c.args, "new-client") ? { newClient: true } : {});
        const page = String(b.page ?? "");
        if (!/^\/link\/[0-9a-f-]{36}#[A-Za-z0-9_-]{43}$/.test(page)) throw new CliError("The Platform answered without an invitation page.");
        print(c, { ...b, url: `${c.base}${page}` }, () => [
          `${c.base}${page}`,
          ...(b.newClient ? [`New Client id: ${clean(String(b.client ?? client))}. No App has it yet; the page shows it to whoever opens it. If it is misspelled, revoke this invitation now.`] : []),
          `A Link Invitation for ${client}: it works once, until ${when(b.expiresAt)}. Send it from your own mail to the person who manages the Shopify Partner organization; anyone holding it can link an organization they manage, so send it to them alone.`,
          `See it with glow link invitations --client ${client}; revoke it with glow link invitations revoke --client ${client} ${clean(b.invitation)}.`,
        ]);
        return;
      }
      const b = await c.api().ok("POST", `/clients/${client}/links/shopify`);
      const page = String(b.page ?? "");
      if (!/^\/link\/[0-9a-f-]{36}#[A-Za-z0-9_-]{43}$/.test(page)) throw new CliError("The Platform answered without a link page.");
      const url = `${c.base}${page}`;
      c.io.err(`Open this page to confirm at Shopify and choose the organization (it works once, until ${when(b.expiresAt)}):`);
      c.io.err(`  ${url}`);
      if (!c.json && !has(c.args, "print") && c.io.stdoutIsTty && /^https:\/\/[A-Za-z0-9.-]+(\/|$)/.test(url)) c.io.openUrl(url);
      c.io.err("Waiting for the page...");
      const until = Date.parse(String(b.expiresAt)) || c.now() + 600_000;
      for (;;) {
        if (c.now() >= until) throw new CliError("The link page expired before an organization was chosen; run glow link shopify again.");
        const started = c.now();
        const r = await c.api().call("POST", `/clients/${client}/links/shopify/wait`, { grant: b.grant });
        if (r.status === 202 || ((r.status === 429 || r.status === 503) && r.retryAfterMs !== undefined)) {
          const wait = Math.max(3000 - (c.now() - started), r.retryAfterMs ?? 0);
          if (wait > 0) await sleepFor(c.sleep, Math.min(wait, Math.max(0, until - c.now())));
          continue;
        }
        if (r.status !== 200) throw refusal(r);
        const l = r.body.link;
        print(c, r.body, () => [`Linked ${clean(l.organization.name)} (${clean(l.organization.id)}) to ${client}, confirmed by ${clean(l.confirmedBy)}.`, "It works through that person's Shopify access; if it lapses, run glow link shopify again."]);
        return;
      }
    },
  },
  {
    path: ["link", "intel"],
    usage: "glow link intel --client <client> --partner-id <number> --partner-app <number> <organization id>",
    summary: "Test and store the Client's Glow Intel credential (a Partner API client token) under its Partner Link, at a hidden prompt (maintainer)",
    group: "Session",
    audience: "developer",
    flags: ["client", "partner-id", "partner-app"],
    async run(c) {
      const u = "glow link intel --client <client> --partner-id <number> --partner-app <number> <organization id>; the token is accepted only at the hidden prompt.";
      const [org, ...extra] = c.args.positionals;
      if (!org || extra.length || c.args.rest !== null) throw usage(u);
      const partnerId = flag(c.args, "partner-id") ?? "";
      const appId = flag(c.args, "partner-app") ?? "";
      if (!/^[0-9]{1,20}$/.test(partnerId)) throw usage("--partner-id is the number in your Partner Dashboard's address: https://partners.shopify.com/<number>/...");
      if (!/^[0-9]{1,20}$/.test(appId)) throw usage("--partner-app is the number in one of the Client's Apps' Partner Dashboard address: .../apps/<number>");
      const client = clientFlag(c);
      if (!c.io.stdinIsTty) throw usage("Use an interactive terminal: this command reads the token at a hidden prompt.");
      c.io.err("Glow Intel reads this organization's App events through a Partner API client token. To make one:");
      c.io.err("  1. In the Dev Dashboard, open Organization settings > Users > Security > Partner API clients, and create a client.");
      c.io.err("  2. Give it the Manage apps and View financials permissions, and nothing else.");
      c.io.err("  3. Copy its token (Shopify shows it once) and paste it below. It is tested with one query, then stored; it is never shown.");
      const token = await c.io.prompt("Partner API client token (hidden): ");
      const b = await c.api().ok("POST", `/clients/${client}/links/intel`, { organization: org, partnerId, appId, token });
      print(c, b, () => [
        `Stored the Glow Intel credential for ${clean(b.organization.name)} under ${client}'s Partner Link, tested against ${clean(b.app)} (${clean(b.appName)}).`,
        b.hasEvents ? "The Partner API answered with that App's events." : "The Partner API answered, but that App has no events yet.",
        "It does not depend on the link's sign-in: a lapsed link leaves it working. Run this again to replace it.",
        ...(b.intelHandover === "handed" ? ["Glow Intel has the new token for the Client's workspace."]
          : b.intelHandover === "due" ? ["Glow Intel could not be given the new token now: run glow intel on for one of the Client's Apps to hand it over."]
          : b.intelHandover === "other_org" ? ["The Client's Glow Intel workspace reads another Partner organization, so this token was not handed to it (a Client with Apps in two Partner organizations is not supported yet)."]
          : []),
      ]);
    },
  },
  {
    path: ["migrate", "key", "set"],
    usage: "glow migrate key set <app> --gadget-app <slug> [--env production]",
    summary: "Test and store a migrating App's Gadget API key at a hidden prompt, for the record export (the App's owner)",
    group: "Session",
    audience: "developer",
    flags: ["app", "gadget-app", "env"],
    async run(c) {
      const u = "glow migrate key set <app> --gadget-app <slug> [--env production]; the key is accepted only at the hidden prompt.";
      if (c.args.positionals.length > 1 || c.args.positionals.some((p) => !APP_ARG.test(p)) || c.args.rest !== null) throw usage(u);
      const gadgetApp = flag(c.args, "gadget-app") ?? "";
      const env = flag(c.args, "env") ?? "production";
      notAKey(gadgetApp, "a Gadget App's slug");
      notAKey(env, "a Gadget environment's slug");
      for (const p of c.args.positionals) notAKey(p, "an App id");
      if (!/^[a-z][a-z0-9-]{1,40}$/.test(gadgetApp)) throw usage("--gadget-app is the Gadget App's slug, as in <slug>.gadget.app.");
      if (!/^[a-z][a-z0-9-]{0,40}$/.test(env)) throw usage("--env is the Gadget environment's slug: production (the default), or a named one.");
      if (!c.io.stdinIsTty) throw usage("Use an interactive terminal: this command reads the key at a hidden prompt.");
      const { app } = await appOf(c, 0);
      const info = await c.api().ok("GET", `/apps/${app}/migrate/key`, undefined, { gadgetApp, env });
      if (info.stored) c.io.err(`A key is already stored for ${clean(info.env)}: version ${clean(info.stored.version)}, ${clean(info.stored.access)}, by ${clean(info.stored.setBy)} ${when(info.stored.setAt)}. A new one replaces it.`);
      c.io.err(`The export reads ${app}'s records from Gadget (${clean(info.gadgetApp)}, ${clean(info.env)}) with an API key. To make one:`);
      for (const [i, step] of (Array.isArray(info.steps) ? info.steps : []).entries()) c.io.err(`  ${i + 1}. ${clean(step)}`);
      const key = await c.io.prompt("Gadget API key (hidden): ");
      const b = await c.api().ok("POST", `/apps/${app}/migrate/key`, { gadgetApp: info.gadgetApp, env: info.env, key });
      print(c, b, () => [`Stored ${clean(b.gadgetApp)}'s ${clean(b.env)} key as version ${clean(b.version)} of ${clean(b.secret)}.`, `Access: ${clean(b.access)}.`]);
      if (b.warning && !c.json) c.io.err(clean(b.warning));
    },
  },
  {
    path: ["migrate", "key", "show"],
    usage: "glow migrate key show <app>",
    summary: "Show a migrating App's stored Gadget keys: which environment, what each can do, who stored it and when (the App's owner)",
    group: "Session",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      if (c.args.rest !== null) throw usage("glow migrate key show <app>");
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/migrate/keys`);
      const keys        = Array.isArray(b.keys) ? b.keys : [];
      print(c, b, () =>
        keys.length
          ? [
              ...keys.map((k) =>
                `${clean(k.env)}: ${clean(k.gadgetApp)}, ${clean(k.access)}, ${k.version === null ? "no version recorded (store it again)" : `version ${clean(k.version)}`}, stored by ${clean(k.setBy)} ${when(k.setAt)}`),
              ...(b.reminder ? [clean(b.reminder)] : []),
            ]
          : [`No Gadget key is stored for ${app}. Store one with: glow migrate key set ${app} --gadget-app <slug>`],
      );
    },
  },
  {
    path: ["migrate", "key", "invite"],
    usage: "glow migrate key invite <app> --gadget-app <slug> [--env production]",
    summary: "Issue a page that takes a migrating App's Gadget API key from whoever holds the Gadget App (operator)",
    group: "Session",
    audience: "operator",
    flags: ["app", "gadget-app", "env"],
    async run(c) {
      const u = "glow migrate key invite <app> --gadget-app <slug> [--env production]";
      if (c.args.positionals.length > 1 || c.args.rest !== null) throw usage(u);
      const gadgetApp = flag(c.args, "gadget-app") ?? "";
      const env = flag(c.args, "env") ?? "production";
      notAKey(gadgetApp, "a Gadget App's slug");
      notAKey(env, "a Gadget environment's slug");
      if (!/^[a-z][a-z0-9-]{1,40}$/.test(gadgetApp)) throw usage("--gadget-app is the Gadget App's slug, as in <slug>.gadget.app.");
      if (!/^[a-z][a-z0-9-]{0,40}$/.test(env)) throw usage("--env is the Gadget environment's slug: production (the default), or a named one.");
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("POST", `/apps/${app}/migrate/key/invitations`, { gadgetApp, env });
      const page = String(b.page ?? "");
      if (!/^\/migrate-key\/[0-9a-f-]{36}#[A-Za-z0-9_-]{43}$/.test(page)) throw new CliError("The Platform answered without an invitation page.");
      print(c, { ...b, url: `${c.base}${page}` }, () => [
        `${c.base}${page}`,
        `A Gadget key Invitation for ${app} (${clean(b.gadgetApp)}, ${clean(b.env)}): it stores one key, until ${when(b.expiresAt)}. Send it from your own mail to whoever can make API keys in that Gadget App, and to them alone: anyone holding it can store a key for ${app}.`,
        `See it with glow migrate key invitations ${app}; revoke it with glow migrate key invitations revoke ${app} ${clean(b.invitation)}.`,
      ]);
    },
  },
  {
    path: ["migrate", "key", "invitations"],
    usage: "glow migrate key invitations <app>",
    summary: "A migrating App's Gadget key Invitations: open, used, revoked or expired (operator)",
    group: "Session",
    audience: "operator",
    flags: ["app"],
    async run(c) {
      if (c.args.positionals.length > 1 || c.args.rest !== null) throw usage("glow migrate key invitations <app>");
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/migrate/key/invitations`);
      const list = Array.isArray(b.invitations) ? b.invitations : [];
      print(c, b, () =>
        list.length
          ? table([["INVITATION", "GADGET", "ISSUED BY", "EXPIRES", "TRIES", "STATE"], ...list.map((i     ) => [clean(i.id), `${clean(i.gadgetApp)} ${clean(i.env)}`, clean(i.issuedBy), when(i.expiresAt), clean(String(i.attempts)), clean(i.state)])])
          : [`${app} has no Gadget key Invitation. Issue one with glow migrate key invite ${app} --gadget-app <slug>.`],
      );
    },
  },
  {
    path: ["migrate", "key", "invitations", "revoke"],
    usage: "glow migrate key invitations revoke <app> <invitation id>",
    summary: "Revoke a Gadget key Invitation that has stored no key: its page stops working (operator)",
    group: "Session",
    audience: "operator",
    flags: ["app"],
    async run(c) {
      const u = "glow migrate key invitations revoke <app> <invitation id>";
      if (c.args.rest !== null || c.args.positionals.length !== (flag(c.args, "app") ? 1 : 2)) throw usage(u);
      const { app, rest } = await appOf(c, 1);
      const [id, ...extra] = rest;
      if (!id || extra.length) throw usage(u);
      const b = await c.api().ok("POST", `/apps/${app}/migrate/key/invitations/revoke`, { invitation: id });
      print(c, b, () => [`Revoked Gadget key Invitation ${clean(b.invitation)} of ${app}: its page no longer works.`]);
    },
  },
  {
    path: ["migrate", "key", "delete"],
    usage: "glow migrate key delete <app> [--env production]",
    summary: "Delete the Platform's stored copy of a migrating App's Gadget API key, at cutover (the App's owner)",
    group: "Session",
    audience: "developer",
    flags: ["app", "env"],
    async run(c) {
      const u = "glow migrate key delete <app> [--env production]";
      if (c.args.positionals.length > 1 || c.args.positionals.some((p) => !APP_ARG.test(p)) || c.args.rest !== null) throw usage(u);
      const env = flag(c.args, "env") ?? "production";
      notAKey(env, "a Gadget environment's slug");
      for (const p of c.args.positionals) notAKey(p, "an App id");
      if (!/^[a-z][a-z0-9-]{0,40}$/.test(env)) throw usage("--env is the Gadget environment's slug: production (the default), or a named one.");
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("POST", `/apps/${app}/migrate/key/delete`, { env });
      print(c, b, () => [b.deleted ? `Deleted ${app}'s stored Gadget key for ${clean(b.env)} (${clean(b.secret)}).` : `No Gadget key was stored for ${app}'s ${clean(b.env)}: nothing to delete.`]);
      if (b.reminder && !c.json) c.io.err(clean(b.reminder));
    },
  },
  {
    path: ["migrate", "survey"],
    usage: "glow migrate survey --client <client> <organization id> [--app <client id>... (--clients-own | --agency)]",
    summary: "List a linked Partner organization's apps, or save a dated snapshot of the chosen ones for the migration quote (operator)",
    group: "Session",
    audience: "operator",
    flags: ["client", "app", "clients-own", "agency"],
    async run(c) {
      const u = "glow migrate survey --client <client> <organization id> [--app <client id>... (--clients-own | --agency)]";
      const [org, ...extra] = c.args.positionals;
      if (!org || extra.length || c.args.rest !== null) throw usage(u);
      const client = clientFlag(c);
      const apps = c.args.flags.get("app") ?? [];
      if (!apps.length) {
        if (has(c.args, "clients-own") || has(c.args, "agency")) throw usage("--clients-own and --agency go with --app: name the apps to survey.");
        const b = await c.api().ok("POST", `/clients/${client}/migrate/survey/apps`, { organization: org });
        const list = Array.isArray(b.apps) ? b.apps : [];
        print(c, b, () => [
          `${clean(b.organization.name)} (${clean(b.organization.id)}), through ${client}'s Partner Link:`,
          ...(list.length ? table([["APP", "CLIENT ID"], ...list.map((a     ) => [clean(a.title), clean(a.key)])]) : ["App Management lists no app for this organization."]),
          ...(b.hasMore ? ["Shopify has more than these 50; the survey can only see the ones listed."] : []),
          list.length
            ? `Survey the in-scope ones: glow migrate survey --client ${client} ${clean(b.organization.id)} --app <client id>... --clients-own (or --agency if the organization is not ${client}'s own).`
            : "",
        ].filter(Boolean));
        return;
      }
      if (has(c.args, "clients-own") === has(c.args, "agency")) throw usage("Say whose organization this is: --clients-own if it is the Client's own, --agency if it is another's (an agency's).");
      const b = await c.api().ok("POST", `/clients/${client}/migrate/survey`, { organization: org, apps, organizationIsClients: has(c.args, "clients-own"), reads: SURVEY_ANSWER });
      if (b.answer !== SURVEY_ANSWER)
        throw new CliError(`The Platform answered the survey in a shape this glow CLI does not read (${clean(String(b.answer ?? "none"))}, this CLI reads ${SURVEY_ANSWER}); its snapshots are stored. Upgrade glow to one that reads survey answer ${clean(String(b.answer ?? SURVEY_ANSWER))}, then run the survey again.`, 1);
      const snaps = Array.isArray(b.snapshots) ? b.snapshots : [];
      const skipped = Array.isArray(b.skipped) ? b.skipped : [];
      print(c, b, () => [
        `Survey of ${clean(b.organization.name)} (${clean(b.organization.id)}) for ${client}, ${snaps.length} app${snaps.length === 1 ? "" : "s"}:`,
        ...(b.organizationIsClients ? [] : [`Flag: this organization is not ${client}'s own (--agency). A transfer needs its owner's part.`]),
        ...snaps.flatMap((r     ) => {
          const s = r.snapshot ?? {};
          const access = Array.isArray(s.accessScopes) ? s.accessScopes.map(clean).join(", ") || "none" : "not read from the active release";
          return [
            `${clean(r.appTitle)} (${clean(r.appId)}), client_id ${s.shopifyClientId ? clean(s.shopifyClientId) : "not recorded"}, taken ${when(r.takenAt)}:`,
            `  access scopes: ${access}`,
            `  approval scopes: ${(s.approvalScopes ?? s.scopes ?? []).map(clean).join(", ") || "none"}`,
            `  webhooks: ${(s.webhooks ?? []).length} subscription${(s.webhooks ?? []).length === 1 ? "" : "s"}${(s.webhooks ?? []).length ? ` (${[...new Set((s.webhooks ?? []).map((w     ) => clean(w.topic)))].join(", ")})` : ""}`,
            `  app proxy: ${s.appProxy ? `${clean(s.appProxy.prefix)}/${clean(s.appProxy.subpath)} -> ${clean(s.appProxy.url)}` : "none"}`,
            `  extensions: ${s.extensions?.count ?? 0}${s.extensions?.types?.length ? ` (${s.extensions.types.map(clean).join(", ")})` : ""}`,
            `  embedded: ${s.embedded === null || s.embedded === undefined ? "unknown" : s.embedded ? "yes" : "no"}; installs: ${s.installCount ?? "unknown"}`,
          ];
        }),
        ...skipped.map((k     ) => `Not surveyed: ${clean(k.key)} (${k.reason === "other_organization" ? "Shopify places it in another organization" : "not in this organization's app list"}).`),
        "Each snapshot is kept, dated, for the quote and the switch checks. Run again to add a newer one.",
      ]);
    },
  },
  ...(["create", "remove", "reconcile"]         ).map((action)          => ({
    path: ["migrate", "rehearsal", action],
    usage: `glow migrate rehearsal ${action} <client> <production client id> --organization <id> ${action === "create" ? "--planned <file>" : action === "remove" ? "[--app-deleted]" : "--record-version <n> --reason <findings> [--app-id <id> --client-id <key> | --no-app] [--store <domain> | --no-store]"}`,
    summary: `${action} an isolated migration rehearsal through the Partner Link (operator)`,
    group: "Session",
    audience: "operator",
    flags: action === "create" ? ["organization", "planned"] : action === "remove" ? ["organization", "app-deleted"] : ["organization", "record-version", "reason", "app-id", "client-id", "no-app", "store", "no-store"],
    async run(c) {
      const [client, app, ...extra] = c.args.positionals;
      const organization = flag(c.args, "organization");
      if (!client || !app || !organization || extra.length || c.args.rest !== null) throw usage(this.usage);
      let planned         ;
      if (action === "create") {
        const file = flag(c.args, "planned");
        if (!file) throw usage(this.usage);
        try { planned = JSON.parse(readFileSync(file, "utf8")); } catch { throw usage("--planned must name a readable JSON config file."); }
        if (planned && typeof planned === "object" && "configuration" in planned) planned = (planned       ).configuration;
        if (!planned || typeof planned !== "object" || Array.isArray(planned)) throw usage("--planned must contain a config object.");
      }
      const b = await c.api().ok("POST", `/clients/${encodeURIComponent(client)}/migrate/rehearsal/${action}`, {organization, app, ...(action === "create" ? {planned} : action==="remove" ? {appDeleted: has(c.args,"app-deleted")} : {version:Number(flag(c.args,"record-version")),reason:flag(c.args,"reason"),appId:flag(c.args,"app-id"),clientId:flag(c.args,"client-id"),noApp:has(c.args,"no-app"),store:flag(c.args,"store"),noStore:has(c.args,"no-store")})});
      print(c, b, () => (b.instructions ?? []).map(clean));
      return b.ok === true ? 0 : 1;
    },
  })),
  {
    path: ["migrate", "switch-check"],
    usage: "glow migrate switch-check --client <client> <organization id> --app <client id> (--pre [--override <reason>] | --post) --planned <file>",
    summary: "Before or after a migration's deploy, check the app's live config through the Partner Link against the survey and our plan (operator)",
    group: "Session",
    audience: "operator",
    flags: ["client", "app", "pre", "post", "planned", "override"],
    async run(c) {
      const u = "glow migrate switch-check --client <client> <organization id> --app <client id> (--pre [--override <reason>] | --post) --planned <file>";
      const [org, ...extra] = c.args.positionals;
      const app = flag(c.args, "app");
      const file = flag(c.args, "planned");
      if (!org || extra.length || c.args.rest !== null || !app || !file || (c.args.flags.get("app") ?? []).length > 1) throw usage(u);
      if (has(c.args, "pre") === has(c.args, "post")) throw usage("Say which check: --pre before the deploy, --post after it.");
      const client = clientFlag(c);
      let planned         ;
      try {
        planned = JSON.parse(readFileSync(file, "utf8"));
      } catch {
        throw usage(`--planned ${file}: not a readable JSON file. Write it with: shopify app info --json > ${file}`);
      }
      if (planned && typeof planned === "object" && !Array.isArray(planned) && (planned       ).configuration && typeof (planned       ).configuration === "object") {
        planned = (planned       ).configuration;
      }
      if (!planned || typeof planned !== "object" || Array.isArray(planned)) throw usage(`--planned ${file}: not a config object. Write it with: shopify app info --json > ${file}`);
      const phase = has(c.args, "pre") ? "pre" : "post";
      const override = flag(c.args, "override");
      if (override !== undefined && phase !== "pre") throw usage("--override goes with --pre: it lets the switch go on despite drift.");
      const b = await c.api().ok("POST", `/clients/${client}/migrate/switch-check`, { organization: org, app, phase, planned, ...(override !== undefined ? { override } : {}) });
      const lines = (t         ) => (typeof t === "string" && t ? t.split("\n").map((l) => `  ${clean(l)}`) : ["  (none)"]);
      print(c, b, () => {
        if (b.verdict === "lapsed") return [`Warning: ${clean(b.warning)}`];
        if (b.phase === "post") {
          return b.verdict === "ok"
            ? [`The active version of ${clean(app)} carries our URLs: application URL, redirect URLs, webhooks and app proxy.`]
            : [`The active version of ${clean(app)} does not point at us everywhere:`, ...(b.problems ?? []).map((p         ) => `  ${clean(p)}`)];
        }
        const head = `Survey snapshot of ${clean(app)} taken ${when(b.snapshotTakenAt)}.`;
        if (b.verdict === "overridden") {
          return [
            head,
            "The app changed since the survey (snapshot -> live):",
            ...lines(b.drift),
            `Overridden: the switch goes on. The reason is in ${client}'s Partner Link history: ${clean(b.reason)}`,
            "The deploy will change (live -> planned):",
            ...lines(b.planned),
          ];
        }
        if (b.verdict === "drift") {
          return [
            head,
            "Stop: the app changed since the survey (snapshot -> live):",
            ...lines(b.drift),
            "Update the planned TOML to keep what the customer added, take a new survey, and run this again; or, to go on as planned, run it again with --override <reason>.",
            "The deploy would change (live -> planned):",
            ...lines(b.planned),
          ];
        }
        return [head, `No drift since the survey${override !== undefined ? ", so no override was needed or recorded" : ""}. The deploy will change (live -> planned):`, ...lines(b.planned)];
      });
      return b.verdict === "drift" || b.verdict === "wrong" ? 1 : undefined;
    },
  },
  {
    path: ["link", "status"],
    usage: "glow link status --client <client>",
    summary: "The Client's Partner Links: organization, status, last refresh, and who confirmed each",
    group: "Session",
    audience: "developer",
    flags: ["client"],
    async run(c) {
      if (c.args.positionals.length) throw usage("glow link status --client <client>");
      const client = clientFlag(c);
      const b = await c.api().ok("GET", `/clients/${client}/links`);
      const links = Array.isArray(b.links) ? b.links : [];
      print(c, b, () =>
        links.length
          ? [
              ...table([
                ["ORGANIZATION", "ID", "STATUS", "CONFIRMED BY", "CONFIRMED", "LAST REFRESH", "INTEL"],
                ...links.map((l     ) => [clean(l.organization.name), clean(l.organization.id), clean(l.status), clean(l.confirmedBy), when(l.confirmedAt), l.refreshedAt ? when(l.refreshedAt) : "-", l.intel ? `set by ${clean(l.intel.setBy)} ${when(l.intel.setAt)}` : "-"]),
              ]),
              "Each link works through its confirmer's Shopify access. A lapsed one is re-done with glow link shopify.",
            ]
          : [`${client} has no Partner Link. Make one with glow link shopify --client ${client}.`],
      );
    },
  },
  {
    path: ["link", "invitations"],
    usage: "glow link invitations --client <client>",
    summary: "A Platform operator's Link Invitations for a Client: open, used, revoked or expired",
    group: "Session",
    audience: "operator",
    flags: ["client"],
    async run(c) {
      if (c.args.positionals.length) throw usage("glow link invitations --client <client>");
      const client = clientFlag(c);
      const b = await c.api().ok("GET", `/clients/${client}/links/invitations`);
      const list = Array.isArray(b.invitations) ? b.invitations : [];
      print(c, b, () =>
        list.length
          ? table([["INVITATION", "ISSUED BY", "CREATED", "EXPIRES", "STATE"], ...list.map((i     ) => [clean(i.id), clean(i.issuedBy), when(i.createdAt), when(i.expiresAt), clean(i.state)])])
          : [`${client} has no Link Invitation. Issue one with glow link shopify --client ${client} --invite.`],
      );
    },
  },
  {
    path: ["link", "invitations", "revoke"],
    usage: "glow link invitations revoke --client <client> <invitation id>",
    summary: "Revoke an open Link Invitation: its page stops working",
    group: "Session",
    audience: "operator",
    flags: ["client"],
    async run(c) {
      const [id, ...extra] = c.args.positionals;
      if (!id || extra.length) throw usage("glow link invitations revoke --client <client> <invitation id>");
      const client = clientFlag(c);
      const b = await c.api().ok("POST", `/clients/${client}/links/invitations/revoke`, { invitation: id });
      print(c, b, () => [`Revoked Link Invitation ${clean(b.invitation)} of ${client}: its page no longer works.`]);
    },
  },
  {
    path: ["link", "remove"],
    usage: "glow link remove --client <client> <organization id>",
    summary: "Remove a Partner Link: revoke it at Shopify and delete the Platform's copy of its tokens",
    group: "Session",
    audience: "developer",
    flags: ["client"],
    async run(c) {
      const [org, ...extra] = c.args.positionals;
      if (!org || extra.length) throw usage("glow link remove --client <client> <organization id>");
      const client = clientFlag(c);
      const b = await c.api().ok("POST", `/clients/${client}/links/remove`, { organization: org });
      print(c, b, () => [
        `Removed the link to ${clean(b.organization.name)} from ${client}; the Platform's copy of its tokens is deleted.`,
        !b.revoked
          ? "Shopify could not be reached to revoke it: check the organization's access at Shopify."
          : b.revokeConfirmed
            ? "Shopify confirmed the revoke."
            : b.revokeChecked
              ? "Shopify took the revoke but did not confirm it: check the organization's access at Shopify."
              : "Shopify took the revoke. It could not be checked: a refresh of the link was in flight.",
        ...(b.intelRemoved ? ["Its Glow Intel credential is deleted too. Delete the Partner API client in the Dev Dashboard as well: Shopify has no revoke for its token."] : []),
      ]);
    },
  },
  {
    path: ["sessions", "revoke"],
    usage: "glow sessions revoke <session id>",
    summary: "End one of your sessions at once, with the GLOW_TOKENs it created",
    group: "Session",
    audience: "developer",
    flags: [],
    async run(c) {
      const [id, ...extra] = c.args.positionals;
      if (!id || extra.length) throw usage("glow sessions revoke <session id>");
      const b = await c.api().ok("POST", `/sessions/${encodeURIComponent(id)}/revoke`);
      const n = Array.isArray(b.tokens) ? b.tokens.length : 0;
      print(c, b, () => [`Session ${clean(b.revoked)} revoked${n ? `, with the ${n === 1 ? "GLOW_TOKEN" : `${n} GLOW_TOKENs`} it created: ${b.tokens.map(clean).join(", ")}` : ""}.`]);
    },
  },
  {
    path: ["client", "invite"],
    usage: "glow client invite <client> <github-login> [--new-client] [--revoke]",
    summary: "Operator: invite a GitHub account to create Apps for a Client in the developer preview, or revoke its invitation",
    group: "Session",
    audience: "operator",
    flags: ["new-client", "revoke"],
    async run(c) {
      const [client, login, ...extra] = c.args.positionals;
      if (!client || !login || extra.length) throw usage("glow client invite <client> <github-login> [--revoke]");
      if (!/^[a-z][a-z0-9]{2,39}$/.test(client)) throw usage("That is not a Client id.");
      if (has(c.args, "revoke")) {
        const b = await c.api().ok("POST", `/clients/${client}/invitations/revoke`, { login });
        print(c, b, () => [`Revoked ${clean(b.login)}'s invitation to ${client}: its code no longer works.`]);
        return;
      }
      const b = await c.api().ok("POST", `/clients/${client}/invitations`, has(c.args, "new-client") ? { login, newClient: true } : { login });
      const code = String(b.code ?? "");
      if (!/^glowi_[A-Za-z0-9_-]{43}$/.test(code)) throw new CliError("The Platform answered without an invitation code.");
      const link = typeof b.link === "string" && /^https?:\/\/[A-Za-z0-9.:-]+\/billing\/invite#/.test(b.link) && b.link.endsWith(`#${code}`) ? b.link : null;
      print(c, b, () => [
        code,
        ...(link ? [`Link: ${link}`] : []),
        ...(b.newClient ? [`New Client id: ${clean(String(b.client ?? client))}. If it is misspelled, revoke this invitation now.`] : []),
        `An invitation for ${clean(b.invitation?.login)} to create Apps for ${client}: it works once, only for that GitHub account, until ${when(b.invitation?.expiresAt)}.`,
        link
          ? `Send them the link yourself: they open it, sign in with GitHub, accept and add a card, then install glow and run glow app create. Or send the code: glow login, then glow invite accept <code>. Issuing another replaces it; revoke it with glow client invite ${client} ${clean(b.invitation?.login)} --revoke.`
          : `Send the code to them yourself; they run glow login, then glow invite accept <code>. Issuing another replaces it; revoke it with glow client invite ${client} ${clean(b.invitation?.login)} --revoke.`,
      ]);
    },
  },
  {
    path: ["client", "show"],
    usage: "glow client show <client>",
    summary: "Operator: a Client's developer preview: its App cap, invited creators and invitations",
    group: "Session",
    audience: "operator",
    flags: [],
    async run(c) {
      const [client, ...extra] = c.args.positionals;
      if (!client || extra.length) throw usage("glow client show <client>");
      if (!/^[a-z][a-z0-9]{2,39}$/.test(client)) throw usage("That is not a Client id.");
      const b = await c.api().ok("GET", `/clients/${client}`);
      const apps            = Array.isArray(b.apps) ? b.apps : [];
      const creators        = Array.isArray(b.creators) ? b.creators : [];
      const invitations        = Array.isArray(b.invitations) ? b.invitations : [];
      print(c, b, () => [
        `${client}: ${b.preview ? "in the developer preview" : "not in the developer preview"}; ${apps.length} production App${apps.length === 1 ? "" : "s"}${apps.length ? ` (${apps.map(clean).join(", ")})` : ""}${b.preview ? ` of a cap of ${clean(b.cap)}` : ""}.`,
        ...(creators.length ? table([["CREATOR", "GITHUB ID", "SINCE"], ...creators.map((x) => [clean(x.login), clean(x.githubUserId), when(x.addedAt)])]) : ["No invited creator."]),
        ...(invitations.length
          ? table([["INVITATION", "FOR", "ISSUED BY", "EXPIRES", "STATE"], ...invitations.map((i) => [clean(i.id), clean(i.login), clean(i.issuedBy), when(i.expiresAt), clean(i.state)])])
          : ["No invitation issued."]),
      ]);
    },
  },
  {
    path: ["client", "cap"],
    usage: "glow client cap <client> <apps>",
    summary: "Operator: set how many production Apps a preview Client may have (2 unless raised)",
    group: "Session",
    audience: "operator",
    flags: [],
    async run(c) {
      const [client, n, ...extra] = c.args.positionals;
      if (!client || !n || extra.length || !/^[0-9]{1,3}$/.test(n)) throw usage("glow client cap <client> <apps>, such as glow client cap acme 3.");
      if (!/^[a-z][a-z0-9]{2,39}$/.test(client)) throw usage("That is not a Client id.");
      const b = await c.api().ok("POST", `/clients/${client}/cap`, { cap: Number(n) });
      print(c, b, () => [`${client} may now have ${clean(b.cap)} production App${b.cap === 1 ? "" : "s"}; it has ${clean(b.apps)}.`]);
    },
  },
  {
    path: ["client", "pay-link"],
    usage: "glow client pay-link <client> --app <name> --plan <plan> [--price <amount> --currency <usd|cad> [--term <months>]] [--name <billing name> --email <billing email>] | <client> --list | <client> <link-id> --revoke",
    summary: "Operator: a no-login payment link (30 days) where a Client agrees to an App's plan and adds a card; the first release then bills on that agreement",
    group: "Session",
    audience: "operator",
    flags: ["app", "plan", "price", "currency", "term", "name", "email", "list", "revoke"],
    async run(c) {
      const [client, id, ...extra] = c.args.positionals;
      const shape = "glow client pay-link <client> --app <name> --plan <plan> [--price <amount> --currency <usd|cad> [--term <months>]] [--name <billing name> --email <billing email>], or <client> --list, or <client> <link-id> --revoke";
      if (!client || extra.length) throw usage(shape);
      if (!/^[a-z][a-z0-9]{2,39}$/.test(client)) throw usage("That is not a Client id.");
      const app = flag(c.args, "app"), plan = flag(c.args, "plan"), name = flag(c.args, "name"), email = flag(c.args, "email");
      const revoke = has(c.args, "revoke"), list = has(c.args, "list");
      const price = flag(c.args, "price"), currency = flag(c.args, "currency"), term = flag(c.args, "term");
      if ((list || revoke) && (price !== undefined || currency !== undefined || term !== undefined)) throw usage(shape);
      let contract                                                                            ;
      if (price !== undefined || currency !== undefined || term !== undefined) {
        if (price === undefined || currency === undefined) throw usage("A contract price names both its amount and its currency: --price 249 --currency cad (and --term <months>, 12 unless given).");
        if (!/^[0-9]{1,5}(\.[0-9]{2})?$/.test(price)) throw usage("--price is the monthly amount before tax, such as 249 or 249.00.");
        if (currency !== "usd" && currency !== "cad") throw usage("--currency is usd or cad.");
        if (term !== undefined && !/^[1-9][0-9]?$/.test(term)) throw usage("--term is a number of months, such as 12.");
        contract = { monthlyCents: Math.round(Number(price) * 100), currency, termMonths: term === undefined ? 12 : Number(term) };
      }
      if (list) {
        if (app !== undefined || plan !== undefined || revoke || id !== undefined) throw usage(shape);
        const b = await c.api().ok("GET", `/clients/${client}/pay-links`);
        const links        = Array.isArray(b.links) ? b.links : [];
        print(c, b, () => (links.length ? table([["LINK", "APP", "PLAN", "PRICE", "STATE", "MADE", "EXPIRES"], ...links.map((l) => [clean(l.id), clean(l.app), clean(l.plan), l.monthlyCents === undefined ? "-" : `${moneyOf(l.monthlyCents, l.currency)}${l.contract ? " (contract)" : ""}`, clean(l.state), when(l.createdAt), when(l.expiresAt)])]) : [`${client} has no payment link.`]));
        return;
      }
      if (revoke) {
        if (!id || app !== undefined || plan !== undefined) throw usage(shape);
        if (!/^pl_[A-Za-z0-9]{20}$/.test(id)) throw usage("That is not a payment link's id: glow client pay-link <client> --list shows them.");
        const b = await c.api().ok("POST", `/clients/${client}/pay-links/revoke`, { id });
        print(c, b, () => [b.result === "revoked" ? `Payment link ${id} is revoked: it now shows a page saying it was replaced.` : `Payment link ${id} was already revoked.`]);
        return;
      }
      if (!app || !plan || id !== undefined) throw usage(shape);
      const b = await c.api().ok("POST", `/clients/${client}/pay-links`, { app, plan, ...(contract ? { contract } : {}), ...(name !== undefined ? { name } : {}), ...(email !== undefined ? { email } : {}) });
      const o = b.offer ?? {};
      if (contract && !o.contract) throw new CliError(`The Platform made payment link ${clean(b.id)} at the plan's list price, not the contract price: it does not know contract prices yet. Revoke it with glow client pay-link ${client} ${clean(b.id)} --revoke.`, 1);
      print(c, b, () => [
        `Payment link ${clean(b.id)} for ${client}'s App "${clean(o.app)}", the ${clean(o.plan)} plan at ${o.contract ? `a contract price of ${moneyOf(o.monthlyCents, o.contract.currency)} a month plus tax, all usage included, fixed for ${clean(o.contract.termMonths)} months` : `US$${(Number(o.monthlyCents) / 100).toFixed(2)} a month plus tax`}${o.discount ? ` (${clean(o.discount)})` : ""}. It works until ${when(b.expiresAt)}:`,
        "",
        `  ${clean(b.url)}`,
        "",
        "Send it by hand to whoever runs the Client's billing: they need no account. It is shown once and cannot be shown again; a new one for the same App revokes this one.",
        o.contract
          ? `Then run glow app create "${clean(o.app)}" --client ${client} --plan ${clean(o.plan)}: it waits at the payment step until the card is saved. The App then releases and serves unbilled. On cutover day, start its billing with glow billing confirm <app>: the first month is charged then, and monthly on that date after.`
          : `Then run glow app create "${clean(o.app)}" --client ${client} --plan ${clean(o.plan)}: it waits at the payment step until the card is saved, and the first production release bills on this agreement.`,
      ]);
    },
  },
  {
    path: ["client", "billing"],
    usage: "glow client billing <client> [--external|--card [--name <name> --email <email>]]",
    summary: "Operator: how a Client is billed (a read); --external bills it by invoice, outside Stripe; --card moves it back to card billing",
    group: "Session",
    audience: "operator",
    flags: ["external", "card", "name", "email"],
    async run(c) {
      const [client, ...extra] = c.args.positionals;
      const external = has(c.args, "external");
      const card = has(c.args, "card");
      const name = flag(c.args, "name");
      const email = flag(c.args, "email");
      if (!client || extra.length) throw usage("glow client billing <client> [--external|--card [--name <name> --email <email>]]");
      if (!/^[a-z][a-z0-9]{2,39}$/.test(client)) throw usage("That is not a Client id.");
      if (external && card) throw usage("--external and --card are opposites: give one.");
      if (!external && !card && (name !== undefined || email !== undefined)) throw usage("--name and --email go with --external or --card.");
      const mode = external ? "external" : card ? "stripe" : null;
      const b = mode
        ? await c.api().ok("POST", `/clients/${client}/billing`, { mode, ...(name !== undefined ? { name } : {}), ...(email !== undefined ? { email } : {}) })
        : await c.api().ok("GET", `/clients/${client}/billing`);
      const apps        = Array.isArray(b.apps) ? b.apps : [];
      const row = b.billing;
      print(c, b, () => [
        ...(external
          ? [b.created ? `${client} now has a billing row, billed by invoice (outside Stripe).` : !b.changed ? `${client} was already billed by invoice; nothing changed.` : b.from === "external" ? `${client} is billed by invoice; its billing contact was updated.` : `${client} is now billed by invoice (outside Stripe); it was ${clean(b.from)}.`]
          : []),
        ...(card
          ? [
              b.created || b.from === "external"
                ? `${client} is now billed by card. Nothing was stopped: its Apps keep serving. Set it up (the card, then a plan or none for each App) with glow billing setup --client ${client}; an operator's next glow login asks too.`
                : !b.changed
                  ? `${client} was already billed by card; nothing changed.`
                  : `${client} is billed by card; its billing contact was updated.`,
            ]
          : []),
        row
          ? `${client}: billed ${row.mode === "external" ? "by invoice (external)" : "through Stripe"}, to ${clean(row.name)} <${clean(row.email)}>; Stripe Customer: ${row.stripeCustomer ? "yes" : "none"}; invoice limit US$${clean(row.limitUsd)} a month.${row.setupDue ? ` Card billing is still to set up: glow billing setup --client ${client}.` : ""}`
          : `${client} has no billing row yet.`,
        ...(apps.length
          ? table([["APP", "SUBSCRIPTION", "STATUS"], ...apps.map((a) => [clean(a.app), a.subscription ? clean(a.subscription.id) : "none", a.subscription ? clean(a.subscription.status ?? "?") : "-"])])
          : ["No App of this Client in the registry."]),
      ]);
    },
  },
  {
    path: ["invite", "accept"],
    usage: "glow invite accept <code> [--agree-terms]",
    summary: "Accept an invitation to the developer preview, signed in as the GitHub account it names, agreeing to the Glow Platform terms of service",
    group: "Session",
    audience: "developer",
    flags: ["agree-terms"],
    async run(c) {
      const [code, ...extra] = c.args.positionals;
      if (!code || extra.length) throw usage("glow invite accept <code> [--agree-terms], with the code you were sent (glowi_...).");
      if (!has(c.args, "agree-terms")) {
        const read = `Accepting means you agree to the Glow Platform terms of service: ${PLATFORM_TERMS.url}`;
        if (!c.io.stdinIsTty || c.json) {
          throw usage(`${read}. Read them, then run glow invite accept <code> --agree-terms. Nothing was changed.`);
        }
        c.io.err(`${read} (version ${PLATFORM_TERMS.version}).`);
        const a = (await (c.io.ask ? c.io.ask("I have read and agree to the Glow Platform terms of service (y/N) ") : c.io.prompt("I have read and agree to the Glow Platform terms of service (y/N) "))).trim().toLowerCase();
        if (a !== "y" && a !== "yes") throw new CliError("The invitation was not accepted: it needs your agreement to the terms of service. Nothing was changed.", 1);
      }
      const b = await c.api().ok("POST", "/invitations/accept", { code, terms: PLATFORM_TERMS.version });
      print(c, b, () => [
        `You may now create Apps for ${clean(b.client)}: ${clean(b.apps)} of ${clean(b.cap)} made so far.`,
        ...(Array.isArray(b.ended) && b.ended.length
          ? [`As an invited creator you work only on Apps of the Clients you accepted, so your roles on ${b.ended.map(clean).join(", ")} have ended.`]
          : []),
        `Next: glow app create "<Name>".`,
      ]);
    },
  },
  {
    path: ["app", "create"],
    usage: 'glow app create "<Name>" [--client <client>] [--plan starter|standard|business] [--files] [--no-shopify] [--repo <owner/name>] [--organization <id>] [--email <billing email>] [--print]',
    summary: "Create an App (a Shopify App, or with --no-shopify one without Shopify) and its Dev App on the Platform for your Client (developer preview, by invitation); run it again to resume",
    group: "Session",
    audience: "developer",
    flags: ["client", "plan", "files", "no-shopify", "repo", "organization", "email", "print"],
    async run(c) {
      const [name, ...extra] = c.args.positionals;
      if (!name || extra.length) throw usage('glow app create "<Name>": one display name, quoted if it has spaces.');
      const body                          = { name };
      const client = flag(c.args, "client");
      if (client !== undefined && !/^[a-z][a-z0-9]{2,39}$/.test(client)) throw usage("Name the Client: --client <client id>.");
      if (client !== undefined) body.client = client;
      const plan = flag(c.args, "plan");
      if (plan !== undefined && !["starter", "standard", "business"].includes(plan)) throw usage("--plan is starter, standard or business; without it, a Client's first App is on the plan picked on its billing page, and any other on standard. For a Client's second or later App, starter is the US$9 asleep extra App and standard the US$19 awake one.");
      if (plan !== undefined) body.plan = plan;
      if (has(c.args, "files")) body.files = true;
      body.kind = has(c.args, "no-shopify") ? "plain" : "shopify";
      if (body.kind === "plain" && flag(c.args, "organization") !== undefined) throw usage("--organization names a Partner organization for the Shopify apps; an App made with --no-shopify has none.");
      for (const k of ["repo", "organization", "email"]) {
        const v = flag(c.args, k);
        if (v !== undefined) body[k] = v;
      }
      const quote = (s        ) => /^[a-zA-Z0-9_./:@=-]+$/.test(s) ? s : "'" + s.replaceAll("'", "'\\''") + "'";
      const resumeArgs = ["glow", "app", "create", name];
      for (const k of ["client", "plan", "files", "no-shopify", "repo", "organization", "email", "print"]) {
        if (has(c.args, k)) resumeArgs.push(`--${k}`, ...(["files", "no-shopify", "print"].includes(k) ? [] : [flag(c.args, k) ]));
      }
      resumeArgs.push("--api", c.base);
      const resume = `Resume: ${resumeArgs.map(quote).join(" ")}`;
      const api = c.api();
      const until = c.now() + CREATE_WAIT_MS;
      const opened = new Set        ();
      let last = "";
      let follow = false;
      let unreached = 0;
      for (;;) {
        let r       ;
        try {
          r = await api.call("POST", "/apps", { ...body, follow });
          unreached = 0;
        } catch (error) {
          if (!(error instanceof CliError) || error.code !== 1) throw error;
          if (++unreached <= CREATE_UNREACHED_TRIES && c.now() <= until) {
            await sleepFor(c.sleep, CREATE_POLL_MS);
            continue;
          }
          if (c.json) c.io.out(jsonOut({ status: "failed", step: "unreachable", message: error.message }));
          throw new CliError(`${error.message} glow app create did not finish: the run is kept on the Platform. ${resume}`);
        }
        if ((r.status === 409 && r.body?.error === "create_busy") || ((r.status === 429 || r.status === 503) && r.retryAfterMs !== undefined)) {
          if (c.now() > until) throw new CliError(`${refusal(r).message} ${resume}`);
          await sleepFor(c.sleep, Math.max(1000, r.retryAfterMs ?? 3000));
          continue;
        }
        if (r.status < 200 || r.status >= 300) throw refusal(r);
        const v = r.body ?? {};
        if (!follow && !c.json) {
          const from = PLAN_FROM[v.planFrom          ];
          if (from) c.io.err(`Plan: ${clean(v.plan)}, ${from(clean(v.client))}`);
        }
        follow = true;
        const w = v.waiting ?? null;
        const url = w?.page ? `${c.base}${w.page}` : (w?.url ?? "");
        const step = v.status === "running" && Array.isArray(v.steps)
          ? v.steps.find((s     ) => s.state !== "ok")?.step ?? v.step : v.step;
        const line = `${clean(step)}: ${v.status === "running" ? `Working on ${clean(step)}.` : clean(v.message)}`;
        if (!c.json && line !== last) {
          c.io.err(line);
          if (url && w?.kind !== "client_card") c.io.err(`  ${clean(url)}`);
        }
        last = line;
        if (url && !opened.has(url) && !c.json && !has(c.args, "print") && c.io.stdoutIsTty && OPENABLE[w.kind          ]?.test(url)) {
          opened.add(url);
          c.io.openUrl(url);
        }
        if (v.status === "done") {
          const completion = await createCompletion(c, v);
          print(c, { ...v, completion }, () => [
            `Created ${clean(v.name)} for ${clean(v.client)}: ${clean(v.apps?.prod)} (${v.extra ? `an extra App, ${clean(v.extra)}` : `plan ${clean(v.plan)}`}) and its Dev App ${clean(v.apps?.dev)}.`,
            ...table([
              ["repository", clean(v.repo)],
              ...(v.kind === "plain"
                ? [["kind", "plain (no Shopify)"]]
                : [
                    ["Partner organization", `${clean(v.organization?.name)} (${clean(v.organization?.id)})`],
                    ["Shopify app", clean(v.shopify?.prod)],
                    ["Shopify app (dev)", clean(v.shopify?.dev)],
                  ]),
            ]).map((l) => `  ${l}`),
            clean(v.message),
            ...completion.flatMap((e) => [
              `  ${clean(e.env)} (${clean(e.app)}): ${clean(e.url ?? "hostname unavailable")} — ${clean(e.message)}`,
              ...(e.follow ? [`    Follow: ${clean(e.follow)}`] : []),
            ]),
          ]);
          return 0;
        }
        const expired = typeof w?.expiresAt === "string" && Date.parse(w.expiresAt) <= c.now();
        if (v.status === "failed" || (v.status === "waiting" && (!FOLLOWED.has(w?.kind) || expired || (c.json && ON_A_PERSON.has(w?.kind))))) {
          if (c.json) c.io.out(jsonOut(v));
          else c.io.err(`${expired ? "The page has expired. " : ""}Stopped at ${clean(step)}. ${resume}`);
          return 1;
        }
        if (c.now() > until) {
          if (c.json) c.io.out(jsonOut(v));
          throw new CliError(`glow app create is still at ${clean(step)} after ${CREATE_WAIT_MS / 60_000} minutes. ${resume}`);
        }
        if (v.status === "waiting") await sleepFor(c.sleep, CREATE_POLL_MS);
      }
    },
  },
  {
    path: ["app", "delete-registry"],
    usage: "glow app delete-registry <client> <prod id>",
    summary: "Ask the bot to remove a deleted created App's production/Dev Registry pair (operator only)",
    group: "Session",
    audience: "operator",
    flags: [],
    async run(c) {
      const [client, prod, ...extra] = c.args.positionals;
      if (!client || !prod || extra.length || !/^[a-z][a-z0-9]{2,39}$/.test(client) || !/^[a-z][a-z0-9]{2,19}$/.test(prod)) {
        throw usage("glow app delete-registry <client> <prod id>");
      }
      const r = await c.api().call("POST", `/clients/${client}/apps/${prod}/delete-registry`);
      if (r.status < 200 || r.status >= 300) throw refusal(r);
      print(c, r.body, () => [
        `Requested removal of ${clean(r.body.prod)} and Dev ${clean(r.body.dev)}: ${clean(r.body.url)}`,
        "Review the pair and approve that PR's exact head as the requesting operator. Registry files remain until it merges.",
        `Next, once it merges and before the App leaves the balancer, as the owner (ops/release/CREATED-APPS.md, "Deleting a created App"), from a checkout of main:`,
        "  ENV=prod ops/monitoring/setup.sh --check   # lists the App's uptime checks and its outside monitor as deletes",
        "  ENV=prod ops/monitoring/setup.sh           # removes them, so the App's removal does not page as unreachable",
        "  ENV=prod ops/monitoring/setup.sh --check   # clean",
      ]);
    },
  },
  {
    path: ["intel", "record"],
    usage: "glow intel record <app> --workspace <id> --email <address>",
    summary: "Operator: record which Glow Intel workspace, and which one Intel user, an App's Glow Intel was set up with by hand",
    group: "Session",
    audience: "operator",
    flags: ["workspace", "email"],
    async run(c) {
      const u = "glow intel record <app> --workspace <id> --email <address>, with the App's id, the Glow Intel workspace's id and its one user's email address.";
      const [id, ...extra] = c.args.positionals;
      if (!id || extra.length) throw usage(u);
      if (!/^[a-z][a-z0-9]{2,19}$/.test(id)) throw usage("That is not an App id.");
      const workspace = flag(c.args, "workspace");
      const email = flag(c.args, "email");
      if (!workspace || !email) throw usage(u);
      const b = await c.api().ok("POST", `/apps/${id}/intel/record`, { workspace, email });
      print(c, b, () => [
        b.created ? `Recorded: Client ${clean(b.client)} has Glow Intel workspace ${clean(b.workspace)}, user ${clean(b.email)}.` : b.changed ? `Recorded: ${clean(b.app)} joins Client ${clean(b.client)}'s Glow Intel workspace ${clean(b.workspace)}.` : `${clean(b.app)} was recorded with that workspace and user already; nothing changed.`,
        `The Client's Apps on it: ${(Array.isArray(b.apps) ? b.apps : []).map(clean).join(", ") || "-"}.`,
        "Nothing was sent to Glow Intel. When the last of the Client's Apps with Glow Intel goes off in the registry, the workspace is suspended at once and its data is deleted 30 days later; switching one back on inside the 30 days cancels that.",
      ]);
    },
  },
  {
    path: ["intel", "on"],
    usage: "glow intel on <app> --email <address> [--partner-app <number>]",
    summary: "Operator: turn Glow Intel on for an App's Client: the workspace and its one user, the Partner API token, the App, and the user's sign-in",
    group: "Session",
    audience: "operator",
    flags: ["email", "partner-app"],
    async run(c) {
      const u = "glow intel on <app> --email <address> [--partner-app <number>], with the App's id and the one Glow Intel user's email address. --partner-app is the App's Partner App id when it is not the one stored with glow link intel.";
      const [id, ...extra] = c.args.positionals;
      if (!id || extra.length) throw usage(u);
      if (!/^[a-z][a-z0-9]{2,19}$/.test(id)) throw usage("That is not an App id.");
      const email = flag(c.args, "email");
      const partnerApp = flag(c.args, "partner-app");
      if (!email) throw usage(u);
      if (partnerApp !== undefined && !/^[0-9]{1,20}$/.test(partnerApp)) throw usage("--partner-app is the number in the App's Partner Dashboard address (.../apps/<number>).");
      const b = await c.api().ok("POST", `/apps/${id}/intel/on`, { email, ...(partnerApp ? { partnerApp } : {}) });
      const s = b.steps ?? {};
      const access =
        s.access === "added" ? `added ${clean(b.email)} to the Access policy`
        : s.access === "already" ? `${clean(b.email)} was on the Access policy already`
        : s.access === "kept" || s.access === "unchanged" ? "the Access policy needed no change"
        : s.access === "manual" ? "the Access policy is a step by hand (below)"
        : `the Access policy edit failed (${clean(b.accessError ?? "unknown")}); the rest is done, so running this again retries only that`;
      print(c, b, () => [
        `Glow Intel is on for Client ${clean(b.client)} (${clean(b.glowIntel)}): workspace ${clean(b.workspace)} ${s.workspace === "created" ? "made" : "found"}${s.resumed ? " and resumed" : ""}, user ${clean(b.email)}.`,
        ...(s.switchedOn ? ["It had been switched off: it is on again and its deletion is cancelled."] : []),
        ...(s.reattached ? [`${clean(b.app)} had been switched off on its own: it is attached again and its deletion is cancelled.`] : []),
        `Partner API token ${s.token === "replaced" ? "handed over again" : "handed over"}; Apps on the workspace: ${(Array.isArray(s.attached) ? s.attached : []).map(clean).join(", ") || "-"}; ${access}.`,
        ...(b.manualStep ? ["", "By hand:", `  ${clean(b.manualStep)}`] : []),
        "",
        `${clean(b.email)} signs in to Glow Intel with a one-time code sent to that address.`,
      ]);
    },
  },
  {
    path: ["app", "worker"],
    usage: "glow app worker <app>",
    summary: "Operator: switch a created App to worker mode in the registry (the bot commits \"worker\": true)",
    group: "Session",
    audience: "operator",
    flags: [],
    async run(c) {
      const [id, ...extra] = c.args.positionals;
      if (!id || extra.length) throw usage("glow app worker <app>, with the created App's id, such as glow app worker q4ld8w2x.");
      if (!/^[a-z][a-z0-9]{2,19}$/.test(id)) throw usage("That is not an App id.");
      const b = await c.api().ok("POST", `/apps/${id}/worker`, { worker: true });
      const where = b.state === "merged" ? "on main" : `in pull request #${clean(b.pull)}, waiting for the clients-directory merge rule`;
      print(c, b, () => [
        b.changed ? `${clean(b.app)} is in worker mode in the registry, ${where}.` : `${clean(b.app)} was in worker mode in the registry already; nothing changed.`,
        `Next, as the owner (ops/release/CREATED-APPS.md, "Adding a Worker to a created App"):`,
        `  ops/release/setup-app.sh ${clean(b.app)} --worker --project ${clean(b.project)}   # the pool; the tick job is kept until the Worker serves`,
        `  release ${clean(b.app)}, then run that script again: it deletes ${clean(b.app)}-tick once the pool runs the serving image`,
      ]);
    },
  },
  {
    path: ["app", "secrets", "sync"],
    usage: "glow app secrets sync <app> [--env dev|prod]",
    summary: "Operator: store a created App's SHOPIFY_API_SECRET from Shopify, through the Partner Link (both envs unless --env)",
    group: "Session",
    audience: "operator",
    flags: ["env"],
    async run(c) {
      const [id, ...extra] = c.args.positionals;
      if (!id || extra.length) throw usage("glow app secrets sync <app> [--env dev|prod], with the created App's id or its Dev App's, such as glow app secrets sync q4ld8w2x.");
      if (!/^[a-z][a-z0-9]{2,19}$/.test(id)) throw usage("That is not an App id.");
      const env = flag(c.args, "env");
      if (env !== undefined && env !== "dev" && env !== "prod") throw usage("--env must be dev or prod; leave it out for both.");
      const b = await c.api().ok("POST", `/apps/${id}/secrets/sync`, env ? { env } : {});
      const results                                                                                                  = Array.isArray(b.results) ? b.results : [];
      const said                                                          = {
        stored: (x) => `stored as a new version of ${clean(x.secret)}`,
        unchanged: (x) => `unchanged: ${clean(x.secret)} already holds Shopify's value, so no new version`,
        not_granted: (x) => `not granted: this Platform may not write ${clean(x.secret)} in ${clean(x.project)} yet. The grant is the owner's: ops/iam/dev-secret-write.sh (ops/iam/README.md), then run this again`,
        unread: (x) => `unread: Shopify did not give the client secret (${clean(x.reason ?? "no reason given")}), so nothing was stored. Run this again in a few minutes; if it says the same, the Platform's log has the read's warning`,
      };
      const stored = results.filter((x) => x.state === "stored");
      print(c, b, () => [
        `${clean(b.app)} (Client ${clean(b.client)}): SHOPIFY_API_SECRET read from Shopify through the Partner Link.`,
        ...results.map((x) => `  ${clean(x.env).padEnd(5)} ${clean(x.app)}  ${(said[x.state] ?? (() => clean(x.state)))(x)}`),
        ...(stored.length ? [`Release ${stored.length > 1 ? "each" : "it"} again so it reads the new value: ${stored.map((x) => `glow deploy ${clean(x.app)}`).join(", then ")}`] : []),
      ]);
      return results.every((x) => x.state === "stored" || x.state === "unchanged") ? 0 : 1;
    },
  },
  {
    path: ["app", "provision"],
    usage: "glow app provision <app> [--restart]",
    summary: "Operator: where a created App's provisioning stands, step by step; --restart starts it again from its first unfinished step",
    group: "Session",
    audience: "operator",
    flags: ["restart"],
    async run(c) {
      const [id, ...extra] = c.args.positionals;
      if (!id || extra.length) throw usage("glow app provision <app> [--restart], with the created App's id or its Dev App's.");
      if (!/^[a-z][a-z0-9]{2,19}$/.test(id)) throw usage("That is not an App id.");
      const b = has(c.args, "restart") ? await c.api().ok("POST", `/apps/${id}/provision`, {}) : await c.api().ok("GET", `/apps/${id}/provision`);
      const steps                                                 = Array.isArray(b.steps) ? b.steps : [];
      print(c, b, () => [
        `${clean(b.prod)} and its Dev App ${clean(b.dev)}: provisioning is ${clean(b.phase)}${b.at ? ` at ${clean(b.at.env)} ${clean(b.at.step)}` : ""}${b.started ? " (started again)" : ""}`,
        ...steps.map((s) => `  ${clean(s.env).padEnd(5)} ${clean(s.step).padEnd(10)} ${clean(s.state)}`),
        ...(b.phase === "owner" || b.phase === "failed" ? [`Next, as the owner, from a checkout of main: ops/provision/owner.py ${clean(id)}`] : []),
      ]);
    },
  },
  {
    path: ["app", "link"],
    usage: "glow app link <owner/repo> [--print]",
    summary: "Install the Platform's GitHub App on a repository you maintain, and show the ids the Platform releases it by",
    group: "Session",
    audience: "developer",
    flags: ["print"],
    async run(c) {
      const [repo, ...extra] = c.args.positionals;
      if (!repo || extra.length) throw usage("glow app link <owner/repo>, such as glow app link acme-co/orders.");
      const api = c.api();
      const until = c.now() + LINK_WAIT_MS;
      let opened = false;
      for (;;) {
        const r = await api.call("GET", "/repo-link", undefined, { repo });
        if ((r.status === 429 || r.status === 503) && !c.json && c.now() + (r.retryAfterMs ?? LINK_POLL_MS) < until) {
          await sleepFor(c.sleep, r.retryAfterMs ?? LINK_POLL_MS);
          continue;
        }
        if (r.status < 200 || r.status >= 300) throw refusal(r);
        const b = r.body ?? {};
        if (b.state === "linked") {
          print(c, b, () => [
            `Linked ${clean(b.repo)}: the Platform's GitHub App can read it, and you maintain it.`,
            ...table([
              ["repository", `${clean(b.repo)} (id ${clean(b.repoId)}, ${b.private ? "private" : "public"})`],
              ["branch", clean(b.branch)],
              ["installation", clean(b.installationId)],
            ]).map((l) => `  ${l}`),
            Array.isArray(b.registered) && b.registered.length
              ? `Already released here as ${b.registered.map(clean).join(", ")}.`
              : "No App is released from it yet: the Platform team sets one up from it.",
          ]);
          return;
        }
        if (b.state !== "not_installed") throw new CliError("The Glow Platform API gave an answer this glow does not know; upgrade it.");
        const url = String(b.installUrl ?? "");
        if (c.json) {
          c.io.out(jsonOut(b));
          return 1;
        }
        if (!opened) {
          opened = true;
          c.io.err(clean(b.message));
          c.io.err(`Pick "Only select repositories" and choose ${clean(b.repo)}, or add it to the App's existing installation.`);
          if (!has(c.args, "print") && c.io.stdoutIsTty && /^https:\/\/github\.com\/apps\/[a-z0-9-]+\/installations\/new$/.test(url)) c.io.openUrl(url);
          c.io.err(`Waiting for the installation (up to ${LINK_WAIT_MS / 60_000} minutes; Ctrl-C stops)...`);
        }
        if (c.now() + LINK_POLL_MS > until) throw new CliError(`The App is still not installed on ${clean(b.repo)} after ${LINK_WAIT_MS / 60_000} minutes. Install it at ${clean(url)}, then run glow app link again.`);
        await sleepFor(c.sleep, LINK_POLL_MS);
      }
    },
  },
  {
    path: ["tokens", "create"],
    usage: "glow tokens create [app] --name <name> [--role developer|maintainer] [--days 1-90]",
    summary: "A GLOW_TOKEN for CI: one App, your role at most, shown once",
    group: "Session",
    audience: "developer",
    flags: ["app", "name", "role", "days"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const name = flag(c.args, "name");
      if (!name) throw usage("--name is required (what the token is for, e.g. github-actions).");
      const days = flag(c.args, "days");
      const b = await c.api().ok("POST", "/tokens", { app, role: flag(c.args, "role") ?? "developer", name, days: days === undefined ? undefined : Number(days) });
      if (c.json) {
        c.io.out(jsonOut(b));
        return;
      }
      c.io.err(`GLOW_TOKEN ${clean(b.name)} (${clean(b.id)}): ${clean(b.role)} on ${clean(b.app)}, until ${when(b.expiresAt)}.`);
      c.io.err(clean(b.message));
      c.io.out(b.token);
    },
  },
  {
    path: ["tokens"],
    usage: "glow tokens",
    summary: "Your GLOW_TOKENs, and those on Apps you maintain",
    group: "Session",
    audience: "developer",
    flags: [],
    async run(c) {
      if (c.args.positionals.length) throw usage(`Unknown: glow tokens ${clean(c.args.positionals[0])}. glow tokens, glow tokens create, glow tokens revoke <id>.`);
      const b = await c.api().ok("GET", "/tokens");
      print(c, b, () =>
        table([
          ["TOKEN", "NAME", "APP", "ROLE", "CREATED BY", "EXPIRES", "LAST USED", "STATE"],
          ...(b.tokens ?? []).map((t     ) => [clean(t.id), clean(t.name), clean(t.app), clean(t.role), clean(t.createdBy), when(t.expiresAt), when(t.lastUsedAt), t.revokedAt ? "revoked" : "live"]),
        ]),
      );
    },
  },
  {
    path: ["tokens", "revoke"],
    usage: "glow tokens revoke <token id>",
    summary: "End a GLOW_TOKEN at once (its creator, or a maintainer of its App)",
    group: "Session",
    audience: "developer",
    flags: [],
    async run(c) {
      const [id, ...extra] = c.args.positionals;
      if (!id || extra.length) throw usage("glow tokens revoke <token id>");
      const b = await c.api().ok("POST", `/tokens/${encodeURIComponent(id)}/revoke`);
      print(c, b, () => [`GLOW_TOKEN ${clean(b.revoked)} revoked.`]);
    },
  },
  {
    path: ["status"],
    usage: "glow status [app]",
    summary: "What serves, the pin, the kill switch, recent releases",
    group: "Observe",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/status`);
      print(c, b, () => [
        `${clean(b.app?.id)}  ${clean(b.app?.name)}  (${clean(b.app?.repo)}@${clean(b.app?.branch)}, ${clean(b.app?.plan)})`,
        `  url:       ${clean(b.url)}`,
        `  serving:   ${clean(b.serving?.revision ?? "-")}  release ${clean(b.serving?.release ?? "-")}`,
        `  traffic:   ${(b.traffic ?? []).map((t     ) => `${clean(t.revision)} ${clean(t.percent)}%${t.tag ? ` (tag ${clean(t.tag)})` : ""}`).join(", ") || "-"}`,
        `  pin:       ${b.pin ? `${clean(b.pin.revision)} by ${clean(b.pin.by)} at ${when(b.pin.at)}` : "none"}`,
        `  kill switch: ${b.killSwitch?.tripped === null ? "unreadable" : b.killSwitch?.tripped ? `TRIPPED (${clean(b.killSwitch.reason)})` : "not tripped"}`,
        ...(b.worker ? [`  worker:    ${clean(b.worker.pool)} ${b.worker.state === "matches" ? `on the serving image, ${clean(b.worker.count)} instance(s)` : b.worker.state === "parked" ? "parked at 0" : b.worker.state === "drift" ? `ON ANOTHER IMAGE: ${clean(b.worker.message)}` : `unknown: ${clean(b.worker.message)}`}`] : []),
        "  releases:",
        ...(b.billing ? [`  billing:   not confirmed: ${clean(b.billing.sha).slice(0, 12)} holds before traffic for a yes to quote ${clean(b.billing.quote)}; see it with glow billing confirm ${clean(b.app?.id)}`] : []),
        ...(b.releases ?? []).map((r     ) => `    ${clean(r.sha).slice(0, 12)}  ${clean(r.state)}${r.state === "running" ? ` at ${clean(r.step)}` : ""}${r.billing ? " (billing not confirmed)" : ""}  ${when(r.at)}${r.message || r.error ? `  ${clean(r.message || r.error)}` : ""}`),
        ...((b.config ?? []).length ? ["  config releases:", ...b.config.map((x     ) => `    ${clean(x.id)}  ${clean(x.state)}  ${(x.changes ?? []).map(clean).join(", ")}`)] : []),
      ]);
    },
  },
  {
    path: ["open"],
    usage: "glow open [app] [--print]",
    summary: "Open the App in a browser (prints the address when not on a terminal)",
    group: "Observe",
    audience: "developer",
    flags: ["app", "print"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/open`);
      print(c, b, () => [clean(b.url), `console: ${clean(b.console)}`]);
      const url = String(b.url ?? "");
      if (!c.json && !has(c.args, "print") && c.io.stdoutIsTty && /^https:\/\/[A-Za-z0-9.-]+(\/|$)/.test(url)) c.io.openUrl(url);
    },
  },
  {
    path: ["logs"],
    usage: "glow logs [app] [--since 1h] [--severity warning] [--source service|migrate|task] [--revision <rev>] [--execution <exec>] [--grep <text>] [--limit 100]",
    summary: "The App's recent log lines from Cloud Logging",
    group: "Observe",
    audience: "developer",
    flags: ["app", "since", "severity", "source", "revision", "execution", "grep", "limit"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const q                                     = {};
      for (const k of ["since", "severity", "source", "revision", "execution", "grep", "limit"]) q[k] = flag(c.args, k);
      const b = await c.api().ok("GET", `/apps/${app}/logs`, undefined, q);
      print(c, b, () => (b.entries ?? [])
        .filter((e     ) => clean(e.text).trim() || ["WARNING", "ERROR", "CRITICAL", "ALERT", "EMERGENCY"].includes(e.severity))
        .map((e     ) => `${when(e.time)} ${clean(e.severity).padEnd(8)} ${e.where ? `[${clean(e.where)}] ` : ""}${clean(e.text).trim() ? clean(e.text) : "(no text; use --json)"}`));
    },
  },
  {
    path: ["env", "create"],
    usage: "glow env create [app] [--resume <env>] [--yes <quote id>]",
    summary: "Make yourself a Dev Environment: the App and its database, running in the cloud (writer)",
    group: "Environments",
    audience: "developer",
    flags: ["app", "resume", "confirm-addon", "yes", "yes-quote"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const resumeArg = flag(c.args, "resume");
      if (resumeArg !== undefined && !ENV_ARG.test(resumeArg)) throw usage(`${clean(resumeArg)} is not a Dev Environment id (glow env list shows them).`);
      const line = `glow env create ${app}`;
      const given = flag(c.args, "yes-quote");
      if (has(c.args, "yes") && !given) throw usage(`--yes takes the quote's id (q_...), the one ${line} shows: a bare --yes is not a yes to a price.`);
      if (given && resumeArg !== undefined) throw usage("--resume carries on with a Dev Environment and buys nothing: leave out --yes.");
      const api = c.api();
      let until = c.now() + ENV_CREATE_WAIT_MS;
      let resume = resumeArg;
      let ask                          = given ? { quote: given } : {};
      let purchase      = null;
      let last = "";
      let lastNote = "";
      let failures = 0;
      let failedAt = "";
      for (;;) {
        const r = await api.call("POST", `/apps/${app}/envs`, resume ? { resume } : ask);
        if (!resume && !Object.keys(ask).length && r.status === 409 && r.body?.error === "dev_env_limit") {
          ask = { addon: true };
          continue;
        }
        if (!resume && r.status === 200 && r.body?.confirmed === false) {
          const yes = await yesTo(c, line, async () => r.body.quote, (q) => `Pay ${usdOf(q.todayCents)} today and create it?`);
          if (!yes) return 1;
          ask = { quote: yes };
          until = c.now() + ENV_CREATE_WAIT_MS;
          continue;
        }
        if ((r.status === 409 && r.body?.error === "dev_env_busy") || ((r.status === 429 || r.status === 503) && r.retryAfterMs !== undefined)) {
          if (c.now() > until) throw refusal(r);
          await sleepFor(c.sleep, Math.max(1000, r.retryAfterMs ?? 3000));
          continue;
        }
        if (r.status < 200 || r.status >= 300) throw refusal(r);
        if (r.body?.purchase) {
          purchase = r.body.purchase;
          if (!c.json) {
            c.io.err(purchase.chargedCents === null
              ? `Bought on quote ${clean(purchase.quote)} (${usdOf(purchase.quotedCents)}); Stripe's invoice${purchase.invoice ? ` ${clean(purchase.invoice)}` : ""} could not be read back.`
              : `Charged ${usdOf(purchase.chargedCents)} today${purchase.invoice ? ` (${clean(purchase.invoice)})` : ""}; then ${usdOf(purchase.monthlyCents)} a month from ${clean(String(purchase.renewsAt).slice(0, 10))}, before tax, until you delete it.`);
            if (purchase.matches === false) c.io.err("note: Stripe's invoice differs from the quote; the Platform logged it for an operator.");
          }
        }
        const v = { ...r.body, ...(purchase ? { purchase } : {}) };
        resume = String(v.env ?? "");
        const steps        = v.steps ?? [];
        const done = steps.filter((s) => s.state === "ok").length;
        const failed = steps.find((s) => s.state === "failed");
        const progress = failed ? `${clean(v.env)}: ${clean(failed.step)} failed: ${clean(failed.error)}` : `${clean(v.env)}: ${done} of ${steps.length} steps done`;
        if (progress !== last && !c.json) c.io.err(progress);
        last = progress;
        if (v.envNote && v.envNote !== lastNote && !c.json) c.io.err(`${clean(v.env)}: secrets: ${clean(v.envNote)}`);
        lastNote = v.envNote ?? "";
        if (v.state === "running") {
          print(c, v, () => [
            `Dev Environment ${clean(v.env)} (#${clean(v.number)}) is running at https://${clean(v.host)}`,
            ...(v.shopify ? [`Its own Shopify app ${clean(v.shopify.record)}, on the dev store ${clean(v.shopify.store ?? "-")}`] : []),
            ...(v.shopify?.store && v.shopify.clientId ? [`Install it there once, to use it in the Shopify admin: https://${clean(v.shopify.store)}/admin/oauth/redirect_from_cli?client_id=${clean(v.shopify.clientId)}`] : []),
            ...(v.envNote ? [clean(v.envNote)] : []),
            `Open it: glow env open ${clean(app)} ${clean(v.env)}`,
          ]);
          return 0;
        }
        if (failed) {
          failures = failedAt === failed.step ? failures + 1 : 1;
          failedAt = failed.step;
          if (failures >= ENV_STEP_TRIES) {
            print(c, v, () => [`Stopped at ${clean(failed.step)}: ${clean(failed.error)}`, `Carry on later with: glow env create ${clean(app)} --resume ${clean(v.env)}`]);
            return 1;
          }
        }
        if (c.now() > until) {
          print(c, v, () => [`Still making ${clean(v.env)} after ${ENV_CREATE_WAIT_MS / 60_000} minutes.`, `Carry on with: glow env create ${clean(app)} --resume ${clean(v.env)}`]);
          return 1;
        }
        await sleepFor(c.sleep, ENV_POLL_MS);
      }
    },
  },
  {
    path: ["env", "list"],
    usage: "glow env list [app]",
    summary: "The App's Dev Environments: who made each, and where it is",
    group: "Environments",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/envs`);
      const envs        = b.envs ?? [];
      const left        = b.recordsToDelete ?? [];
      print(c, b, () => [
        ...(envs.length
          ? table([["ENV", "#", "STATE", "OPENER", "BASE", "MADE", "RESTORE UNTIL"], ...envs.map((e) => [clean(e.env), clean(e.number), clean(e.state), clean(e.opener), clean(e.base ?? "-").slice(0, 12), when(e.createdAt), e.restoreUntil ? when(e.restoreUntil) : "-"])])
          : [`${clean(app)} has no Dev Environments. Make one with: glow env create ${clean(app)}`]),
        ...envs.filter((e) => e.envNote).map((e) => `${clean(e.env)}: ${clean(e.envNote)}`),
        ...envs.filter((e) => e.image && e.image.current === false).map((e) => `${clean(e.env)}: on an older machine image; it moves to the new one within the hour after it stops${e.image.error ? ` (last try failed: ${clean(e.image.error)})` : ""}`),
        ...recordsToDelete(left),
      ]);
    },
  },
  {
    path: ["env", "open"],
    usage: "glow env open [app] <env> [--editor] [--print]",
    summary: "Open a Dev Environment's App, or its editor (opener only), with a one-hour link",
    group: "Environments",
    audience: "developer",
    flags: ["app", "print", "editor"],
    async run(c) {
      onlyAppNamed(c);
      const { app, rest } = await appOf(c, 1);
      const env = envArg(rest[0]);
      const b = await c.api().ok("POST", `/apps/${app}/envs/${env}/open`, has(c.args, "editor") ? { editor: true } : {});
      const appUrl = typeof b.appUrl === "string" ? b.appUrl : "";
      print(c, b, () => [
        ...(appUrl ? ["The editor:"] : []),
        clean(b.url),
        ...(appUrl ? ["The App itself (the editor's link signs in to the editor only):", clean(appUrl)] : []),
        `The ${appUrl ? "links work" : "link works"} until ${when(b.expiresAt)}; ${appUrl ? "they open" : "it opens"} ${clean(env)} for whoever has ${appUrl ? "them" : "it"}, so do not share ${appUrl ? "them" : "it"}.`,
      ]);
      const url = String(b.url ?? "");
      if (!c.json && !has(c.args, "print") && c.io.stdoutIsTty && /^https:\/\/[A-Za-z0-9.-]+(\/|$)/.test(url)) c.io.openUrl(url);
    },
  },
  {
    path: ["env", "share"],
    usage: "glow env share [app] <env>",
    summary: "A 24-hour link to a Dev Environment's App for someone without access, such as a reviewer (writer)",
    group: "Environments",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      onlyAppNamed(c);
      const { app, rest } = await appOf(c, 1);
      const env = envArg(rest[0]);
      const b = await c.api().ok("POST", `/apps/${app}/envs/${env}/share`, {});
      print(c, b, () => [
        clean(b.url),
        `Anyone with this link can use ${clean(env)}'s App until ${when(b.expiresAt)}. It does not open sync or the editor.`,
        `To end every link at once: glow env unshare ${clean(app)} ${clean(env)}`,
      ]);
    },
  },
  {
    path: ["env", "unshare"],
    usage: "glow env unshare [app] <env>",
    summary: "End every link to a Dev Environment at once, shared ones and your own (writer)",
    group: "Environments",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      onlyAppNamed(c);
      const { app, rest } = await appOf(c, 1);
      const env = envArg(rest[0]);
      const b = await c.api().ok("POST", `/apps/${app}/envs/${env}/unshare`, {});
      print(c, b, () => [
        `Every link to ${clean(env)} has ended, shared ones and your own. ${clean(b.note)}`,
        `Open it again with: glow env open ${clean(app)} ${clean(env)}`,
      ]);
    },
  },
  {
    path: ["env", "pull"],
    usage: "glow env pull [app] <env>",
    summary: "Merge main's latest into a Dev Environment, keeping your changes (its opener)",
    group: "Environments",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      onlyAppNamed(c);
      const { app, rest } = await appOf(c, 1);
      const env = envArg(rest[0]);
      const b = await c.api().ok("POST", `/apps/${app}/envs/${env}/pull`, {});
      const short = (sha         ) => clean(String(sha ?? "").slice(0, 12));
      const list = (xs         ) => (Array.isArray(xs) ? xs.map((x) => `  ${clean(x)}`) : []);
      const kept = Array.isArray(b.kept) ? b.kept.map((k                                   ) => `  ${clean(k.path)} (${clean(k.why)}): your version is kept`) : [];
      if (b.state === "clean") {
        print(c, b, () => [
          b.merged?.length || kept.length ? `Pulled main at ${short(b.head)} into ${clean(env)}: ${b.merged?.length ?? 0} file(s) updated.` : `${clean(env)} already has main at ${short(b.head)}.`,
          ...(kept.length ? ["Changed on one side and deleted on the other:", ...kept] : []),
        ]);
        return 0;
      }
      if (b.state === "conflicted") {
        print(c, b, () => [
          `Pulled main at ${short(b.head)} into ${clean(env)}, with conflicts in:`,
          ...list(b.conflicts),
          ...(kept.length ? ["Changed on one side and deleted on the other:", ...kept] : []),
          `Resolve the <<<<<<< ======= >>>>>>> markers in those files, then run glow env pull ${clean(app)} ${clean(env)} again. Promotion waits until they are gone.`,
        ]);
        return 1;
      }
      print(c, b, () => [`${clean(env)} still has conflict markers from the last pull in:`, ...list(b.conflicts), `Resolve them first, then run glow env pull ${clean(app)} ${clean(env)} again.`]);
      return 1;
    },
  },
  {
    path: ["env", "wake"],
    usage: "glow env wake [app] <env>",
    summary: "Start a stopped Dev Environment",
    group: "Environments",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      onlyAppNamed(c);
      const { app, rest } = await appOf(c, 1);
      const env = envArg(rest[0]);
      const r = await c.api().call("POST", `/apps/${app}/envs/${env}/wake`, {});
      if (r.status < 200 || r.status >= 300) throw refusal(r);
      const b = r.body ?? {};
      print(c, b, () => b.state === "running"
        ? [`${clean(env)} is running at https://${clean(b.host)}`]
        : [`${clean(env)}: ${clean(b.error ?? b.state)}. Run glow env wake ${clean(app)} ${clean(env)} again to carry on.`]);
      return b.state === "running" ? 0 : 1;
    },
  },
  {
    path: ["env", "restore"],
    usage: "glow env restore [app] <env>",
    summary: "Restore a swept Dev Environment from its snapshot (opener or maintainer)",
    group: "Environments",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      onlyAppNamed(c);
      const { app, rest } = await appOf(c, 1);
      const env = envArg(rest[0]);
      const r = await c.api().call("POST", `/apps/${app}/envs/${env}/restore`, {});
      if (r.status < 200 || r.status >= 300) throw refusal(r);
      const b = r.body ?? {};
      print(c, b, () => b.state === "running"
        ? [`${clean(env)} is running at https://${clean(b.host)}`]
        : [`${clean(env)}: ${clean(b.error ?? b.state)}. Run glow env restore ${clean(app)} ${clean(env)} again to carry on.`]);
      return b.state === "running" ? 0 : 1;
    },
  },
  {
    path: ["env", "promote"],
    usage: "glow env promote [app] <env> [-m <message>] [--dry-run] [--yes]",
    summary: "Send a Dev Environment's changes to the App's repository as a pull request (its opener, or a maintainer)",
    group: "Environments",
    audience: "developer",
    flags: ["app", "message", "dry-run", "yes"],
    async run(c) {
      onlyAppNamed(c);
      const { app, rest } = await appOf(c, 1);
      const env = envArg(rest[0]);
      const at = `/apps/${app}/envs/${env}/promote`;
      const plan = await c.api().ok("POST", at, {});
      const files                                     = Array.isArray(plan.files) ? plan.files : [];
      const refusals                                     = Array.isArray(plan.refusals) ? plan.refusals : [];
      const ignored           = Array.isArray(plan.ignored) ? plan.ignored : [];
      const into = plan.pr ? `pull request #${Number(plan.pr)} (${clean(plan.branch)})` : `a new pull request from ${clean(plan.branch)}`;
      const listing = () => [
        ...files.map((f) => `  ${({ added: "A", modified: "M", deleted: "D" }                          )[f.status] ?? "?"} ${clean(f.path)}`),
        ...(ignored.length ? [`Left out by .gitignore: ${ignored.map(clean).join(", ")}`] : []),
      ];
      if (refusals.length) {
        print(c, plan, () => [
          `${clean(env)} cannot be promoted as it is:`,
          ...refusals.map((r) => `  ${clean(r.path)}: ${clean(r.reason)}`),
          "Change or remove those files in the environment, then run glow env promote again.",
        ]);
        return 1;
      }
      if (!files.length) {
        print(c, plan, () => [`${clean(env)} has no changes against main at ${clean(String(plan.base ?? "").slice(0, 12))}: nothing to promote.`]);
        return 0;
      }
      if (has(c.args, "dry-run")) {
        print(c, plan, () => [`Promoting ${clean(env)} would send ${files.length} file(s) to ${into}:`, ...listing()]);
        return 0;
      }
      const interactive = c.io.stdinIsTty && !c.json;
      if (!has(c.args, "yes") && !interactive) throw usage("Promotion shows its file list and waits for a yes: run it in a terminal, or check it with --dry-run and add --yes.");
      let message = flag(c.args, "message");
      if (message === undefined) {
        if (!interactive) throw usage("A promotion needs a message: add -m <message>.");
      }
      if (!has(c.args, "yes")) {
        for (const l of [`${clean(env)} sends ${files.length} file(s) to ${into}:`, ...listing()]) c.io.err(l);
      }
      const ask = (q        ) => (c.io.ask ? c.io.ask(q) : c.io.prompt(q));
      if (message === undefined) message = (await ask("Message for the commit and pull request: ")).trim();
      if (!message.trim()) throw usage("A promotion needs a message: add -m <message>.");
      if (!has(c.args, "yes") && !/^(y|yes)$/i.test((await ask("Promote these files? [y/N] ")).trim())) {
        c.io.err("Nothing was promoted.");
        return 1;
      }
      const r = await c.api().ok("POST", at, { digest: plan.digest, message });
      print(c, r, () => [
        `${r.opened ? "Opened" : "Added to"} pull request #${Number(r.pr)}${r.url ? `: ${clean(r.url)}` : ""}`,
        `${Number(r.files)} file(s) in commit ${clean(String(r.commit ?? "").slice(0, 12))} on ${clean(r.branch)}. Merging it is the repository's own review; once it merges, run glow env pull ${clean(app)} ${clean(env)} before promoting again.`,
      ]);
      return 0;
    },
  },
  {
    path: ["env", "delete"],
    usage: "glow env delete [app] <env>",
    summary: "Delete a Dev Environment and everything on it (its opener, or a maintainer)",
    group: "Environments",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      onlyAppNamed(c);
      const { app, rest } = await appOf(c, 1);
      const env = envArg(rest[0]);
      const r = await c.api().call("POST", `/apps/${app}/envs/${env}/delete`, {});
      if (r.status < 200 || r.status >= 300) throw refusal(r);
      const b = r.body ?? {};
      if (b.deleted) {
        print(c, b, () => [`Deleted ${clean(env)}.`, ...(b.shopify?.deleteRecordAt ? recordsToDelete([{ record: b.shopify.record, deleteAt: b.shopify.deleteRecordAt }]) : [])]);
        return 0;
      }
      print(c, b, () => [`${clean(env)} is being deleted, but it did not finish: ${clean(b.error)}`, `Run glow env delete ${clean(app)} ${clean(env)} again to carry on.`]);
      return 1;
    },
  },
  {
    path: ["env", "reset"],
    usage: "glow env reset [app] <env> [--yes]",
    summary: "Drop a Dev Environment's database and rebuild it from the App's migrations and seed (its opener). The App is held stopped meanwhile. Asks first in a terminal; --yes otherwise.",
    group: "Environments",
    audience: "developer",
    flags: ["app", "yes"],
    async run(c) {
      onlyAppNamed(c);
      const { app, rest } = await appOf(c, 1);
      const env = envArg(rest[0]);
      if (!has(c.args, "yes")) {
        if (!c.io.stdinIsTty) throw usage(`This drops every row in ${clean(env)}'s database. Add --yes to reset it.`);
        const a = (await c.io.prompt(`Drop every row in ${clean(env)}'s database and rebuild it from the migrations and seed? (y/N) `)).trim().toLowerCase();
        if (a !== "y" && a !== "yes") {
          c.io.err("Not reset.");
          return 1;
        }
      }
      const api = c.api();
      const r = await api.call("POST", `/apps/${app}/envs/${env}/reset`, {});
      if (r.status < 200 || r.status >= 300) throw refusal(r);
      const op = String(r.body?.op ?? "");
      if (!/^[0-9a-f-]{36}$/.test(op)) throw new CliError(`The Platform started a reset of ${clean(env)} but gave no id to follow it by, so its outcome is unknown.`);
      if (r.body?.joined) c.io.err(`A reset of ${clean(env)} was already running; following it.`);
      const until = c.now() + RESET_FOLLOW_MS;
      let b                          = r.body ?? {};
      let step = "";
      let lost = "";
      for (;;) {
        if (b.state && b.state !== "running") break;
        if (typeof b.step === "string" && b.step !== step) {
          step = b.step;
          c.io.err(RESET_STEPS[step] ?? `Reset: ${clean(step)}.`);
        }
        if (c.now() > until) throw new CliError(`Reset ${op} of ${clean(env)} has not finished after ${RESET_FOLLOW_MS / 60_000} minutes${lost ? ` (last: ${lost})` : ""}. Its outcome is unknown: the database may still be rebuilding. Run glow env reset again later; it follows a reset still running.`);
        await c.sleep(RESET_POLL_MS);
        try {
          const s = await api.call("GET", `/apps/${app}/envs/${env}/reset/${op}`);
          if (s.status === 200) {
            b = s.body ?? {};
            lost = "";
            continue;
          }
          if (s.status === 404 && s.body?.error === "no_such_reset") throw refusal(s);
          lost = refusal(s).message;
        } catch (e) {
          if (!(e instanceof CliError) || /no_such_reset/.test(e.message)) throw e;
          lost = e.message;
        }
      }
      if (b.state === "refused") throw new CliError(`${clean(env)} refused the reset; nothing was dropped: ${clean(String(b.message ?? b.error ?? "no reason given"))}`);
      if (b.state === "failed") throw new CliError(`${clean(env)}'s reset failed after the drop (${clean(String(b.message ?? "no reason given"))}). Its database may be empty: run glow env reset again.`);
      const applied = Array.isArray(b.applied) ? b.applied.map(String) : [];
      b = { env: r.body?.env ?? env, op, state: b.state, applied: b.applied, seed: b.seed };
      print(c, b, () => [
        `Reset ${clean(env)}'s database: ${applied.length} migration${applied.length === 1 ? "" : "s"} applied${applied.length ? ` (${applied.map(clean).join(", ")})` : ""}.`,
        b.seed === "ran" ? "The seed ran." : b.seed === "none" ? "The App has no seed." : `The seed: ${clean(String(b.seed))}.`,
      ]);
      return 0;
    },
  },
  {
    path: ["env", "sync"],
    usage: "glow env sync [app] <env> [dir] [--prefer laptop|env] [--once]",
    summary: "Keep a folder on your laptop and a Dev Environment's App one tree, both ways, until you stop it (its opener). A file changed on both sides is a conflict: you are asked, or --prefer settles it. --once syncs and stops.",
    group: "Environments",
    audience: "developer",
    flags: ["app", "prefer", "once"],
    async run(c) {
      onlyAppNamed(c);
      const p = c.args.positionals;
      const { app, rest } = await appOf(c, ENV_ARG.test(p[0] ?? "") || p.length >= 3 ? 2 : 1);
      const env = envArg(rest[0]);
      const dir = rest[1] ? (isAbsolute(rest[1]) ? rest[1] : join(process.cwd(), rest[1])) : process.cwd();
      const prefer = flag(c.args, "prefer");
      if (prefer !== undefined && prefer !== "laptop" && prefer !== "env") throw usage("--prefer takes laptop or env.");
      if (existsSync(dir) && !lstatSync(dir).isDirectory()) throw usage(`${clean(dir)} is not a folder.`);
      const api = c.api();
      const link = async () => {
        const r = await api.call("POST", `/apps/${app}/envs/${env}/sync-link`, {});
        if (r.status < 200 || r.status >= 300) throw refusal(r);
        const url = String(r.body?.url ?? "");
        if (!/^wss:\/\/[A-Za-z0-9.-]+(:\d+)?\//.test(url) && !/^ws:\/\/(127\.0\.0\.1|localhost)(:\d+)?\//.test(url)) throw new CliError(`The sync link is not a WebSocket address: ${clean(url)}`, 1);
        return { url, token: String(r.body?.token ?? "") };
      };
      const ask = c.io.stdinIsTty && !prefer
        ? async (p        )                           => {
            for (;;) {
              const a = (await c.io.prompt(`${clean(p)} changed on your laptop and in ${clean(env)}. Keep the (l)aptop's, the (e)nvironment's, or (q)uit? `)).trim().toLowerCase();
              if (a === "l" || a === "laptop") return "laptop";
              if (a === "e" || a === "env") return "env";
              if (a === "q" || a === "quit" || a === "") return null;
            }
          }
        : undefined;
      const sync = new EnvSync({
        dir,
        envId: env,
        link,
        prefer: prefer                        ,
        ask,
        log: (l) => c.io.err(l),
        webSocket: (u, init) => new c.host.webSocket(u, init       ),
      });
      try {
        await sync.start();
      } catch (e) {
        sync.stop();
        throw e;
      }
      if (has(c.args, "once")) {
        sync.stop();
        print(c, { env, dir, version: sync.version }, () => [`${clean(dir)} and ${clean(env)} are in sync at version ${sync.version}.`]);
        return 0;
      }
      c.io.err(`sync: watching ${clean(dir)}; Ctrl-C stops`);
      const off = c.host.onSignal(() => sync.stop());
      try {
        await sync.done;
      } finally {
        off();
      }
      return 0;
    },
  },
  {
    path: ["env", "set"],
    usage: "glow env set [app] NAME=value... [--unset NAME]... [--wait]",
    summary: "Change plain env vars: a gated release of the serving image (maintainer)",
    group: "Configure",
    audience: "developer",
    flags: ["app", "unset", "wait"],
    async run(c) {
      const { app, rest } = await appOf(c, "names");
      const set                         = {};
      for (const kv of rest) {
        const i = kv.indexOf("=");
        if (i < 1) throw usage(`${clean(kv)} is not NAME=value (glow env unset NAME removes one).`);
        set[kv.slice(0, i)] = kv.slice(i + 1);
      }
      return envChange(c, app, set, c.args.flags.get("unset") ?? []);
    },
  },
  {
    path: ["env", "unset"],
    usage: "glow env unset [app] NAME... [--wait]",
    summary: "Remove plain env vars: a gated release (maintainer)",
    group: "Configure",
    audience: "developer",
    flags: ["app", "wait"],
    async run(c) {
      const { app, rest } = await appOf(c, "names");
      if (rest.some((n) => n.includes("="))) throw usage("glow env unset takes NAMEs only.");
      return envChange(c, app, {}, rest);
    },
  },
  {
    path: ["env", "status"],
    usage: "glow env status [app] <config release id> [--wait]",
    summary: "Where a config release (env or secrets) is",
    group: "Configure",
    audience: "developer",
    flags: ["app", "wait"],
    async run(c) {
      const { app, rest } = await appOf(c, 1);
      if (rest.length !== 1) throw usage("glow env status [app] <config release id>");
      const b = await c.api().ok("GET", `/apps/${app}/config/${encodeURIComponent(rest[0])}`);
      print(c, b, () => configLines(b.config));
      if (has(c.args, "wait")) return followConfig(c, app, String(b.config.id));
      return ["failed", "refused", "rolled_back"].includes(b.config.state) ? 1 : 0;
    },
  },
  {
    path: ["domains", "add"],
    usage: "glow domains add [app] <host>",
    summary: "Ask for a domain of your own on the App, like shop.example.com (maintainer). Nothing moves until you make the DNS records it shows you",
    group: "Configure",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app, host } = await domainArgs(c, "add");
      const b = await c.api().ok("POST", `/apps/${app}/domains`, { host });
      print(c, b, () => [b.added ? `Asked for ${clean(b.host)} on ${clean(b.app)}.` : `${clean(b.app)} has already asked for ${clean(b.host)}.`, ...domainLines(b)]);
    },
  },
  {
    path: ["domains", "status"],
    usage: "glow domains status [app] <host>",
    summary: "Where a domain is, and the DNS record to make next",
    group: "Configure",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app, host } = await domainArgs(c, "status");
      const b = await c.api().ok("GET", `/apps/${app}/domains/${encodeURIComponent(host)}`);
      print(c, b, () => [`${clean(b.host)} on ${clean(b.app)}`, ...domainLines(b)]);
    },
  },
  {
    path: ["domains", "list"],
    usage: "glow domains list [app]",
    summary: "The domains asked for on the App, and where each one is",
    group: "Configure",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app, rest } = await appOf(c, 0);
      if (rest.length) throw usage("glow domains list [app]");
      const b = await c.api().ok("GET", `/apps/${app}/domains`);
      print(c, b, () =>
        b.domains.length
          ? [...b.domains.map((d     ) => `${clean(d.host)}  ${domainState(d)}`), `glow domains status ${clean(b.app)} <host> says what to do next.`]
          : [`No domain has been asked for on ${clean(b.app)} with glow domains add. One that we set up for you is not listed here.`],
      );
    },
  },
  {
    path: ["domains", "remove"],
    usage: "glow domains remove [app] <host> [--proven]",
    summary: "Ask for a domain to be taken off the App, which frees its place (maintainer). Point its DNS elsewhere first: we keep serving it until you do. --proven for one whose record 1 or certificate is in place",
    group: "Configure",
    audience: "developer",
    flags: ["app", "proven"],
    async run(c) {
      const { app, host } = await domainArgs(c, "remove");
      const b = await c.api().ok("POST", `/apps/${app}/domains/${encodeURIComponent(host)}/remove`, has(c.args, "proven") ? { proven: true } : undefined);
      print(c, b, () => [b.asked ? `Asked for ${clean(b.host)} to be removed from ${clean(b.app)}.` : `The removal of ${clean(b.host)} from ${clean(b.app)} was already asked for.`, ...domainLines(b)]);
    },
  },
  {
    path: ["secrets", "set"],
    usage: "glow secrets set [app] NAME [--from-file <path>] [--wait]   (the value comes from stdin, the file, or a hidden prompt)",
    summary: "Store a secret in Secret Manager and release it: a gated release (maintainer)",
    group: "Configure",
    audience: "developer",
    flags: ["app", "from-file", "wait"],
    async run(c) {
      if (c.args.positionals.some((p) => p.includes("="))) throw usage("A secret's value is never taken from the command line: pipe it in (… | glow secrets set NAME), use --from-file, or type it at the prompt.");
      const { app, rest } = await appOf(c, 1);
      if (rest.length !== 1) throw usage("glow secrets set [app] NAME, with the value on stdin, in --from-file or at the prompt.");
      const name = rest[0];
      const value = await secretValue(c, name);
      const b = await c.api().ok("POST", `/apps/${app}/secrets`, { name, value: value.toString("base64") });
      print(c, b, () => [`Stored as version ${clean(b.version)} of ${clean(b.secret)}.`, ...configLines(b.config)]);
      if (has(c.args, "wait")) return followConfig(c, app, String(b.config.id));
      if (!c.json) c.io.err(`Follow it with: glow env status ${app} ${clean(b.config.id)} --wait`);
    },
  },
  {
    path: ["shopify", "deploy-token", "set"],
    usage: "glow shopify deploy-token set <app> [--env prod|dev]",
    summary: "Test and store a Shopify deploy token at a hidden prompt, for the App and its Dev App (maintainer)",
    group: "Configure",
    audience: "developer",
    flags: ["app", "env"],
    async run(c) {
      if (c.args.positionals.length > 1 || c.args.positionals.some((p) => !APP_ARG.test(p)))
        throw usage("glow shopify deploy-token set <app> [--env prod|dev]; the token is accepted only at the hidden prompt.");
      const env = flag(c.args, "env");
      if (env !== undefined && env !== "prod" && env !== "dev") throw usage("--env must be prod or dev.");
      if (!c.io.stdinIsTty) throw usage("Use an interactive terminal: this command reads the token at a hidden prompt.");
      const { app } = await appOf(c, 0);
      const info = await c.api().ok("GET", `/apps/${app}/shopify/deploy-token`, undefined, { env });
      const other = await siblingOf(c, info);
      c.io.err(`Shopify organization ${clean(info.organizationId)}: ${clean(info.adminUrl)}`);
      const apps = other ? `Shopify Apps ${clean(info.clientId)} (${clean(info.env)}) and ${clean(other.info.clientId)} (${clean(other.info.env)})` : `Shopify App ${clean(info.clientId)} (${clean(info.env)})`;
      if (info.organizationWide === true) {
        c.io.err(`For ${apps}, create a service account with organization-wide App development permission only and a 180-day expiry. This token is used only for Apps the Platform creates, and is reused for later Apps in this Client's Partner organization. Create its token, then paste it below.`);
      } else {
        c.io.err(`Create a service account for ${apps}, with App development permission only and a 180-day expiry. Create its token, then paste it below.`);
      }
      const token = await c.io.prompt("Shopify service-account token (hidden): ");
      const b = await c.api().ok("POST", `/apps/${app}/shopify/deploy-token`, { env: info.env, token });
      let d      = null;
      let failed                = null;
      if (other) {
        try {
          d = await other.api.ok("POST", `/apps/${other.app}/shopify/deploy-token`, { env: other.info.env, token });
        } catch (error) {
          if (!(error instanceof CliError)) throw error;
          failed = error.message;
        }
      }
      const stored = (x     , app        ) => [
        `Stored deploy token for ${clean(app)} as version ${clean(x.version)} of ${clean(x.secret)}.`,
        ...((x.also ?? [])         ).map((y) => `Also stored for ${clean(y.app)}, as version ${clean(y.version)} of ${clean(y.secret)}.`),
        ...((x.skipped ?? [])         ).map((y) => `Not stored for ${clean(y.app)}: ${clean(y.reason)}.`),
      ];
      print(c, other ? { ...b, sibling: d ? { app: other.app, api: other.base, ...d } : { app: other.app, api: other.base, error: failed } } : b, () => [
        ...stored(b, app),
        ...(d ? stored(d, other .app) : []),
      ]);
      if (failed) throw new CliError(`${failed} The token is stored for ${app} only; store it for ${other .app} with: ${other .retry}`);
    },
  },
  {
    path: ["releases"],
    usage: "glow releases [app] [--limit 20]",
    summary: "Recent releases and config releases",
    group: "Release",
    audience: "developer",
    flags: ["app", "limit"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/releases`, undefined, { limit: flag(c.args, "limit") });
      print(c, b, () => [
        ...(b.pin ? [`PINNED to ${clean(b.pin.revision)} by ${clean(b.pin.by)}: releases wait for glow unpin ${app}.`] : []),
        ...table([
          ["RUN", "SHA", "STATE", "TRIGGER", "REVISION", "PUSHED", "FINISHED"],
          ...(b.releases ?? []).map((r     ) => [clean(r.id), clean(r.sha).slice(0, 12), r.state === "running" ? `running (${clean(r.step)}${r.billing ? ", billing not confirmed" : ""})` : clean(r.state), clean(r.trigger), clean(r.revision ?? "-"), when(r.pushedAt), when(r.finishedAt)]),
        ]).flatMap((line, i) => {
          const r = i > 0 ? (b.releases ?? [])[i - 1] : null;
          const why = r?.state === "running" && typeof r.message === "string" ? clean(r.message).replace(/\s+/g, " ").trim() : "";
          return why ? [line, `  waiting: ${why}`] : [line];
        }),
        ...(b.releases ?? []).flatMap((r     ) => (r.warnings ?? []).map((w        ) => `warning, ${clean(r.sha).slice(0, 12)}: ${clean(w)}`)),
        ...((b.releases ?? []).some((r     ) => r.billing) ? [`A first release holds before traffic until its billing quote is confirmed: glow billing confirm ${app}.`] : []),
        ...((b.config ?? []).length ? ["", ...table([["CONFIG", "STATE", "REVISION", "CHANGES"], ...b.config.map((x     ) => [clean(x.id), clean(x.state), clean(x.revision ?? "-"), (x.changes ?? []).map(clean).join(", ")])])] : []),
      ]);
    },
  },
  {
    path: ["deploy"],
    usage: "glow deploy [app] [--wait]",
    summary: "Release the branch head now, through every gate a push goes through",
    group: "Release",
    audience: "developer",
    flags: ["app", "wait"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("POST", `/apps/${app}/deploy`);
      print(c, b, () => [clean(b.message)]);
      if (!has(c.args, "wait")) return;
      return follow(c, `Release ${b.run}`, async () => {
        const r = ((await c.api().ok("GET", `/apps/${app}/releases`, undefined, { limit: "50" })).releases ?? []).find((x     ) => String(x.id) === String(b.run));
        if (!r) throw new CliError(`Release ${clean(b.run)} is no longer listed; see glow releases ${app}.`);
        return { state: r.state, line: `${clean(r.sha).slice(0, 12)}: ${clean(r.state)}${r.step ? ` at ${clean(r.step)}` : ""}${r.error ? `: ${clean(r.error)}` : ""}` };
      });
    },
  },
  {
    path: ["rollback"],
    usage: "glow rollback [app] [--to <sha or revision>] [--shopify]",
    summary: "Pin an earlier release and move all traffic to it (--shopify: also release its Shopify app version)",
    group: "Release",
    audience: "developer",
    flags: ["app", "to", "shopify"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("POST", `/apps/${app}/rollback`, { to: flag(c.args, "to"), ...(has(c.args, "shopify") ? { shopify: true } : {}) });
      print(c, b, () => [clean(b.message)]);
      const shopifyBad = b.shopify && b.shopify.status !== "released" && b.shopify.status !== "already";
      return b.moved === false || shopifyBad ? 1 : 0;
    },
  },
  {
    path: ["unpin"],
    usage: "glow unpin [app]",
    summary: "Lift the pin: waiting releases continue",
    group: "Release",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("POST", `/apps/${app}/unpin`);
      print(c, b, () => [clean(b.message)]);
    },
  },
  {
    path: ["previews"],
    usage: "glow previews [app]",
    summary: "The App's pull-request previews: state, address, and how long each database took to make",
    group: "Release",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/previews`);
      print(c, b, () => [
        ...(b.message ? [clean(b.message)] : []),
        ...(b.previews?.length
          ? table([
              ["PR", "STATE", "COMMIT", "DATABASE", "TITLE"],
              ...b.previews.map((p     ) => [
                `#${clean(p.pr)}${p.fork ? " (fork)" : ""}${p.embed ? " (embed)" : ""}`,
                p.state === "creating" ? `creating (${clean(p.step)})` : clean(p.state),
                clean(p.sha),
                p.dbCreateMs === null || p.dbCreateMs === undefined ? "-" : `${(Number(p.dbCreateMs) / 1000).toFixed(1)} s`,
                clean(p.title).slice(0, 60),
              ]),
            ])
          : b.message
            ? []
            : ["No previews."]),
        ...(b.previews ?? []).filter((p     ) => p.url).map((p     ) => `#${clean(p.pr)}  ${clean(p.url)}   (glow previews open ${app} ${clean(p.pr)})`),
        ...(b.previews ?? []).filter((p     ) => p.note && p.state !== "live").map((p     ) => `#${clean(p.pr)}  ${clean(p.note)}`),
        ...(b.limits ? [`At most ${clean(b.limits.perApp)} per App and ${clean(b.limits.total)} in all; removed when the pull request closes or after ${clean(b.limits.idleDays)} idle days.`] : []),
        ...(b.embedLease ? [`The preview Shopify app is held by pull request #${clean(b.embedLease.pr)}.`] : []),
      ]);
    },
  },
  {
    path: ["previews", "open"],
    usage: "glow previews open [app] <pr> [--print]",
    summary: "Open a preview in a browser, signed in with your GitHub access (a link good for an hour)",
    group: "Release",
    audience: "developer",
    flags: ["app", "print"],
    async run(c) {
      const { app, rest } = await appOf(c, 1);
      const pr = prArg(rest[0]);
      const b = await c.api().ok("POST", `/apps/${app}/previews/${pr}/open`);
      print(c, b, () => [clean(b.url), `Good until ${when(b.expiresAt)}.`]);
      const url = String(b.url ?? "");
      if (!c.json && !has(c.args, "print") && c.io.stdoutIsTty && /^https:\/\/[A-Za-z0-9.-]+(\/|$)/.test(url)) c.io.openUrl(url);
    },
  },
  {
    path: ["previews", "share"],
    usage: "glow previews share [app] <pr>",
    summary: "A 24-hour link to a preview, for a reviewer without a sign-in",
    group: "Release",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app, rest } = await appOf(c, 1);
      const pr = prArg(rest[0]);
      const b = await c.api().ok("POST", `/apps/${app}/previews/${pr}/share`);
      print(c, b, () => [clean(b.url), `Anyone with this link can see the preview until ${when(b.expiresAt)}.`]);
    },
  },
  {
    path: ["incident"],
    usage: "glow incident [app]",
    summary: "Open incidents (not built yet)",
    group: "Release",
    audience: "operator",
    flags: ["app"],
    async run(c) {
      const { app } = await appOf(c, 0);
      await c.api().ok("GET", `/apps/${app}/incident`);
    },
  },
  {
    path: ["billing", "card"],
    usage: "glow billing card [--client <client>] [--email <billing email>] [--name <billing name>] [--wait] [--print]",
    summary: "Add the Client's card through Stripe Checkout (Stripe takes it; the Platform never sees it)",
    group: "Billing",
    audience: "developer",
    flags: ["client", "email", "name", "wait", "print"],
    async run(c) {
      const client = await billingClient(c);
      const body                         = {};
      for (const k of ["email", "name"]) {
        const v = flag(c.args, k);
        if (v !== undefined) body[k] = v;
      }
      const b = await c.api().ok("POST", `/clients/${client}/billing/checkout`, body);
      if (b.status !== "none") {
        print(c, b, () => [b.status === "external" ? `${clean(b.client)} is billed by invoice: no card is needed.` : `${clean(b.client)} already has a card on file; change it with glow billing portal.`]);
        return;
      }
      const url = String(b.checkout?.url ?? "");
      print(c, b, () => [
        `Add ${clean(b.client)}'s card on Stripe's page (it expires ${when(b.checkout?.expiresAt)}):`,
        `  ${clean(url)}`,
        has(c.args, "wait") ? "Waiting for Stripe to confirm the card..." : "Then run glow billing card again to see it on file, or add --wait.",
      ]);
      if (!c.json && !has(c.args, "print") && c.io.stdoutIsTty && /^https:\/\/checkout\.stripe\.com\//.test(url)) c.io.openUrl(url);
      if (!has(c.args, "wait")) return;
      const until = Date.parse(String(b.checkout?.expiresAt ?? "")) || Date.now() + 30 * 60_000;
      while (Date.now() < until) {
        await c.sleep(3_000);
        const s = await c.api().ok("GET", `/clients/${client}/billing/card`);
        if (s.status === "card") {
          if (!c.json) c.io.out(`${clean(client)}'s card is on file.`);
          return;
        }
      }
      throw new CliError(`Stripe did not confirm a card for ${client} before the page expired. Run glow billing card again.`);
    },
  },
  {
    path: ["billing", "portal"],
    usage: "glow billing portal [--client <client>] [--print]",
    summary: "Open Stripe's Customer Portal for the Client: change the card, see invoices (cancelling is not offered)",
    group: "Billing",
    audience: "developer",
    flags: ["client", "print"],
    async run(c) {
      const client = await billingClient(c);
      const b = await c.api().ok("POST", `/clients/${client}/billing/portal`);
      const url = String(b.url ?? "");
      print(c, b, () => [`${clean(b.client)}'s billing portal: ${clean(url)}`]);
      if (!c.json && !has(c.args, "print") && c.io.stdoutIsTty && /^https:\/\/billing\.stripe\.com\//.test(url)) c.io.openUrl(url);
    },
  },
  {
    path: ["billing", "status"],
    usage: "glow billing status [app]",
    summary: "Plan, webhook events and busy hours against what the plan includes, the cap on extra charges, and a pause and when it ends",
    group: "Billing",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/billing`);
      const usd = (n         ) => `$${Number(n ?? 0).toFixed(2)}`;
      const num = (n         ) => Number(n).toLocaleString("en-US");
      const events = b.eventsRead === false ? "not available yet" : num(b.events);
      const day = (d         ) => clean(String(d ?? "")).slice(0, 10);
      const used = b.busy && b.busy.usedHours !== null ? num(b.busy.usedHours) : "not available yet";
      const busy = !b.busy
        ? "not available"
        : `${used}${b.busy.usedHours === null ? `; ${num(b.busy.allowanceHours)}` : ` of ${num(b.busy.allowanceHours)}`} included this ${b.busy.period === "week" ? `week (Monday ${day(b.busy.from)} to Monday ${day(b.busy.until)}, 00:00 UTC)` : "month"}`;
      const warning = (n     )         => {
        const kind = String(n.scope ?? "").split(":")[0];
        const level = String(n.level ?? "");
        const pct = /^\d+$/.test(level);
        if (kind === "busy" && (pct || level === "allowance")) return pct ? `busy hours at ${level}%` : "busy hours: all included hours used";
        if (kind === "busy-week" && pct) return `this week's busy hours at ${level}%`;
        if (kind === "app" && level === "allowance") return "events: all included events used";
        if (kind === "app" && pct) return `overage at ${level}% of the cap`;
        return kind === "app" ? clean(level) : `${clean(n.scope)} ${clean(level)}`;
      };
      const stopped = (s     )         => {
        if (s.kind !== "compute") return `since ${when(s.since)}: ${clean(s.reason)}`;
        if (s.backDue) return "it was paused for the week's busy hours and is being brought back";
        return `${s.confirmed ? `paused since ${when(s.since)}` : "being paused"}: the week's busy hours are used. Back on Monday ${day(s.backAt)} at 00:00 UTC, or within minutes of an upgrade`;
      };
      const late = (l     ) => (l.late ? "  (late: on the next invoice)" : "");
      const overageLines = (l     )           => [
        `    ${clean(l.period)}  events      ${usd(l.usd)}  ${clean(l.units)} x 100k${late(l)}`,
        ...(l.busyHours ? [`    ${clean(l.period)}  busy hours  ${usd(l.busyHours.usd)}  ${clean(l.busyHours.units)} h${late(l.busyHours)}`, `    ${clean(l.period)}  total       ${usd(l.totalUsd)}`] : []),
      ];
      print(c, b, () => [
        `${clean(b.app)}  ${clean(b.plan)}  (client ${clean(b.client)}, ${b.billingMode === "external" ? "invoice-billed" : `Stripe: ${clean(b.subscription ?? "no subscription")}`})`,
        ...(b.confirm ? [`  billing not confirmed: the first release ${clean(b.confirm.sha).slice(0, 12)} holds before traffic for a yes to quote ${clean(b.confirm.quote)}; glow billing confirm ${clean(b.app)}`] : []),
        `  month:     ${clean(b.month)}  events ${events}${b.eventsRead === false ? "; " : " of "}${num(b.allowance)} included  (usage through ${clean(b.usageThrough ?? "-")})`,
        `  busy hours: ${busy}`,
        ...(b.cap
          ? [
              `  cap:       ${b.cap.default ? "not set" : `${usd(b.cap.usd)} a month`} (one cap covers events and busy hours); at the cap: ${b.cap.atCap === "stop" ? "the App is paused (Client opted in)" : "keeps serving, unbilled"}`,
              b.overageUsd === null ? "  overage:   at the cap; nothing more is charged this month" : `  overage:   ${usd(b.overageUsd)} billed${b.capped ? " (capped)" : ""} of ${usd(b.overageOwedUsd)} owed${b.cap.default || b.cap.reachedAtEvents == null ? "" : `; the cap is reached at ${Number(b.cap.reachedAtEvents).toLocaleString("en-US")} events`}`,
            ]
          : b.contract
            ? [
                `  contract:  ${moneyOf(b.contract.monthlyCents, b.contract.currency)} a month before tax, fixed for ${clean(b.contract.termMonths)} months from ${clean(String(b.contract.startedAt).slice(0, 10))} to ${clean(String(b.contract.termEnds).slice(0, 10))}`,
                "  cap:       none (a contract price includes all usage: nothing extra is charged, and the App is never paused for usage)",
              ]
            : [`  cap:       none (${clean(b.plan)} has no overage: nothing extra is charged)`]),
        ...(b.contract
          ? (b.charges?.next ? [`  next:      on ${clean(String(b.charges.next.at).slice(0, 10))}, the contract price plus tax`] : [])
          : b.charges
          ? [
              ...(b.charges.devEnvironments ? [`  dev envs:  ${clean(b.charges.devEnvironments.quantity)} extra, ${usd(b.charges.devEnvironments.monthlyUsd)} a month beside the plan`] : []),
              `  charged:   ${usd(b.charges.chargedUsd)} so far this month`,
              `  next:      ${b.charges.next ? `${usd(b.charges.next.usd)} on ${clean(String(b.charges.next.at).slice(0, 10))}, as Stripe has it today (this month's overage is added to it)` : "none: the subscription is ending"}`,
            ]
          : [`  estimate:  ${b.estimateUsd === null ? "not shown once the overage is at the cap" : `${usd(b.estimateUsd)} this month${b.billingMode === "external" ? "" : " at list price, before any extra Dev Environment, discount, part-month or tax"}`}`]),
        `  warnings:  ${(b.noticesSent ?? []).map(warning).join(", ") || "none sent"}`,
        `  stopped:   ${b.stopped ? stopped(b.stopped) : "no"}`,
        ...(b.invoiceBilled ? [`  invoice limit: $${clean(b.invoiceBilled.limitUsd)} (${clean(b.invoiceBilled.note)})`] : []),
        ...((b.lastOverageLines ?? []).length ? ["  overage lines:", ...b.lastOverageLines.flatMap(overageLines)] : []),
        ...((b.refunds ?? []).length
          ? ["  refunds:", ...b.refunds.map((r     ) => `    ${when(r.at)}  ${usd(r.usd)} (tax ${usd(r.taxUsd)})  ${clean(r.mode)}  ${clean(r.invoice)}  ${clean(r.refund)}  ${r.outsidePlatform ? "made outside the Platform (Dashboard)" : `by ${clean(r.operator ?? "-")}: ${clean(r.reason)}`}`)]
          : []),
        ...(b.notes ?? []).map((n        ) => `  note: ${clean(n)}`),
      ]);
    },
  },
  {
    path: ["billing", "set"],
    usage: "glow billing set [app] [--cap <usd|default>] [--at-cap keep-serving|stop [--accept-webhook-loss]]",
    summary: "Set the monthly cap on extra events and busy hours together, in whole US dollars (maintainer); opting into the stop needs --accept-webhook-loss",
    group: "Billing",
    audience: "developer",
    flags: ["app", "cap", "at-cap", "accept-webhook-loss"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const body                          = {};
      const cap = flag(c.args, "cap");
      if (cap !== undefined) {
        if (cap === "default") body.cap = "default";
        else if (/^(0|[1-9][0-9]{0,5})$/.test(cap)) body.cap = Number(cap);
        else throw usage("--cap is a whole number of US dollars (0 or more), or default.");
      }
      const atCap = flag(c.args, "at-cap");
      if (atCap !== undefined) {
        if (atCap !== "keep-serving" && atCap !== "stop") throw usage("--at-cap is keep-serving or stop.");
        body.atCap = atCap;
        if (atCap === "stop" && has(c.args, "accept-webhook-loss")) body.acknowledgeWebhookLoss = true;
      }
      if (!Object.keys(body).length) throw usage("glow billing set [app] --cap <usd> and/or --at-cap keep-serving|stop");
      const b = await c.api().ok("POST", `/apps/${app}/billing`, body);
      print(c, b, () => [`${clean(b.app)}: ${(b.changed ?? []).map(clean).join(", ")}.`, clean(b.note)]);
    },
  },
  {
    path: ["billing", "cancel"],
    usage: "glow billing cancel <app> --now [--client-asked]",
    summary: "Operator: end a created App's Stripe subscription now; the unused days refunded to the card (the Client asked, or its last paid App) or credited",
    group: "Billing",
    audience: "operator",
    flags: ["now", "client-asked"],
    async run(c) {
      const [app, ...extra] = c.args.positionals;
      if (!app || extra.length || !has(c.args, "now")) throw usage("glow billing cancel <app> --now [--client-asked]: name the App; --now ends its subscription at once.");
      if (!APP_ARG.test(app)) throw usage(`${clean(app)} is not an App id.`);
      const b = await c.api().ok("POST", `/apps/${app}/billing/cancel`, { when: "now", asked: has(c.args, "client-asked") ? "client" : "platform" });
      const m = b.money;
      const usd = (cents         ) => `$${(Number(cents ?? 0) / 100).toFixed(2)}`;
      const money = !m
        ? ""
        : m.kind === "refund"
          ? ` The unused days, ${usd(m.amountCents)} with ${usd(m.taxCents)} tax, were refunded to the card (${(m.refunds ?? []).map((l     ) => clean(l.refund)).join(", ")}).`
          : m.kind === "credit"
            ? ` The unused days are a prorated credit on the Client's balance (${(m.finalized ?? []).map(clean).join(", ") || "no invoice"}), used by its other Apps' invoices.`
            : ` Nothing was refunded or credited${m.note ? `: ${clean(m.note)}` : "."}`;
      print(c, b, () => [
        `${clean(b.app)}: subscription ${clean(b.subscription)} is ${clean(b.status)}.${money}`,
        ...((m?.held ?? []).length ? [`note: draft invoice${m.held.length === 1 ? "" : "s"} ${m.held.map(clean).join(", ")} held (auto-advance off), the reason recorded on ${m.held.length === 1 ? "it" : "them"}.`] : []),
        ...(b.synced ? [] : ["note: the Platform's billing record has not taken Stripe's answer yet; the webhook brings it in. Check with glow billing status."]),
      ]);
    },
  },
  {
    path: ["billing", "refund"],
    usage: 'glow billing refund <app> [--invoice <in_...>] --full|--unused --reason "<text>" [--with-extras] [--yes]',
    summary: "Operator: refund an App's charges to the card, with tax (--full ends the subscription; --unused refunds the unused days)",
    group: "Billing",
    audience: "operator",
    flags: ["invoice", "full", "unused", "reason", "with-extras", "yes"],
    async run(c) {
      const [app, ...extra] = c.args.positionals;
      const line = 'glow billing refund <app> [--invoice <in_...>] --full|--unused --reason "<text>"';
      if (!app || extra.length) throw usage(`${line}: name the App.`);
      if (!APP_ARG.test(app)) throw usage(`${clean(app)} is not an App id.`);
      const full = has(c.args, "full");
      const unused = has(c.args, "unused");
      if (full === unused) throw usage(`${line}: choose one of --full (every charge, and the subscription ends without proration) or --unused (the unused days of the current period).`);
      const reason = (flag(c.args, "reason") ?? "").trim();
      if (!reason) throw usage(`${line}: --reason is required, why this refund (it is recorded and shown on glow billing status).`);
      if (reason.length > 500) throw usage("--reason is at most 500 characters.");
      const invoice = flag(c.args, "invoice");
      if (invoice !== undefined && !/^in_[A-Za-z0-9]+$/.test(invoice)) throw usage("--invoice takes a Stripe invoice id (in_...).");
      const withExtras = has(c.args, "with-extras");
      if (withExtras && !full) throw usage("--with-extras goes with --full.");
      const body = { mode: full ? "full" : "unused", reason, withExtras, ...(invoice ? { invoice } : {}) };
      const usd = (cents         ) => `$${(Number(cents ?? 0) / 100).toFixed(2)}`;
      const total = (r     ) => [r, ...(r.extraResults ?? [])].reduce((n        , x     ) => n + Number(x.amountCents ?? 0), 0);
      const describe = (r     , done         ) => [
        `${clean(r.app)} (client ${clean(r.client)}): ${done ? "refunded" : "would refund"} ${usd(r.amountCents)} with ${usd(r.taxCents)} tax, ${clean(r.mode)}${r.cancels ? `; the subscription ${clean(r.subscription)} ${done ? "ended" : "ends"} now, without proration` : ""}.`,
        ...(r.lines ?? []).map((l     ) => `  ${clean(l.invoice)}  ${clean(l.charge)}  ${usd(l.amountCents)} (tax ${usd(l.taxCents)})${l.refund ? `  ${clean(l.refund)}` : ""}`),
        ...(r.held ?? []).map((h        ) => `  draft ${clean(h)} held (auto-advance off), the reason recorded on it`),
      ];
      if (!has(c.args, "yes")) {
        if (!c.io.stdinIsTty) throw usage("glow billing refund moves money and asks first: run it in a terminal, or add --yes.");
        const plan = await c.api().ok("POST", `/apps/${app}/billing/refund`, { ...body, preview: true });
        for (const l of [...(plan.extraResults ?? []).flatMap((x     ) => describe(x, false)), ...describe(plan, false)]) c.io.err(l);
        for (const w of plan.warnings ?? []) c.io.err(`warning: ${clean(w)}`);
        if (!total(plan)) c.io.err("Nothing is left to refund.");
        const a = (await c.io.prompt(`Refund ${usd(total(plan))} to the card for ${clean(app)}? (y/N) `)).trim().toLowerCase();
        if (a !== "y" && a !== "yes") {
          c.io.err("Nothing was refunded.");
          return;
        }
      }
      const b = await c.api().ok("POST", `/apps/${app}/billing/refund`, body);
      print(c, b, () => [
        ...(b.extraResults ?? []).flatMap((x     ) => describe(x, true)),
        ...describe(b, true),
        ...(b.warnings ?? []).map((w        ) => `warning: ${clean(w)}`),
        ...(b.synced === false ? ["note: the Platform's billing record has not taken Stripe's answer yet; the webhook brings it in. Check with glow billing status."] : []),
      ]);
    },
  },
  {
    path: ["billing", "reconcile"],
    usage: "glow billing reconcile",
    summary: "Operator: Platform Customers whose Stripe balance is not zero while none of their Apps has a live subscription",
    group: "Billing",
    audience: "operator",
    flags: [],
    async run(c) {
      if (c.args.positionals.length) throw usage("glow billing reconcile");
      const b = await c.api().ok("GET", "/billing/reconcile");
      print(c, b, () =>
        (b.stranded ?? []).length
          ? [...b.stranded.map((x     ) => `${clean(x.client)}  ${clean(x.customer)}  ${clean(x.kind)} ${clean(x.amount)}`), clean(b.note)]
          : ["No Platform Customer holds a balance without a live subscription."],
      );
    },
  },
  {
    path: ["billing", "setup"],
    usage: "glow billing setup [--client <client>]",
    summary: "Operator: set up a Client moved to card billing: its card on Stripe's page, then subscribe each App or leave it unbilled",
    group: "Billing",
    audience: "operator",
    flags: ["client"],
    async run(c) {
      const asked = flag(c.args, "client");
      if (asked !== undefined && !/^[a-z][a-z0-9]{2,39}$/.test(asked)) throw usage("--client takes a Client id, such as acme.");
      if (c.args.positionals.length) throw usage("glow billing setup [--client <client>]");
      if (!c.io.stdinIsTty || c.json) throw usage("glow billing setup asks a question per App: run it in a terminal. Without one, use glow billing card and glow billing subscribe <app>.");
      let client = asked;
      if (client === undefined) {
        const due           = (await c.api().ok("GET", "/whoami")).billingSetupDue ?? [];
        if (due.length !== 1) throw usage(due.length ? `Card billing is due for ${due.map(clean).join(", ")}: name one with --client.` : "No Client's card billing is due: name the Client with --client <client>.");
        client = due[0];
      }
      await billingSetup(c, client);
    },
  },
  {
    path: ["billing", "subscribe"],
    usage: "glow billing subscribe <app>",
    summary: "Operator: open the Stripe subscription of an App that already serves, on its Client's card, at its plan (charged now, prorated)",
    group: "Billing",
    audience: "operator",
    flags: [],
    async run(c) {
      const [app, ...extra] = c.args.positionals;
      if (!app || extra.length) throw usage("glow billing subscribe <app>: name the App.");
      if (!APP_ARG.test(app)) throw usage(`${clean(app)} is not an App id.`);
      const b = await c.api().ok("POST", `/apps/${app}/billing/subscribe`, {});
      print(c, b, () => [subscribedLine(b)]);
    },
  },
  {
    path: ["billing", "confirm"],
    usage: "glow billing confirm <app> [--yes <quote id>]",
    summary: "Show a created App's first billing quote (from Stripe's invoice preview) and, on a yes, open its subscription; a held first release then goes ahead",
    group: "Billing",
    audience: "developer",
    flags: ["yes", "yes-quote"],
    async run(c) {
      const [app, ...extra] = c.args.positionals;
      if (!app || extra.length) throw usage("glow billing confirm <app> [--yes <quote id>]: name the App.");
      if (!APP_ARG.test(app)) throw usage(`${clean(app)} is not an App id.`);
      const quote = await yesTo(c, `glow billing confirm ${app}`, async () => (await c.api().ok("POST", `/apps/${app}/billing/confirm`, {})).quote, (q) => `${q.contract ? "Start" : "Open"} ${clean(app)}'s ${q.contract ? "contract billing" : "subscription"} and ${q.contract ? "charge" : "pay"} ${moneyOf(q.todayCents, q.currency)} today?`);
      if (!quote) return;
      const b = await c.api().ok("POST", `/apps/${app}/billing/confirm`, { quote });
      print(c, b, () => [
        `${clean(app)}: subscription ${clean(b.subscription)} is ${clean(b.status)}; ${moneyOf(b.chargedCents, b.quote?.currency)} charged today${b.invoice ? ` (${clean(b.invoice)})` : ""}.`,
        ...(b.matches === false ? ["note: Stripe's invoice differs from the quote; the Platform logged it for an operator."] : []),
        `A first release held for this goes ahead by itself; watch it with glow releases ${clean(app)}.`,
      ]);
    },
  },
  {
    path: ["billing", "plan"],
    usage: "glow billing plan <app> <starter|standard|business> [--yes <quote id>]",
    summary: "Operator: change an App's billed plan; an upgrade shows Stripe's quote and is charged now (prorated) only on a yes, a downgrade waits for the month's end",
    group: "Billing",
    audience: "operator",
    flags: ["yes", "yes-quote"],
    async run(c) {
      const [app, plan, ...extra] = c.args.positionals;
      if (!app || !plan || extra.length) throw usage("glow billing plan <app> <starter|standard|business> [--yes <quote id>]");
      if (!APP_ARG.test(app)) throw usage(`${clean(app)} is not an App id.`);
      if (!["starter", "standard", "business"].includes(plan)) throw usage("The plan is starter, standard or business.");
      if (has(c.args, "yes") && !flag(c.args, "yes-quote")) throw usage(`--yes takes the quote's id (q_...), the one glow billing plan ${app} ${plan} shows: a bare --yes is not a yes to a price.`);
      const given = flag(c.args, "yes-quote");
      let b = given ? null : await c.api().ok("POST", `/apps/${app}/billing/plan`, { plan });
      if (!b || b.confirmed === false) {
        const first = b;
        const quote = await yesTo(c, `glow billing plan ${app} ${plan}`, async () => first .quote, (q) => `Upgrade ${clean(app)} to ${clean(q.plan)} and pay ${usdOf(q.todayCents)} today?`);
        if (!quote) return;
        b = await c.api().ok("POST", `/apps/${app}/billing/plan`, { plan, quote });
      }
      print(c, b, () => [
        b.kind === "unchanged"
          ? `${clean(b.app)} is already billed on ${clean(b.to)}; a pending downgrade, if there was one, is called off.`
          : b.kind === "upgrade"
            ? b.pending
              ? `${clean(b.app)}: the upgrade from ${clean(b.from)} to ${clean(b.to)} waits for its invoice ${clean(b.invoice ?? "")} to be paid; until then it stays on ${clean(b.from)}. Update the card with glow billing portal.`
              : `${clean(b.app)}: upgraded from ${clean(b.from)} to ${clean(b.to)} now; the prorated difference was invoiced and charged${b.invoice ? ` (${clean(b.invoice)})` : ""}.`
            : `${clean(b.app)}: moves from ${clean(b.from)} to ${clean(b.to)} at the end of this billing month; nothing is charged now.`,
        ...(b.registryPlan && b.registryPlan !== b.to ? [`note: ${clean(b.app)} still runs as ${clean(b.registryPlan)} (the registry's plan); this changed only what it is billed.`] : []),
        ...(b.synced === false ? ["note: the Platform's billing record has not taken Stripe's answer yet; the webhook brings it in. Check with glow billing status."] : []),
      ]);
    },
  },
  {
    path: ["billing", "worker"],
    usage: "glow billing worker <app> <on|off> [--yes <quote id>]",
    summary: "The always-awake job worker, a US$49 a month add-on on Standard: on shows Stripe's quote and is charged now (prorated) only on a yes; off ends it at the end of the billing month",
    group: "Billing",
    audience: "developer",
    flags: ["yes", "yes-quote"],
    async run(c) {
      const [app, state, ...extra] = c.args.positionals;
      if (!app || !state || extra.length) throw usage("glow billing worker <app> <on|off> [--yes <quote id>]");
      if (!APP_ARG.test(app)) throw usage(`${clean(app)} is not an App id.`);
      if (state !== "on" && state !== "off") throw usage("The always-awake worker is on or off.");
      const on = state === "on";
      if (!on && (has(c.args, "yes") || flag(c.args, "yes-quote"))) throw usage("Ending the always-awake worker charges nothing, so it takes no --yes.");
      if (has(c.args, "yes") && !flag(c.args, "yes-quote")) throw usage(`--yes takes the quote's id (q_...), the one glow billing worker ${app} on shows: a bare --yes is not a yes to a price.`);
      const given = flag(c.args, "yes-quote");
      let b = given ? null : await c.api().ok("POST", `/apps/${app}/billing/worker`, { on });
      if (!b || b.confirmed === false) {
        const first = b;
        const quote = await yesTo(c, `glow billing worker ${app} on`, async () => first .quote, (q) => `Add the always-awake worker to ${clean(app)} for ${moneyOf(q.monthlyCents, q.currency)} a month, and pay ${moneyOf(q.todayCents, q.currency)} today?`);
        if (!quote) return;
        b = await c.api().ok("POST", `/apps/${app}/billing/worker`, { on, quote });
      }
      print(c, b, () => [
        b.kind === "added"
          ? `${clean(b.app)}: the always-awake worker is added; ${moneyOf(b.chargedCents, b.quote?.currency)} charged today${b.invoice ? ` (${clean(b.invoice)})` : ""}. Its next release moves its jobs onto its worker.`
          : b.kind === "kept"
            ? `${clean(b.app)}: the always-awake worker stays; its end is called off, and nothing is charged.`
            : b.kind === "removing"
              ? `${clean(b.app)}: the always-awake worker ends ${b.endsAt ? `on ${clean(String(b.endsAt).slice(0, 10))}, ` : ""}at the end of this billing month; nothing is charged now. Its jobs then run in the web process.`
              : b.kind === "superseded"
                ? `${clean(b.app)}: a pending change to the subscription finished first; nothing changed. Check with glow billing status ${clean(b.app)}.`
                : on
                  ? `${clean(b.app)} already has the always-awake worker; nothing changed.`
                  : `${clean(b.app)} has no always-awake worker to end; nothing changed.`,
        ...(b.matches === false ? ["note: Stripe's invoice differs from the quote; the Platform logged it for an operator."] : []),
        ...(b.synced === false ? ["note: the Platform's billing record has not taken Stripe's answer yet; the webhook brings it in. Check with glow billing status."] : []),
      ]);
    },
  },
  {
    path: ["db", "shell"],
    usage: "glow db shell [app] [--rw] [--print]",
    summary: "A Postgres login on the App's database for 60 minutes, through psql; read-only unless --rw (maintainer). It is dropped when you exit. --print shows the connection instead of starting psql.",
    group: "Data",
    audience: "developer",
    flags: ["app", "rw", "print"],
    run: dbShell,
  },
  {
    path: ["dev"],
    usage: "glow dev [app] --slot <a-e> [--offline [--port-index <0-9>]] [--store <domain>] [--migrate <command>] [--no-migrate] [--database-url <url>] [-- shopify args]",
    summary: "Take a dev slot, start its tunnel, migrate and run shopify app dev (--offline: a local lock, no tunnel; the port index comes from the Platform's checkout or --port-index)",
    group: "Dev",
    audience: "operator",
    flags: ["app", "slot", "offline", "port-index", "store", "migrate", "no-migrate", "database-url"],
    async run(c) {
      return devRun(c, c.dev);
    },
  },
  {
    path: ["dev", "slots"],
    usage: "glow dev slots [app]",
    summary: "The five slots: their address, port and store, and who holds each",
    group: "Dev",
    audience: "operator",
    flags: ["app"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/dev/slots`);
      print(c, b, () =>
        table([
          ["SLOT", "SEAT", "PORT", "ADDRESS", "HELD BY"],
          ...(b.slots ?? []).map((s     ) => [clean(s.slot), clean(s.seat), String(s.port), clean(s.host), s.held ? `${clean(s.held.holder)}${s.held.mine ? " (you)" : ""} until ${when(s.held.expiresAt)}` : "free"]),
        ]),
      );
    },
  },
  {
    path: ["dev", "release"],
    usage: "glow dev release <slot> [app]",
    summary: "Free a slot's lease (its holder, or a maintainer)",
    group: "Dev",
    audience: "operator",
    flags: ["app"],
    async run(c) {
      const slot = c.args.positionals[0];
      if (!slot || !DEV_SLOTS.includes(slot) || c.args.positionals.length > 2) throw usage("glow dev release <slot a-e> [app]");
      const { app } = await appOf(c, 1);
      const b = await c.api().ok("POST", `/apps/${app}/dev/slots/${slot}/release`, {});
      print(c, b, () => [b.released ? `Slot ${slot} is free.` : clean(b.message)]);
    },
  },
  {
    path: ["run"],
    usage: "glow run [app] [--wait] -- <command> [args...]",
    summary: "Run a one-off command in the serving image, as the App (maintainer in production)",
    group: "Run",
    audience: "developer",
    flags: ["app", "wait"],
    async run(c) {
      if (!c.args.rest?.length) throw usage("glow run [app] -- <command> [args...]  (the -- is required)");
      const { app } = await appOf(c, 0);
      return started(c, app, await c.api().ok("POST", `/apps/${app}/run`, { args: c.args.rest }));
    },
  },
  {
    path: ["run", "status"],
    usage: "glow run status [app] <run id> [--wait]",
    summary: "Whether a glow run finished",
    group: "Run",
    audience: "developer",
    flags: ["app", "wait"],
    async run(c) {
      if (c.args.rest) throw usage("glow run status [app] <run id>");
      const { app, rest } = await appOf(c, 1);
      if (rest.length !== 1) throw usage("glow run status [app] <run id>");
      const get = () => c.api().ok("GET", `/apps/${app}/runs/${encodeURIComponent(rest[0])}`);
      const b = await get();
      print(c, b, () => [`${clean(b.execution ?? "-")}: ${clean(b.state)}${b.error ? `: ${clean(b.error)}` : ""}${b.logUri ? `\nlogs: ${clean(b.logUri)}` : ""}`]);
      if (has(c.args, "wait") && b.state === "running") {
        return follow(c, `Run ${rest[0]}`, async () => {
          const r = await get();
          return { state: r.state, line: `${clean(r.execution)}: ${clean(r.state)}` };
        }, 5_000);
      }
      return b.state === "failed" ? 1 : 0;
    },
  },
  {
    path: ["jobs", "retry"],
    usage: "glow jobs retry [app] --id <job id> [--wait]",
    summary: "Give one failed background job another attempt, in the App's own processes (developer, production too)",
    group: "Run",
    audience: "developer",
    flags: ["app", "id", "wait"],
    async run(c) {
      const { app, rest } = await appOf(c, 0);
      const id = flag(c.args, "id");
      if (rest.length || !id) throw usage("glow jobs retry [app] --id <job id>  (one job; to retry a whole queue, use glow run with the Kit's own jobs retry --queue)");
      return kitWrite(c, app, "jobs/retry", id);
    },
  },
  {
    path: ["webhooks", "replay"],
    usage: "glow webhooks replay [app] <app:inbox id | webhook id> [--wait]",
    summary: "Replay one webhook delivery, named as the console shows it (app:inbox id) or by its X-Shopify-Webhook-Id (developer, production too)",
    group: "Run",
    audience: "developer",
    flags: ["app", "wait"],
    async run(c) {
      const say = "glow webhooks replay [app] <app:inbox id | webhook id>  (one delivery; for a bulk replay, use glow run with the Kit's own webhooks replay)";
      const p = c.args.positionals;
      const bound = p.length && /^([a-z][a-z0-9]{2,19}):[1-9][0-9]{0,17}$/.exec(p[p.length - 1]);
      if (bound) {
        if (p.length > 2) throw usage(say);
        notAKey(p.length === 2 ? p[0] : undefined, "an App id");
        const named = p.length === 2 ? p[0] : flag(c.args, "app");
        if (named && named !== bound[1]) throw usage(`${clean(p[p.length - 1])} is a delivery of ${bound[1]}, not of ${clean(named)}.`);
        return kitWrite(c, bound[1], "webhooks/replay", p[p.length - 1]);
      }
      const { app, rest } = await appOf(c, 1);
      if (rest.length !== 1) throw usage(say);
      return kitWrite(c, app, "webhooks/replay", rest[0]);
    },
  },
  {
    path: ["mcp"],
    usage: "glow mcp",
    summary: "An MCP server on stdio: read-only tools (status, logs, releases, previews, run status, env status, billing status) for a coding agent",
    group: "Observe",
    audience: "developer",
    flags: [],
    async run(c) {
      if (c.args.positionals.length || c.args.rest) throw usage("glow mcp takes no arguments; it speaks MCP on stdin and stdout.");
      if (!c.io.lines) throw new CliError("glow mcp needs stdin to read from.");
      await serveMcp(c, c.io.lines());
    },
  },
];
const TUNNEL_PROTOCOL = "glow-db.v1";
const SHELL_ID = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/;
const TICKET = /^[A-Za-z0-9_-]{43}$/;
const PG_NAME = /^[A-Za-z0-9_]{1,63}$/;
export const TUNNEL_UP_HIGH = 1 << 20;
export const TUNNEL_UP_LOW = 256 << 10;
export const TUNNEL_DOWN_MAX = 64 << 20;
export const TUNNEL_CLEAN_EXIT = 4001;
export const TUNNEL_EXIT_WAIT_MS = 1500;
export const TUNNEL_CLOSE_WAIT_MS = 1000;
async function openTunnel(c     , app        , shell                                , onExpired            , cleanExit                         = async () => false) {
  const url = `${c.base.replace(/^http/, "ws")}/cli/v1/apps/${app}/db/shell/${shell.id}/tunnel`;
  const live = new Set            ();
  const closing = new Set               ();
  let restartTold = false;
  let downTold = false;
  const server = net.createServer((sock) => {
    live.add(sock);
    const ws = new c.host.webSocket(url, [TUNNEL_PROTOCOL, shell.ticket]);
    ws.binaryType = "arraybuffer";
    const queued           = [];
    let queuedBytes = 0;
    let done = false;
    let polling                        = null;
    let wsClosed             ;
    const closedWs = new Promise      ((r) => (wsClosed = r));
    const waiting = () => (ws.bufferedAmount ?? 0) + queuedBytes;
    const poll = () => {
      polling = setTimeout(() => {
        polling = null;
        if (done) return;
        if (waiting() <= TUNNEL_UP_LOW) sock.resume();
        else poll();
      }, 10);
    };
    const up = () => {
      if (waiting() > TUNNEL_UP_HIGH && !sock.isPaused()) {
        sock.pause();
        if (!polling) poll();
      }
    };
    ws.onopen = () => {
      for (const b of queued.splice(0)) ws.send(b);
      queuedBytes = 0;
      up();
    };
    ws.onmessage = (e) => {
      if (done) return;
      sock.write(Buffer.from(e.data               ));
      if (sock.writableLength > TUNNEL_DOWN_MAX) {
        if (!downTold) {
          downTold = true;
          c.io.err(`glow: psql stopped reading while the database kept sending (over ${TUNNEL_DOWN_MAX >> 20} MiB waiting); that connection was cut.`);
        }
        done = true;
        sock.destroy();
        try {
          ws.close();
        } catch {
        }
      }
    };
    ws.onclose = (e) => {
      wsClosed();
      if (e.code === 4000) onExpired();
      if ((e.code === 1012 || (e.code === 1001 && e.reason === "server closing")) && !restartTold) {
        restartTold = true;
        c.io.err("glow: the Glow Platform API restarted; an interactive psql reconnects on its next query.");
      }
      sock.destroy();
    };
    ws.onerror = () => {
      wsClosed();
      sock.destroy();
    };
    sock.on("data", (d) => {
      if (ws.readyState === 1) ws.send(d);
      else if (ws.readyState === 0) {
        queued.push(d);
        queuedBytes += d.length;
      }
      up();
    });
    sock.on("close", () => {
      done = true;
      if (polling) clearTimeout(polling);
      live.delete(sock);
      let timer                            ;
      const waited = new Promise         ((r) => {
        timer = setTimeout(() => r(false), TUNNEL_EXIT_WAIT_MS);
      });
      const sent = Promise.race([cleanExit().catch(() => false), waited]).then(async (clean) => {
        clearTimeout(timer);
        try {
          if (clean) ws.close(TUNNEL_CLEAN_EXIT, "clean exit");
          else ws.close();
        } catch {
        }
        let bound                            ;
        await Promise.race([closedWs, new Promise      ((r) => (bound = setTimeout(r, TUNNEL_CLOSE_WAIT_MS)))]);
        clearTimeout(bound);
      });
      closing.add(sent);
      void sent.finally(() => closing.delete(sent));
    });
    sock.on("error", () => {});
  });
  await new Promise      ((resolve, reject) => {
    server.once("error", reject);
    server.listen(0, "127.0.0.1", () => resolve());
  });
  const port = (server.address()                   ).port;
  return {
    port,
    async stop() {
      for (const s of live) s.destroy();
      await new Promise      ((r) => setImmediate(r));
      await Promise.all([...closing]);
      await new Promise      ((r) => server.close(() => r()));
    },
  };
}
async function dbShell(c     )                         {
  const { app } = await appOf(c, 0);
  const api = c.api();
  const m = await api.ok("POST", `/apps/${app}/db/shell`, has(c.args, "rw") ? { write: true } : {});
  const expiresAt = Date.parse(m?.expiresAt);
  let closed = false;
  const closeShell = async () => {
    if (closed || !SHELL_ID.test(String(m?.id))) return;
    closed = true;
    try {
      const r = await api.call("POST", `/apps/${app}/db/shell/${m.id}/close`, {});
      if (r.status < 200 || r.status >= 300) throw refusal(r);
      if (r.body?.dropped === false) c.io.err(`glow: the login ${clean(m.user)} could not be dropped just now; the Platform retries, and it stops working at ${when(m.expiresAt)} regardless.`);
    } catch (error) {
      c.io.err(`glow: could not close the database shell (${clean((error         ).message)}); the login ${clean(m.user)} stops working at ${when(m.expiresAt)}.`);
    }
  };
  let expired = false;
  let stopSignals = () => {};
  let tunnel                                                = null;
  let psqlExit                         = null;
  try {
    if (!SHELL_ID.test(String(m?.id)) || !TICKET.test(String(m?.ticket)) || !PG_NAME.test(String(m?.user)) || !PG_NAME.test(String(m?.database)) || typeof m?.password !== "string" || !m.password || Number.isNaN(expiresAt)) {
      throw new CliError("The Glow Platform API's answer for the database shell is not what this glow expects; upgrade glow.");
    }
    tunnel = await openTunnel(
      c,
      app,
      m,
      () => {
        expired = true;
      },
      async () => (psqlExit ? (await psqlExit) === 0 : false),
    );
    const mode = m.group === "rw" ? "read-write" : "read-only";
    if (has(c.args, "print")) {
      const body = { host: "127.0.0.1", port: tunnel.port, database: m.database, user: m.user, password: m.password, sslmode: "require", group: m.group, expiresAt: m.expiresAt };
      print(c, body, () => [
        `host=127.0.0.1 port=${body.port} dbname=${m.database} user=${m.user} sslmode=require`,
        `password: ${m.password}`,
        `${mode}, until ${when(m.expiresAt)}. The tunnel is open while this command runs: Ctrl-C closes it and drops the login.`,
      ]);
      let stop = false;
      stopSignals = c.host.onSignal(() => {
        stop = true;
      });
      while (!stop && !expired && c.now() < expiresAt) await c.sleep(1000);
      return 0;
    }
    c.io.err(`glow: ${clean(m.database)} as ${clean(m.user)} (${mode}) until ${when(m.expiresAt)}; the login is dropped when you exit.`);
    const psql = c.env.GLOW_PSQL?.trim() || "psql";
    const child = c.host.spawn(psql, ["-h", "127.0.0.1", "-p", String(tunnel.port), "-U", m.user, "-d", m.database], {
      ...c.env,
      PGPASSWORD: m.password,
      PGSSLMODE: "require",
      PGCONNECT_TIMEOUT: "15",
      PGAPPNAME: "glow-db-shell",
    });
    stopSignals = c.host.onSignal((sig) => {
      if (sig !== "SIGINT") child.kill("SIGTERM");
    });
    const exited = new Promise        ((resolve, reject) => {
      child.on("error", (error) => {
        reject((error                         ).code === "ENOENT" ? new CliError(`psql was not found (${clean(psql)}). Install it (it comes with PostgreSQL's client tools), set GLOW_PSQL to its path, or use glow db shell --print to connect another way.`) : new CliError(`psql could not start: ${clean(error.message)}.`));
      });
      child.on("exit", (status, signal) => resolve(status ?? (signal ? 128 : 1)));
    });
    psqlExit = exited.catch(() => 1);
    const code = await exited;
    if (expired) c.io.err(`glow: the shell expired at ${when(m.expiresAt)}: run glow db shell again.`);
    return code;
  } finally {
    stopSignals();
    await tunnel?.stop();
    await closeShell();
  }
}
async function envChange(c     , app        , set                        , unset          )                         {
  const b = await c.api().ok("POST", `/apps/${app}/env`, { set, unset });
  print(c, b, () => configLines(b.config));
  if (has(c.args, "wait")) return followConfig(c, app, String(b.config.id));
  if (!c.json) c.io.err(`Follow it with: glow env status ${app} ${clean(b.config.id)} --wait`);
}
const MCP_PROTOCOLS = ["2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"];
const MCP_MAX_TEXT = 256 * 1024;
const MCP_ID = /^[A-Za-z0-9][A-Za-z0-9_.-]{0,99}$/;
const APP_PROP = "The App id. Optional when you have only one App (or GLOW_APP is set).";
export const MCP_TOOLS            = [
  { name: "status", path: ["status"], flags: {}, description: "What serves, the pin, the kill switch and recent releases for an App (glow status)." },
  {
    name: "logs",
    path: ["logs"],
    description: "The App's recent log lines from Cloud Logging (glow logs).",
    flags: { since: "How far back, such as 1h or 30m.", severity: "Minimum severity, such as warning.", source: "service, migrate or task.", revision: "Only this revision.", execution: "Only this task or job execution.", grep: "Only lines containing this text.", limit: "Most lines to return (a number)." },
  },
  { name: "releases", path: ["releases"], flags: { limit: "Most releases to return (a number)." }, description: "Recent releases and config releases (glow releases)." },
  { name: "previews", path: ["previews"], flags: {}, description: "The App's pull-request previews and their state; it does not open or share one (glow previews)." },
  { name: "run_status", path: ["run", "status"], flags: {}, id: "run", description: "Whether a one-off `glow run` finished (glow run status). It does not wait. isError is true for a failed run, even when the read succeeded." },
  { name: "env_status", path: ["env", "status"], flags: {}, id: "release", description: "Where a config release (env or secrets) is: names and state only, never values (glow env status). It does not wait. isError is true for a failed or refused release, even when the read succeeded." },
  { name: "billing_status", path: ["billing", "status"], flags: {}, description: "Plan, this month's webhook events and busy hours (Starter: this week's) against what the plan includes, the overage cap, and a pause and when it ends, if the signed-in person may read billing (glow billing status)." },
];
function mcpSchema(t         ) {
  const properties                          = { app: { type: "string", description: APP_PROP } };
  const required           = [];
  if (t.id) {
    properties[t.id] = { type: "string", description: `The ${t.id} id, as printed by the commands that create it.` };
    required.push(t.id);
  }
  for (const [k, d] of Object.entries(t.flags)) properties[k] = { type: k === "limit" ? "integer" : "string", description: d };
  return { type: "object", properties, required, additionalProperties: false };
}
function mcpArgv(t         , a                         )           {
  const known = new Set(["app", ...(t.id ? [t.id] : []), ...Object.keys(t.flags)]);
  for (const k of Object.keys(a)) if (!known.has(k)) throw usage(`${t.name} takes no argument "${clean(k)}".`);
  const argv = [...t.path];
  if (a.app !== undefined) {
    if (typeof a.app !== "string" || !APP_ARG.test(a.app)) throw usage("app must be an App id.");
    argv.push(`--app=${a.app}`);
  }
  if (t.id) {
    const v = a[t.id];
    if (typeof v !== "string" || !MCP_ID.test(v)) throw usage(`${t.id} is required: an id of letters, digits, dot, dash or underscore.`);
    argv.push(v);
  }
  for (const k of Object.keys(t.flags)) {
    const v = a[k];
    if (v === undefined) continue;
    if (k === "limit" ? !(typeof v === "number" && Number.isInteger(v) && v > 0) : typeof v !== "string") throw usage(`${k} must be ${k === "limit" ? "a positive integer" : "text"}.`);
    argv.push(`--${k}=${v}`);
  }
  return argv;
}
async function mcpCall(c     , t         , a                         )                                                                           {
  const out           = [];
  const err           = [];
  let code        ;
  try {
    const argv = mcpArgv(t, a);
    const found = findCommand(parseArgs(argv).positionals);
    if (!found || found.cmd.path.join(" ") !== t.path.join(" ")) throw usage("Tool arguments must not change the command path.");
    const sub     = { out: (l) => out.push(l), err: (l) => err.push(l), stdinIsTty: false, stdoutIsTty: false, readStdin: async () => Buffer.alloc(0), prompt: async () => "", openUrl: () => {} };
    code = await c.again([...argv, "--json", `--api=${c.base}`], sub);
  } catch (error) {
    err.push(error instanceof CliError ? error.message : `unexpected error: ${clean((error         )?.message)}`);
    code = 2;
  }
  const text = [...out, ...(code === 0 ? [] : err.map((l) => l.startsWith("glow: ") ? l : `glow: ${l}`))].join("\n") || (code === 0 ? "ok" : `glow exited ${code}`);
  if (text.length > MCP_MAX_TEXT) return { content: [{ type: "text", text: "glow: result exceeds 256K characters; narrow the query (for example, lower limit or shorten since)." }], isError: true };
  return { content: [{ type: "text", text }], isError: code !== 0 };
}
const MCP_MAX_LINE_BYTES = 64 * 1024;
const MCP_MAX_PENDING = 8;
export async function* mcpInputLines(input                       )                                {
  let parts           = [];
  let bytes = 0;
  let oversized = false;
  for await (const chunk of input) {
    let start = 0;
    while (start < chunk.length) {
      const newline = chunk.indexOf(10, start);
      const end = newline < 0 ? chunk.length : newline;
      const size = end - start;
      if (!oversized && bytes + size <= MCP_MAX_LINE_BYTES) {
        if (size) parts.push(chunk.subarray(start, end));
        bytes += size;
      } else {
        oversized = true;
        parts = [];
      }
      if (newline < 0) break;
      yield oversized ? null : Buffer.concat(parts, bytes).toString("utf8");
      parts = [];
      bytes = 0;
      oversized = false;
      start = newline + 1;
    }
  }
  if (oversized) yield null;
  else if (bytes) yield Buffer.concat(parts, bytes).toString("utf8");
}
async function serveMcp(c     , lines                              )                {
  const send = (m         ) => c.io.out(JSON.stringify(m).replace(/[\u2028\u2029]/g, (ch) => "\\u" + ch.charCodeAt(0).toString(16)));
  const reply = (id         , result         ) => send({ jsonrpc: "2.0", id, result });
  const fail = (id         , code        , message        ) => send({ jsonrpc: "2.0", id, error: { code, message } });
  const pending = new Set               ();
  let state                                   = "new";
  const validId = (id         ) => typeof id === "string" || (typeof id === "number" && Number.isInteger(id));
  const handle = (line        )       => {
    let m     ;
    try {
      m = JSON.parse(line);
    } catch {
      return fail(null, -32700, "Parse error: a message is one line of JSON.");
    }
    const object = m && typeof m === "object" && !Array.isArray(m);
    if (!object || m.jsonrpc !== "2.0" || typeof m.method !== "string") return fail(object && validId(m.id) ? m.id : null, -32600, "Invalid Request: expected a JSON-RPC 2.0 request object.");
    if (Object.hasOwn(m, "id") && !validId(m.id)) return fail(null, -32600, "Invalid Request: id must be a string or integer.");
    if (!Object.hasOwn(m, "id")) {
      if (m.method === "notifications/initialized" && state === "initializing") state = "ready";
      return;
    }
    if (m.method.startsWith("tools/") && state !== "ready") return fail(m.id, -32002, "Server not initialized: send initialize, then notifications/initialized.");
    try {
      switch (m.method) {
        case "initialize": {
          if (state !== "new") return fail(m.id, -32600, "Already initialized.");
          state = "initializing";
          const asked = m.params?.protocolVersion;
          return reply(m.id, { protocolVersion: MCP_PROTOCOLS.includes(asked) ? asked : MCP_PROTOCOLS[0], capabilities: { tools: {} }, serverInfo: { name: "glow", version: VERSION } });
        }
        case "ping":
          return reply(m.id, {});
        case "tools/list":
          return reply(m.id, { tools: MCP_TOOLS.map((t) => ({ name: t.name, description: t.description, inputSchema: mcpSchema(t), annotations: { readOnlyHint: true, destructiveHint: false, idempotentHint: true, openWorldHint: false } })) });
        case "tools/call": {
          const t = typeof m.params?.name === "string" ? MCP_TOOLS.find((x) => x.name === m.params.name) : undefined;
          if (!t) return fail(m.id, -32602, `Unknown tool: ${clean(m.params?.name)}.`);
          const a = m.params.arguments ?? {};
          if (typeof a !== "object" || Array.isArray(a)) return fail(m.id, -32602, "arguments must be an object.");
          if (pending.size >= MCP_MAX_PENDING) return fail(m.id, -32000, "Server busy: at most eight tool calls may run at once; retry after a response.");
          const p = mcpCall(c, t, a).then(result => reply(m.id, result)).catch(() => {
            fail(m.id, -32603, "Internal error.");
          }).finally(() => pending.delete(p));
          pending.add(p);
          return;
        }
        default:
          return fail(m.id, -32601, `Method not found: ${clean(m.method)}.`);
      }
    } catch (error) {
      c.io.err(`glow mcp: ${clean((error         )?.stack ?? error)}`);
      return fail(m.id, -32603, "Internal error.");
    }
  };
  for await (const line of lines) {
    if (line === null || Buffer.byteLength(line, "utf8") > MCP_MAX_LINE_BYTES) {
      fail(null, -32600, "Invalid Request: message exceeds 64 KiB.");
      continue;
    }
    if (!line.trim()) continue;
    handle(line);
  }
  await Promise.all(pending);
}
const GLOBAL_FLAGS = ["api", "json", "help", "version"];
const GROUPS = ["Session", "Observe", "Configure", "Release", "Data", "Environments", "Dev", "Run", "Billing"];
export const operatorMode = (args      , env                   )          => has(args, "operator") || env.GLOW_OPERATOR === "1";
export function help(operator = false)           {
  const out = [`glow ${VERSION}: the Glow Platform's command line. It talks only to the Glow Platform API (--api or GLOW_API; default ${DEFAULT_API}).`, ""];
  const list = (cmds           ) => cmds.flatMap((cmd) => [`  ${cmd.usage}`, `      ${cmd.summary}`]);
  for (const g of GROUPS) {
    const cmds = COMMANDS.filter((x) => x.group === g && x.audience === "developer");
    if (cmds.length) out.push(`${g}:`, ...list(cmds), "");
  }
  if (operator) {
    const cmds = GROUPS.flatMap((g) => COMMANDS.filter((x) => x.group === g && x.audience === "operator"));
    out.push("Operator commands (Platform operators and the Platform's own setup; glow help without --operator or GLOW_OPERATOR=1 leaves them out):", ...list(cmds), "");
  }
  out.push(
    "[app] is an App id; without it, --app, then GLOW_APP, then your only App.",
    "Every command takes --json. GLOW_TOKEN (from glow tokens create) wins over the stored session.",
    "Your session is kept in <config dir>/credentials.json at mode 0600; the config dir is $GLOW_CONFIG_DIR, else $XDG_CONFIG_HOME/glow, else ~/.config/glow.",
  );
  return out;
}
export function findCommand(positionals          )                                          {
  let best                 = null;
  for (const cmd of COMMANDS) {
    if (cmd.path.every((p, i) => positionals[i] === p) && (!best || cmd.path.length > best.path.length)) best = cmd;
  }
  return best ? { cmd: best, rest: positionals.slice(best.path.length) } : null;
}
export async function main(argv          , deps          )                  {
  const { env, io } = deps;
  try {
    const args = parseArgs(argv);
    const valued = (names          ) => {
      const k = args.valued.find((v) => names.includes(v));
      if (k) throw usage(`--${k} takes no value.`);
    };
    valued(GLOBAL_FLAGS);
    if (has(args, "version")) {
      io.out(VERSION);
      return 0;
    }
    const operator = operatorMode(args, env);
    const shown = (cmd                     ) => (cmd && (cmd.audience === "developer" || operator) ? cmd : null);
    if (!args.positionals.length || args.positionals[0] === "help") {
      valued(["operator"]);
      const topic = args.positionals[0] === "help" ? shown(findCommand(args.positionals.slice(1))?.cmd) : null;
      for (const l of topic ? [topic.usage, `  ${topic.summary}`] : help(operator)) io.out(l);
      return args.positionals.length || has(args, "help") ? 0 : 2;
    }
    const found = findCommand(args.positionals);
    if (!found) throw usage(`Unknown command: glow ${clean(args.positionals[0])}. glow help lists them.`);
    const { cmd } = found;
    if (has(args, "help")) {
      for (const l of shown(cmd) ? [cmd.usage, `  ${cmd.summary}`] : help(false)) io.out(l);
      return 0;
    }
    for (const k of args.flags.keys()) {
      if (!GLOBAL_FLAGS.includes(k) && !cmd.flags.includes(k)) throw usage(`glow ${cmd.path.join(" ")} does not take --${k}. Usage: ${cmd.usage}`);
    }
    valued(cmd.flags);
    if (args.rest && cmd.path[0] !== "run" && !(cmd.path[0] === "dev" && cmd.path.length === 1)) throw usage(`glow ${cmd.path.join(" ")} takes nothing after --.`);
    const base = apiBase(flag(args, "api") ?? env.GLOW_API ?? DEFAULT_API);
    const dir = configDir(env);
    const sleep = deps.sleep ?? ((ms        ) => new Promise      ((r) => setTimeout(r, ms)));
    const now = deps.now ?? Date.now;
    const held                                         = {};
    const others                          = [];
    const ctx      = {
      args: { ...args, positionals: found.rest },
      env,
      io,
      base,
      dir,
      json: has(args, "json"),
      sleep,
      now,
      host: {
        webSocket: deps.host?.webSocket ?? globalThis.WebSocket,
        spawn: deps.host?.spawn ?? ((cmd, args, env) => spawn(cmd, args, { stdio: "inherit", env })),
        onSignal:
          deps.host?.onSignal ??
          ((fn) => {
            const sigs = ["SIGINT", "SIGTERM", "SIGHUP"]         ;
            const hs = sigs.map((sig) => {
              const h = () => fn(sig);
              process.on(sig, h);
              return [sig, h]         ;
            });
            return () => hs.forEach(([sig, h]) => process.off(sig, h));
          }),
      },
      dev: deps.dev ?? processDevDeps(),
      again: (argv, sub) => main(argv, { ...deps, io: sub, errorStacks: false }),
      anon: () => new Api(base, null, deps.fetch, ctx.now),
      apiAt(other) {
        if (other === base) return ctx.api();
        if (env.GLOW_TOKEN?.trim()) return null;
        const s = withSlide(dir, other, readCredentials(dir, io.err)[other] ?? null);
        if (!s) return null;
        const api = new Api(other, s.token, deps.fetch, ctx.now);
        others.push([other, s, api]);
        return api;
      },
      api() {
        const t = env.GLOW_TOKEN?.trim();
        if (t) {
          if (!/^glowt_[A-Za-z0-9_-]{43}$/.test(t)) throw new CliError("GLOW_TOKEN is set but is not a glow token (glowt_…); unset it or create one with glow tokens create.");
          return new Api(base, t, deps.fetch, ctx.now);
        }
        held.session ??= storedFor(ctx);
        if (!held.session) throw new CliError(`Not signed in to ${base}: run glow login (or set GLOW_TOKEN).`);
        return (held.api ??= new Api(base, held.session.token, deps.fetch, ctx.now));
      },
    };
    const code = (await cmd.run(ctx)) ?? 0;
    let s = held.session;
    if (s && !env.GLOW_TOKEN && held.api?.session) s = slid(dir, base, s, held.api.session, io.err);
    for (const [b, o, api] of others) if (api.session) slid(dir, b, o, api.session, io.err);
    if (s && !env.GLOW_TOKEN && Date.parse(s.expiresAt) - now() < WARN_EXPIRY_MS) {
      io.err(
        s.endsBy && Date.parse(s.expiresAt) >= Date.parse(s.endsBy)
          ? `glow: this session reaches its 90-day limit ${when(s.expiresAt)}; run glow login for a new one.`
          : `glow: this session ends ${when(s.expiresAt)}; run glow login for a new one.`,
      );
    }
    return code;
  } catch (error) {
    if (error instanceof CliError) {
      io.err(`glow: ${error.message}`);
      return error.code;
    }
    io.err(`glow: unexpected error: ${clean(deps.errorStacks === false ? (error         )?.message ?? error : (error         )?.stack ?? error)}`);
    return 1;
  }
}
function processIo()     {
  return {
    out: (l) => process.stdout.write(`${l}\n`),
    err: (l) => process.stderr.write(`${l}\n`),
    stdinIsTty: Boolean(process.stdin.isTTY),
    stdoutIsTty: Boolean(process.stdout.isTTY),
    async readStdin() {
      const chunks           = [];
      let n = 0;
      for await (const c of process.stdin) {
        n += c.length;
        if (n > SECRET_MAX_BYTES + 2) throw usage(`The value is over ${SECRET_MAX_BYTES / 1024} KiB, Secret Manager's limit.`);
        chunks.push(c);
      }
      return Buffer.concat(chunks);
    },
    prompt(question) {
      return new Promise((resolve, reject) => {
        const stdin = process.stdin;
        process.stderr.write(question);
        stdin.setRawMode(true);
        stdin.resume();
        let v = "";
        const done = (err        ) => {
          stdin.setRawMode(false);
          stdin.pause();
          stdin.off("data", onData);
          process.stderr.write("\n");
          if (err) reject(err);
          else resolve(v);
        };
        const onData = (d        ) => {
          for (const ch of d.toString("utf8")) {
            if (ch === "\r" || ch === "\n") return done();
            if (ch === "\u0003") return done(new CliError("Cancelled.", 130));
            if (ch === "\u007f" || ch === "\b") v = v.slice(0, -1);
            else v += ch;
          }
        };
        stdin.on("data", onData);
      });
    },
    async ask(question) {
      const rl = createInterface({ input: process.stdin, output: process.stderr, terminal: true });
      try {
        return await new Promise        ((resolve, reject) => {
          rl.once("SIGINT", () => reject(new CliError("Cancelled.", 130)));
          rl.question(question, resolve);
        });
      } finally {
        rl.close();
      }
    },
    lines: () => mcpInputLines(process.stdin),
    openUrl(url) {
      const [cmd, args] = process.platform === "darwin" ? ["open", [url]] : process.platform === "win32" ? ["explorer.exe", [url]] : ["xdg-open", [url]];
      try {
        spawn(cmd, args            , { stdio: "ignore", detached: true }).on("error", () => {}).unref();
      } catch {
      }
    },
  };
}
function invokedDirectly()          {
  try {
    return Boolean(process.argv[1]) && import.meta.url === pathToFileURL(realpathSync(process.argv[1])).href;
  } catch {
    return false;
  }
}
if (invokedDirectly()) {
  process.stdout.on("error", (error                       ) => {
    if (error.code === "EPIPE") process.exit(0);
    throw error;
  });
  const dev = processDevDeps();
  main(process.argv.slice(2), { env: process.env, io: processIo(), dev }).then((code) => {
    process.exitCode = code;
    if (dev.forceExit) process.exit(code);
  });
}
