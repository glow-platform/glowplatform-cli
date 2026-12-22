#!/usr/bin/env node
import { chmodSync, closeSync, copyFileSync, existsSync, fsyncSync, lstatSync, mkdirSync, openSync, readdirSync, readFileSync, readSync, realpathSync, renameSync, rmdirSync, rmSync, statSync, watch, writeFileSync, writeSync } from "node:fs";
import { createHash, createHmac, randomBytes, timingSafeEqual } from "node:crypto";
import { homedir, hostname, userInfo } from "node:os";
import { createInterface } from "node:readline";
import { isatty } from "node:tty";
import { dirname, isAbsolute, join } from "node:path";
import { spawn } from "node:child_process";
import net from "node:net";
import { fileURLToPath, pathToFileURL } from "node:url";
export const VERSION = "0.5.2";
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
function stopLines(b     )           {
  const s = b.appStop;
  const h = b.appHold;
  const m = b.moveHold;
  const move = m?.held ? [`  Schedules held since ${m.heldAt ? when(m.heldAt) : "an unrecorded time"} by a Move`]
    : m?.held === null ? ["  Move schedule hold unknown"] : [];
  if (s?.stopped === null || h?.held === null) return [...move, "  stop/hold: unknown, the kill switch could not be read"];
  return [
    ...move,
    ...(s?.stopped ? [`  stopped:   since ${s.at ? when(s.at) : "an unrecorded time"}: ${s.reason ? clean(s.reason) : "no reason recorded"}; it is closed until its kill switch resumes it`] : []),
    ...(h?.held ? [`  held:      since ${h.heldAt ? when(h.heldAt) : "an unrecorded time"}: ${h.reason ? clean(h.reason) : "no reason recorded"}; its jobs and pools sleep, its traffic is on, and glow unlock wakes it`] : []),
  ];
}
function shopifyUnfinished(r     )                {
  const s = r?.shopify;
  if (!s || s.finished !== false || r.state === "running" || r.state === "pending") return null;
  const why = s.state === "failed" ? `failed${s.code ? ` (${clean(s.code)})` : ""}` : clean(s.state);
  return `SHOPIFY NOT RELEASED: ${why}${s.reason ? `: ${clean(s.reason).replace(/\s+/g, " ").trim()}` : ""}`;
}
function lockLine(b     , app        )                {
  const l = b.lock ?? b.pin;
  if (!l) return null;
  const on = l.revision ? ` ${l.reason ? "on" : "to"} ${clean(l.revision)}` : "";
  const needs = l.requires === "maintainer" ? " (needs a maintainer)" : "";
  return `${l.reason ? "locked" : "pinned"}${on} by ${clean(l.by)} at ${when(l.at)}${l.reason ? `: "${clean(l.reason)}"` : ""}; releases wait for ${clean(b.lock?.unlock ?? `glow unpin ${app}`)}${needs}`;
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
export const PLATFORM_TERMS = Object.freeze({ version: "2026-12-21", url: "https://glowplatform.app/terms" });
const BOOLEAN = new Set(["agent", "agree-terms", "confirm-addon", "yes", "once", "json", "wait", "print", "editor", "help", "version", "operator", "shopify", "rw", "accept-webhook-loss", "offline", "no-migrate", "no-shopify", "invite", "new-client", "restore", "revoke", "clients-own", "agency", "pre", "post", "app-deleted", "no-app", "no-store", "files", "now", "external", "card", "list", "dry-run", "full", "unused", "with-extras", "client-asked", "restart", "proven", "retry", "clear", "hold", "i-have-repointed", "over-limits", "no-wait", "report", "client-agreed", "own-dev-app", "not-needed", "needed", "rollback-target", "customer-data-requested", "plan-only"]);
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
async function moveDevNote(c     , v     )                                                 {
  const n = v?.devNote;
  if (!n || typeof n.app !== "string" || !APP_ARG.test(n.app) || typeof n.text !== "string") return { written: false, lines: [] };
  let base                = null;
  try {
    base = apiBase(String(v.devApi));
  } catch {}
  const manual = `glow app note ${n.app} "${clean(n.text).replaceAll('"', "'")}"${base ? ` --api ${base}` : ""}`;
  const api = base ? c.apiAt(base) : null;
  if (!api) return { written: false, lines: [`Write the Dev App's note on the dev Platform: ${manual}`] };
  try {
    const got = await api.ok("GET", `/apps/${n.app}/note`);
    if (got?.note) return { written: false, lines: [`${n.app} has a note already, kept as it is.`] };
    await api.ok("POST", `/apps/${n.app}/note`, { note: n.text });
    return { written: true, lines: [`Wrote ${n.app}'s note on the dev Platform.`] };
  } catch (error) {
    return { written: false, lines: [`The Dev App's note was not written (${clean((error         ).message)}). Write it: ${manual}`] };
  }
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
const INVENTORY_FORMAT = "glow-kit.inventory/v1";
function noValuesGiven(c     )       {
  for (const p of c.args.positionals) {
    notAKey(p, "a setting's name");
    if (p.includes("="))
      throw usage("A value is never given on the command line: it stays in your shell's history and in any agent's transcript. Type it at glow migrate settings enter's hidden prompt, and change it where it came from if it was a secret.");
    if (!APP_ARG.test(p) && !/^[A-Za-z_][A-Za-z0-9_]{0,99}$/.test(p))
      throw usage("Give an App and setting NAMEs only. A value is never given on the command line: type it at glow migrate settings enter's hidden prompt.");
  }
}
function readInventory(file        )                                                                                                                           {
  let bytes        ;
  try {
    bytes = readFileSync(file);
  } catch (error) {
    throw new CliError(`Cannot read ${clean(file)}: ${clean((error                         ).code ?? (error         ).message)}.`);
  }
  let inv     ;
  try {
    inv = JSON.parse(bytes.toString("utf8"));
  } catch {
    throw usage(`${clean(file)} is not JSON. Name the inventory.json the Kit's assess wrote in the App's checkout.`);
  }
  if (inv?.format !== INVENTORY_FORMAT || !Array.isArray(inv.env))
    throw usage(`${clean(file)} is not a ${INVENTORY_FORMAT} inventory. Run the Kit's assess in the App's checkout, then name the inventory.json it wrote.`);
  const entries = inv.env.map((e     ) => ({
    name: e?.name,
    kind: e?.kind,
    where: Array.isArray(e?.where) ? e.where : [],
    readBy: (Array.isArray(e?.readBy) ? e.readBy : []).map((r     ) => ({ file: r?.file, line: r?.line })),
  }));
  return { entries, digest: `sha256:${createHash("sha256").update(bytes).digest("hex")}` };
}
function settingsEnv(c     , both         )                          {
  const env = flag(c.args, "env") ?? (both ? "both" : "prod");
  if (env !== "prod" && env !== "dev" && !(both && env === "both")) throw usage(`--env is prod${both ? ", dev or both (the default)" : " (the default) or dev"}.`);
  return env;
}
async function settingsApi(c     , b     , env                , app        )                                      {
  if (env === "prod" || typeof b.devApi !== "string") return { api: c.api(), base: c.base };
  let base        ;
  try {
    base = apiBase(b.devApi);
  } catch {
    throw new CliError(`The Platform named no usable API for the Dev App ${app}.`);
  }
  const api = c.apiAt(base);
  if (!api) throw new CliError(`${app} is on ${base}: sign in there first (glow login --api ${base}), then run this again. Nothing was entered.`);
  return { api, base };
}
async function devNamesOf(c     , b     )                                                                                          {
  const dev = b.apps.dev          ;
  let at                            ;
  try {
    at = await settingsApi(c, b, "dev", dev);
  } catch (error) {
    if (!(error instanceof CliError)) throw error;
    c.io.err(`glow: the Dev App's names were not read: ${error.message.replace(/ Nothing was entered\.$/, "")}`);
    return null;
  }
  try {
    const n = await at.api.ok("GET", `/apps/${dev}/migrate/settings/names`);
    return { names: { set: n.set, releasing: n.releasing, provisioned: n.provisioned } };
  } catch (error) {
    if (!(error instanceof CliError)) throw error;
    c.io.err(`glow: ${at.base} did not give the Dev App ${dev}'s names (${error.message}); its column shows the last ones read.`);
    return null;
  }
}
function enterable(b     , named          )        {
  const all        = [...(b.groups?.secret ?? []), ...(b.groups?.setting ?? [])].filter((v) => !v.rename && v.required !== false);
  for (const n of named) {
    if (!/^[A-Z_][A-Z0-9_]{0,99}$/.test(n)) throw usage(`${clean(n)} is not a setting's name (A-Z, 0-9, _).`);
    const other = [...(b.groups?.platform ?? []), ...(b.groups?.source ?? [])].find((v     ) => v.name === n);
    if (other) throw usage(`${n} is ${other.group === "source" ? `Gadget's own: ${clean(other.replacement)}` : `set by ${clean(other.by)}`}. Nobody enters it.`);
    if (!all.some((v) => v.name === n)) throw usage(`${n} is not a setting or secret the Move still needs (glow migrate settings ${clean(b.move)} lists them).`);
  }
  return named.length ? all.filter((v) => named.includes(v.name)) : all;
}
const SETTINGS_HEADINGS                         = {
  platform: "Set by the Platform or the Kit (nobody enters these):",
  secret: "Secrets a person must enter (glow migrate settings enter, or an Invitation page):",
  setting: "Plain settings a person must supply (glow migrate settings enter, or an Invitation page):",
  source: "Gadget's own, and what replaces each:",
};
function settingsLines(b     )           {
  const prod = b.apps?.prod ? clean(b.apps.prod) : "(no production App yet)";
  const dev = b.apps?.dev ? clean(b.apps.dev) : "(no Dev App yet)";
  const out = [
    `Move ${clean(b.move)}: the names its App reads, on ${prod} (production) and ${dev} (dev).`,
    b.list ? `List uploaded by ${clean(b.list.by)} ${when(b.list.at)}: ${clean(String(b.list.names))} names${b.list.digest ? ` (${clean(b.list.digest)})` : ""}.` : "No list is uploaded yet.",
  ];
  if (b.apps?.dev) out.push(b.dev?.seenAt ? `The Dev App's names were read ${when(b.dev.seenAt)}.` : "The Dev App's names have not been read yet.");
  for (const g of ["platform", "secret", "setting", "source"]) {
    const rows        = Array.isArray(b.groups?.[g]) ? b.groups[g] : [];
    if (!rows.length) continue;
    out.push("", SETTINGS_HEADINGS[g]);
    out.push(
      ...table([
        ["NAME", "PROD", "DEV", g === "platform" ? "SET BY" : g === "source" ? "REPLACED BY" : "NOTE"],
        ...rows.map((v) => [
          clean(v.name),
          clean(v.prod),
          clean(v.dev),
          clean(
            v.mark?.mark === "not-needed"
              ? `not needed: ${v.mark.reason} (${v.mark.by})`
              : v.rename ?? v.remedy?.prod ?? v.remedy?.dev ?? v.by ?? v.replacement ?? (v.where?.length ? `read in ${v.where.join(", ")}` : "-"),
          ),
        ]),
      ]),
    );
  }
  out.push("", b.next ? `Next: ${clean(b.next.line)}` : "Every name the App reads has a value on both Apps, or is marked not needed.");
  return out;
}
function settingsStop(c     , b     )         {
  if (!b.next) return 0;
  c.io.err(`glow: waiting on ${clean(b.next.who)}: ${clean(b.next.command)}`);
  return 6;
}
function noteLine(note     )         {
  const text = clean(note?.text);
  if (!text) return "-";
  const line = [...text.split("\n", 1)[0]];
  return line.length > 100 ? `${line.slice(0, 99).join("").trimEnd()}…` : `${line.join("")}${text.includes("\n") ? " …" : ""}`;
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
const MIGRATE_RUN_KINDS = ["types", "count", "export", "compare", "handover"]         ;
const MIGRATE_RUN_ID = /^mr-[0-9a-f]{12}$/;
const MIGRATE_RUN_POLL_MS = 15_000;
const MIGRATE_RUN_EXIT                         = { complete: 0, "incomplete-rerun": 4, refused: 3, failed: 1, "redactions-waiting": 6, conflicts: 6, unknown: 6, stopped: 6 };
function migrateRunLines(r     )           {
  const move = r.move ? (r.move.record ? `Record it on the Move: ${clean(r.move.record)}` : `On the Move ${clean(r.move.name)}: ${clean(r.move.step)} ${clean(r.move.state)}`) : null;
  return [
    `${clean(r.id)}: ${clean(r.kind)} on ${clean(r.gadgetApp)} (${clean(r.gadgetEnv)}${r.production ? ", production" : ""}): ${clean(r.state)}${r.alert ? " (alert)" : ""}`,
    ...(r.line ? [`  ${clean(r.line)}`] : []),
    ...(Array.isArray(r.decide) ? r.decide.map((d         ) => `    ${clean(d)}`) : []),
    `  started ${when(r.startedAt)} by ${clean(r.startedBy)}${r.finishedAt ? `, ended ${when(r.finishedAt)}` : ""}${r.exitCode !== null && r.exitCode !== undefined ? `, exit ${clean(r.exitCode)}` : ""}`,
    ...(r.report ? [`  report: ${r.report.deleted ? "deleted by the finish step" : `${clean(r.report.where)}${r.report.digest ? ` (${clean(r.report.digest)})` : ""}`}`] : []),
    ...(move ? [`  ${move}`] : []),
    ...(r.next ? [`Next: ${clean(r.next)}`] : []),
  ];
}
function stopped(c     , b     )         {
  print(c, b, () => [
    `Stopped: ${clean(b.message)}`,
    `Waiting on: ${clean(b.waitingOn?.who)}`,
    ...(b.waitingOn?.command ? [`  ${clean(b.waitingOn.command)}`] : []),
    ...(b.waitingOn?.page ? [`  ${clean(b.waitingOn.page)}`] : []),
    "Nothing was made or run.",
  ]);
  return 6;
}
const CUTOVER_USAGE =
  "glow migrate cutover <move> [--dir <checkout>] [--types <file>] --planned <file> [--source-plan <file>] [--subscriptions <script>] [--api-version <YYYY-MM>] [--plan-only] [--json]";
const CUTOVER_SUBSCRIPTIONS = "scripts/ensureShopSubscriptions.ts";
const CUTOVER_SCRIPT = /^(?!\/)(?!.*\.\.)[A-Za-z0-9_./-]{1,200}\.(?:ts|js|mjs)$/;
const CUTOVER_STEPS = ["source-quiet", "final-export", "redactions", "hold-lifted", "deploy-token", "repoint", "handover", "subscriptions", "catch-up", "schedules", "monitoring", "post-check"]         ;
const CUTOVER_RELEASE_POLL_MS = 30_000;
const CUTOVER_RELEASE_MAX_MS = 60 * 60_000;
const CUTOVER_BUSY_POLL_MS = 60_000;
const CUTOVER_BUSY_TRIES = 15;
const CUTOVER_RERUNS = 3;
const CUTOVER_WORKER_WAIT_MS = 15 * 60_000;
function plannedConfig(file        )                          {
  let v     ;
  try {
    v = JSON.parse(readFileSync(file, "utf8"));
  } catch {
    throw usage(`--planned ${file}: not a readable JSON file. Write it with: shopify app info --json > ${file}`);
  }
  if (v && typeof v === "object" && !Array.isArray(v) && v.configuration && typeof v.configuration === "object") v = v.configuration;
  if (!v || typeof v !== "object" || Array.isArray(v)) throw usage(`--planned ${file}: not a config object. Write it with: shopify app info --json > ${file}`);
  return v;
}
function webhookApiVersion(planned                                )                     {
  const v = (planned       )?.webhooks?.api_version;
  return typeof v === "string" && /^\d{4}-\d{2}$/.test(v) ? v : undefined;
}
export function webhookTopic(planned                                , app        )                     {
  const subs = (planned       )?.webhooks?.subscriptions;
  if (!Array.isArray(subs)) return undefined;
  for (const sub of subs) {
    if (!Array.isArray(sub?.compliance_topics) || !sub.compliance_topics.includes("customers/redact")) continue;
    const m = typeof sub.uri === "string" ? /^pubsub:\/\/[a-z][a-z0-9-]{4,28}[a-z0-9]:([a-z][a-z0-9]{2,19}-shopify-[a-z0-9]{8,32})$/.exec(sub.uri) : null;
    if (m && m[1].startsWith(`${app}-shopify-`)) return m[1];
  }
  return undefined;
}
export function laterExport(runs         , after                                       )             {
  const since = Date.parse(String(after.startedAt ?? ""));
  if (!Array.isArray(runs) || !Number.isFinite(since)) return null;
  const later = runs.filter((x) => x?.kind === "export" && x.id !== after.id && x.state !== "stopped" && Date.parse(String(x.startedAt ?? "")) > since);
  later.sort((a, b) => Date.parse(String(b.startedAt)) - Date.parse(String(a.startedAt)));
  return later[0] ?? null;
}
function cutoverLines(st     )           {
  const steps        = Array.isArray(st.steps) ? st.steps : [];
  return [
    clean(st.line),
    ...(st.go
      ? [
          `The go: ${clean(st.go.by)} at ${when(st.go.at)}, for ${clean(String(st.go.sha ?? "-").slice(0, 12))}.`,
          ...table([["STEP", "WHO", "STATE", "AT", "REF"], ...steps.map((s) => [clean(s.step), s.who === "owner" ? "owner" : "sitting", clean(s.state), s.at ? when(s.at) : "-", clean(s.ref ?? "-")])]),
        ]
      : []),
  ];
}
async function cutoverPlan(c     , move        , st     , o                                                                                 )                         {
  const dir = flag(c.args, "dir") ?? process.cwd();
  const at = (f        ) => (isAbsolute(f) ? f : join(dir, f));
  const typesFile = flag(c.args, "types") ?? REHEARSE_TYPES.find((f) => existsSync(join(dir, f)));
  const bytes = typesFile ? readText(at(typesFile)) : null;
  const types = bytes === null ? null : `sha256:${createHash("sha256").update(bytes).digest("hex")}`;
  let sourcePlan          = null;
  const sp = flag(c.args, "source-plan");
  if (sp !== undefined) {
    try {
      sourcePlan = JSON.parse(readFileSync(sp, "utf8"));
    } catch {
      throw usage(`--source-plan ${sp}: not a readable JSON file (the Source's QuietAndForward plan).`);
    }
  }
  const body = { types, sourcePlan, encryptedColumns: encryptedColumnsIn(dir), ...(o.sub ? { subscriptions: o.sub } : {}) };
  const b = await c.api().ok("POST", `/moves/${move}/cutover/plan`, body);
  const plan = b.plan ?? {};
  const checks        = Array.isArray(plan.checks) ? [...plan.checks] : [];
  if (!o.planned) checks.push({ name: "planned", ok: false, line: "No planned config was given: the post-switch check compares the live Shopify app against it.", who: "the operator", command: `shopify app info --json > planned.json, then --planned planned.json` });
  if (!typesFile || bytes === null) checks.push({ name: "types", ok: false, line: `No type snapshot found in ${dir} (looked for ${REHEARSE_TYPES.join(", ")}).`, who: "the operator", command: `glow migrate cutover ${move} --dir <the App's checkout>` });
  const git = async (...args          ) => (await autoExec(c, "git", ["-C", dir, ...args], dir)).out.join("\n").trim();
  const [head, edited] = [await git("rev-parse", "HEAD"), await git("status", "--porcelain", "--", ENCRYPTED_COLUMNS)];
  if (plan.release?.sha && /^[0-9a-f]{40}$/.test(head) && (head !== plan.release.sha || edited))
    checks.push({ name: "checkout", ok: false, line: head !== plan.release.sha ? `${dir} is at ${head.slice(0, 12)}, and the plan releases ${clean(plan.release.sha).slice(0, 12)}: what was read from it may not be what goes live.` : `${ENCRYPTED_COLUMNS} in ${dir} has changes that are not committed, so the release does not have them.`, who: "the operator", command: head !== plan.release.sha ? `git -C ${dir} fetch origin && git -C ${dir} switch --detach ${clean(plan.release.sha)}` : `git -C ${dir} status` });
  const ready = plan.ready === true && checks.every((x) => x.ok);
  const lines = [
    `Cutover of ${clean(move)}${plan.app ? ` (production App ${clean(plan.app)})` : ""}: the plan. Nothing has changed, and nothing reaches Shopify, before the go.`,
    "Checks:",
    ...checks.map((x) => `  ${x.ok ? "ok  " : "NOT "} ${clean(x.name).padEnd(11)} ${clean(x.line)}${x.ok ? "" : `${x.who ? `\n         Who: ${clean(x.who)}` : ""}${x.command ? `\n         ${clean(x.command)}` : ""}`}`),
    "In the Partner Dashboard, a person checks (the Platform cannot read these):",
    ...(plan.partner ?? []).map((p         ) => `  - ${clean(p)}`),
    `The Source's schedules-off change (${plan.source?.from === "plan-file" ? "from the QuietAndForward plan given" : "plain instructions"}):`,
    ...(plan.source?.lines ?? []).map((l         ) => `  - ${clean(l)}`),
    "After the go, in order (each recorded on the Move before the next):",
    ...(plan.changes ?? []).map((x     , i        ) => `  ${String(i + 1).padStart(2)}. ${clean(x.step).padEnd(13)} ${x.who === "owner" ? "[owner] " : ""}${clean(x.line)}`),
    "The undo:",
    ...(plan.undo ?? []).map((u         ) => `  - ${clean(u)}`),
    clean(plan.files),
    `Plan ${clean(plan.digest)}.`,
  ];
  const out = { move, ready, plan: { ...plan, checks }, state: st };
  print(c, out, () => lines);
  if (!ready) {
    if (!c.json) c.io.err("Not ready: nothing was changed. Each NOT line above says who acts; run this again once they have.");
    return 6;
  }
  const owner = `The go is the Platform owner's alone: they run glow migrate cutover ${move} in a terminal, signed in as themselves, read this plan and type the go there.`;
  if (has(c.args, "plan-only")) {
    if (!c.json) c.io.err(`Ready. ${owner}`);
    return 6;
  }
  if (c.env.GLOW_TOKEN) {
    c.io.err(`GLOW_TOKEN is set, and no token can give the go. ${owner} Nothing was changed.`);
    return 6;
  }
  if (b.owner === false) {
    c.io.err(`Ready. You are signed in as an operator who is not the Platform's owner, so this sitting does not ask you for the go. ${owner} Nothing was changed.`);
    return 6;
  }
  const code = randomBytes(3).toString("hex");
  const typed = c.io.terminal ? await c.io.terminal(lines, `\nGive the go for ${move}'s cutover? Merchants will reach the Platform. Type "go ${code}" to go ahead; anything else stops: `) : null;
  if (typed === null) {
    c.io.err(`No terminal to ask at. ${owner} Nothing was changed.`);
    return 6;
  }
  if (typed.trim() !== `go ${code}`) {
    c.io.err("No go: nothing was changed. The Source still serves.");
    return 6;
  }
  const r = await c.api().call("POST", `/moves/${move}/cutover/go`, { digest: plan.digest, ...body });
  if (r.status < 200 || r.status >= 300) throw refusal(r);
  if (!c.json) c.io.err(`The go is recorded for ${clean(move)} (${clean(r.body?.state?.go?.by)}). The sitting starts.`);
  return null;
}
async function cutoverSitting(c     , move        , first     , o                                                                               )                  {
  const api = c.api();
  const rec = first.record ?? {};
  const app = typeof rec.app === "string" && APP_ARG.test(rec.app) ? rec.app : null;
  if (!app) throw new CliError(`${clean(move)} has no production App recorded: the sitting cannot carry on.`);
  const goAt = Date.parse(first.go?.at ?? "");
  const done           = [];
  const state = async () => api.ok("GET", `/moves/${move}/cutover`);
  const record = async (step        , s                               , ref                , note         ) => {
    const r = await api.call("POST", `/moves/${move}/cutover/steps`, { step, state: s, ...(ref ? { ref } : {}), ...(note ? { note } : {}) });
    if (r.status < 200 || r.status >= 300) throw refusal(r);
    if (s === "done") done.push(step);
    return r.body;
  };
  const finish = async (code        , head          ) => {
    const now = await state();
    const tail = [
      ...head,
      ...(done.length ? [`Done this time: ${done.join(", ")}.`] : []),
      clean(now.line),
      now.repointed === "no" ? "The Source still serves: nothing has moved the Shopify app." : `Still to do: ${(now.remaining ?? []).join(", ") || "nothing"}.`,
    ];
    print(c, { ...now, exit: code }, () => tail);
    return code;
  };
  const wait = (who        , why        , how                , detail            = []) => finish(6, [`Waiting on ${clean(who)}: ${clean(why)}`, ...detail.map((d) => `  ${clean(d)}`), ...(how ? [`  ${clean(how)}`] : []), `Run glow migrate cutover ${move} again once that is done: the sitting carries on from there.`]);
  const fail = async (step        , why        , ref                ) => {
    await record(step, "failed", ref ?? null, why.slice(0, 400)).catch(() => {});
    return finish(1, [`${step} failed: ${clean(why)}`]);
  };
  const startRun = async (kind        , extra                          = {})                                     => {
    for (let i = 0; ; i++) {
      const r = await api.call("POST", `/apps/${app}/migrate/runs`, { kind, gadgetEnv: "production", confirmEnv: "production", ...extra });
      if (r.status === 409 && r.body?.stopped) return { stop: r.body };
      if (r.status === 409 && r.body?.error === "run_busy" && i < CUTOVER_BUSY_TRIES) {
        if (!c.json) c.io.err(`${kind}: ${clean(r.body?.message ?? "the last run's key read is still being taken back")}; trying again in a minute.`);
        await sleepFor(c.sleep, CUTOVER_BUSY_POLL_MS);
        continue;
      }
      if (r.status < 200 || r.status >= 300) throw refusal(r);
      if (!c.json) c.io.err(`${kind}: started ${clean(r.body?.run?.id)}`);
      return { run: r.body?.run ?? {} };
    }
  };
  const runOf = async (id        ) => (await api.ok("GET", `/apps/${app}/migrate/runs/${encodeURIComponent(id)}`)).run ?? {};
  const follow = async (run     ) => {
    const until = c.now() + 3 * 3_600_000 + 15 * 60_000;
    let last = "";
    while (!RUN_ENDS.has(run.state)) {
      if (c.now() > until) return run;
      await sleepFor(c.sleep, MIGRATE_RUN_POLL_MS);
      run = await runOf(run.id);
      if (!c.json && run.line && run.line !== last) c.io.err(`${clean(run.kind)}: ${clean(run.line)}`);
      last = run.line ?? last;
    }
    return run;
  };
  const ended = (step        , run     ) => {
    if (!RUN_ENDS.has(run.state)) return wait("the run", `${run.id} is still ${run.state} after the job's own timeout.`, `glow migrate runs ${app} ${run.id}`);
    if (["stopped", "unknown", "conflicts", "redactions-waiting", "incomplete-rerun"].includes(run.state))
      return wait(run.waitingOn?.who ?? (run.state === "conflicts" ? "the operator" : "the Platform's operations"), `${step}: ${run.id} ended ${run.state}${run.note || run.line ? `: ${run.note ?? run.line}` : ""}`, run.next ?? run.waitingOn?.command ?? `glow migrate runs ${app} ${run.id}`, Array.isArray(run.decide) ? run.decide : []);
    return fail(step, `${run.id} ended ${run.state}${run.line ? `: ${run.line}` : ""}`, run.id);
  };
  const stoppedAt = (step        , s     ) => wait(s.waitingOn?.who ?? "someone", `${step}: ${s.message ?? "the Platform stopped before the run"}`, s.waitingOn?.command ?? s.waitingOn?.page ?? null);
  const exportRun = async (step        )                                        => {
    let s = await startRun("export");
    if (s.stop && /\scount\b/.test(String(s.stop.waitingOn?.command ?? ""))) {
      const cnt = await startRun("count");
      if (cnt.stop) return { code: await stoppedAt(step, cnt.stop) };
      const counted = await follow(cnt.run);
      if (counted.state !== "complete") return { code: await ended(step, counted) };
      s = await startRun("export");
    }
    if (s.stop) return { code: await stoppedAt(step, s.stop) };
    await record(step, "waiting", s.run.id);
    return { run: s.run };
  };
  const exportsUntil = async (step        , ref               , redactionsOk         )                         => {
    let run      = ref ? await runOf(ref) : null;
    let made                = null;
    if (run?.state === "stopped") run = null;
    if (run?.state === "conflicts") run = laterExport((await api.ok("GET", `/apps/${app}/migrate/runs`)).runs, run) ?? run;
    for (let i = 0; i < CUTOVER_RERUNS * 2; i++) {
      if (!run) {
        const s = await exportRun(step);
        if (s.code !== undefined) return s.code;
        run = s.run;
        made = run.id;
      }
      run = await follow(run);
      if (run.kind === "redeliver") {
        if (run.state !== "complete") return ended(step, run);
        run = null;
        continue;
      }
      if (run.state === "complete" || (redactionsOk && run.state === "redactions-waiting")) {
        const r = await api.call("POST", `/moves/${move}/cutover/steps`, { step, state: "done", ref: run.id, ...(run.state === "complete" ? {} : { note: "redaction requests listed: re-delivered next" }) });
        if (r.status === 409 && r.body?.error === "unreadable_encrypted") {
          if (made === run.id) return wait(`a maintainer of ${app}`, `${step}: ${r.body?.message ?? "the App could not read what it stores encrypted"}`);
          run = null;
          continue;
        }
        if (r.status < 200 || r.status >= 300) throw refusal(r);
        done.push(step);
        return null;
      }
      if (run.state === "incomplete-rerun") {
        run = null;
        continue;
      }
      if (run.state === "redactions-waiting") {
        if (!o.apiVersion) return wait("the operator", `${run.id} lists redaction requests to re-deliver, and the App's webhook API version is not known.`, `glow migrate cutover ${move} --planned <file> (its webhooks.api_version), or --api-version <YYYY-MM>`);
        const topic = webhookTopic(o.planned, app);
        const r = await api.call("POST", `/apps/${app}/migrate/redeliver`, { from: run.id, apiVersion: o.apiVersion, ...(topic ? { topic } : {}) });
        if (r.status === 409 && r.body?.stopped) return stoppedAt(step, r.body);
        if (r.status < 200 || r.status >= 300) throw refusal(r);
        if (!c.json) c.io.err(`${step}: re-delivering ${Array.isArray(r.body?.batch) ? r.body.batch.length : "the"} redaction request(s) as ${clean(r.body?.run?.id)}`);
        run = r.body?.run ?? {};
        await record(step, "waiting", run.id);
        continue;
      }
      return ended(step, run);
    }
    return wait("the operator", `${step}: the export did not settle after ${CUTOVER_RERUNS * 2} runs.`, `glow migrate runs ${app}`);
  };
  const heldHandover = async ()                      => {
    const listed        = (await api.ok("GET", `/apps/${app}/migrate/runs`)).runs ?? [];
    return listed.find((x) => x.kind === "handover" && x.state === "running" && x.hold && !x.hold.launchedAt && Date.parse(x.startedAt) >= goAt) ?? null;
  };
  const prepareHandover = async ()                         => {
    for (let tries = 0; tries < 3; tries++) {
      let run = await heldHandover();
      if (run?.hold?.granted && Date.parse(run.hold.repointBy ?? "") <= c.now()) {
        if (!c.json) c.io.err(`repoint: the prepared handover ${clean(run.id)} can be launched only until ${clean(run.hold.launchBy)}: giving it up and preparing it again.`);
        await api.ok("POST", `/apps/${app}/migrate/runs/${encodeURIComponent(run.id)}/abandon`, {});
        run = null;
      }
      if (!run) {
        const s = await startRun("handover", { prepare: true });
        if (s.stop) return stoppedAt("repoint", s.stop);
        run = s.run;
      }
      const until = c.now() + 25 * 60_000;
      while (run.state === "running" && !run.hold?.granted && c.now() <= until) {
        await sleepFor(c.sleep, MIGRATE_RUN_POLL_MS);
        run = await runOf(run.id);
      }
      if (run.state === "running" && run.hold?.granted && Date.parse(run.hold.repointBy ?? "") > c.now()) {
        if (!c.json) c.io.err(`repoint: the handover ${clean(run.id)} is prepared, its grant in hand until ${clean(run.hold.launchBy)}.`);
        return null;
      }
      if (run.state === "running" && !run.hold?.granted) return wait("the ops lane", `The handover ${run.id} is still waiting for its grant of the key's read: the repoint waits for it.`, `glow migrate runs ${app} ${run.id}`);
      if (run.state !== "running" && run.state !== "stopped") return ended("repoint", run);
      if (run.state === "stopped" && !c.json) c.io.err(`repoint: the prepared handover ${clean(run.id)} stopped: ${clean(run.note ?? run.line ?? "")}`);
    }
    return wait("the ops lane", "The handover could not be prepared with its grant in hand after 3 tries: the repoint waits for it.", `glow migrate runs ${app}`);
  };
  const unreadableStop = async (why        )                  => {
    const held = await heldHandover();
    if (held) await api.ok("POST", `/apps/${app}/migrate/runs/${encodeURIComponent(held.id)}/abandon`, {});
    return wait("the operator", `The repoint was not released: ${why}`, `glow migrate run ${app} export --gadget-env production --confirm-env production`, held ? [`The prepared handover ${held.id} was given up, so the export can run. If it answers run_busy, the ops lane is still taking the key's read back: run it again in a few minutes.`] : []);
  };
  const launchHandover = async (run     )                      => {
    const r = await api.call("POST", `/apps/${app}/migrate/runs/${encodeURIComponent(run.id)}/launch`, { repointed: true });
    if (r.status === 409 && r.body?.stopped) {
      if (!c.json) c.io.err(`handover: ${clean(r.body?.message ?? "the prepared run was not launched")}`);
      return null;
    }
    if (r.status < 200 || r.status >= 300) throw refusal(r);
    if (!c.json) c.io.err(`handover: launched ${clean(run.id)}`);
    return r.body?.run ?? run;
  };
  const owner = async (step               , question        , word        , why        , how        ) => {
    const typed = c.io.terminal ? await c.io.terminal([], `\n${question} Type "${word}" when it is; anything else stops: `) : null;
    if (typed === null || typed.trim() !== word) return wait("the Platform's owner, at this terminal", why, how);
    if (step !== null) await record(step, "done", null, "said at the terminal by the person running the sitting");
    return null;
  };
  for (let guard = 0; guard < CUTOVER_STEPS.length * 3; guard++) {
    const st = await state();
    if (st.done) return finish(0, [`${clean(move)}'s cutover is done.`]);
    const step         = st.next;
    const view = (st.steps ?? []).find((s     ) => s.step === step) ?? {};
    const ref                = view.state === "waiting" && typeof view.ref === "string" ? view.ref : null;
    if (!c.json) c.io.err(`-- ${step}`);
    let code                = null;
    switch (step) {
      case "source-quiet":
        code = await owner(
          step,
          "Turn the Source's schedules off in production, as the plan's Source lines say (glow migrate cutover --plan-only shows them again), and deploy it. Merchants still use the Source.",
          "quiet",
          "the Source's schedules are turned off by its owner, and said so at the terminal.",
          `glow migrate cutover ${move}, in a terminal`,
        );
        break;
      case "final-export":
        code = await exportsUntil(step, ref, true);
        break;
      case "redactions": {
        const base = ref ?? (st.steps ?? []).find((s     ) => s.step === "final-export")?.ref ?? null;
        code = await exportsUntil(step, base, false);
        break;
      }
      case "hold-lifted": {
        const r = await api.call("POST", `/moves/${move}/cutover/steps`, { step, state: "done" });
        if (r.status === 409 && r.body?.error === "still_held")
          code = await wait("the Platform's owner", `${app}'s Shopify config is still held in the running registry. The owner merges the reviewed change removing "configDeploy": "held" for ${app} and deploys the Platform.`, `ops/deploy/status`);
        else if (r.status < 200 || r.status >= 300) throw refusal(r);
        else done.push(step);
        break;
      }
      case "deploy-token": {
        const how = `glow shopify deploy-token set ${app} --env prod`;
        for (let i = 0; i < 3; i++) {
          const r = await api.call("POST", `/moves/${move}/cutover/steps`, { step, state: "done" });
          if (r.status >= 200 && r.status < 300) {
            done.push(step);
            code = null;
            break;
          }
          if (r.status !== 409 || r.body?.error !== "no_token") throw refusal(r);
          const typed = c.io.terminal ? await c.io.terminal([], `\nStore ${app}'s deploy token at the hidden prompt of: ${how}  (in another terminal). Type "stored" when it is; anything else stops: `) : null;
          if (typed === null || typed.trim() !== "stored") {
            code = await wait("the Platform's owner, at a hidden prompt", `${app}'s deploy token is stored after the go, by its owner.`, how);
            break;
          }
          code = i === 2 ? await wait("the Platform's owner, at a hidden prompt", `No deploy token for ${app} stored after the go was found.`, how) : null;
        }
        break;
      }
      case "repoint": {
        const until = c.now() + CUTOVER_RELEASE_MAX_MS;
        let recorded = ref !== null;
        if (!recorded) {
          code = typeof st.unreadable === "string" ? await unreadableStop(st.unreadable) : await prepareHandover();
          if (code !== null) break;
        }
        for (;;) {
          const r = await api.call("POST", `/moves/${move}/cutover/repoint`, {});
          if (r.status < 200 || r.status >= 300) {
            const why = refusal(r).message;
            code = recorded ? await fail(step, why) : r.body?.error === "unreadable_encrypted" ? await unreadableStop(why) : await wait("the operator", `The repoint was not released: ${why}`, `glow releases ${app}`);
            break;
          }
          const b = r.body ?? {};
          if (b.release?.id && !recorded) {
            await record(step, "waiting", b.release.id);
            recorded = true;
          }
          if (!c.json && b.line) c.io.err(`repoint: ${clean(b.line)}${b.release ? ` (${clean(b.release.state)}${b.release.step ? ` at ${clean(b.release.step)}` : ""})` : ""}`);
          if (b.unlocked === "waiting") {
            code = await wait(`a maintainer of ${app}`, clean(b.line), `glow unlock ${app}`);
            break;
          }
          if (b.release?.state === "succeeded") {
            await record(step, "done", b.release.id);
            code = null;
            break;
          }
          if (b.release && !["pending", "running"].includes(b.release.state)) {
            code = await fail(step, `the repoint release ${b.release.id} ended ${b.release.state}${b.release.error ? `: ${b.release.error}` : ""}. Its Shopify config deploy may or may not have run: read glow releases ${app} before anything else.`, b.release.id);
            break;
          }
          if (c.now() > until) {
            code = await wait("the release", `The repoint release ${b.release?.id ?? ""} is still ${b.release?.state ?? "not made"}.`, `glow releases ${app}`);
            break;
          }
          await sleepFor(c.sleep, CUTOVER_RELEASE_POLL_MS);
        }
        break;
      }
      case "handover": {
        let run      = ref ? await runOf(ref) : null;
        if (run?.state === "stopped") run = null;
        if (!run && !ref) {
          const held = await heldHandover();
          const claim = await api.ok("POST", `/moves/${move}/cutover/handover`, held ? { run: held.id } : {});
          if (!claim.first) {
            const listed        = (await api.ok("GET", `/apps/${app}/migrate/runs`)).runs ?? [];
            run = listed.find((x) => x.kind === "handover" && Date.parse(x.startedAt) >= goAt) ?? null;
            if (run?.state === "stopped") run = null;
          } else run = held;
        }
        if (run?.hold && !run.hold.launchedAt && run.state === "running") {
          run = await launchHandover(run);
          if (run) await record(step, "waiting", run.id);
        }
        for (let i = 0; i <= CUTOVER_RERUNS; i++) {
          if (!run) {
            const s = await startRun("handover", { repointed: true });
            if (s.stop) {
              code = await stoppedAt(step, s.stop);
              break;
            }
            run = s.run;
            await record(step, "waiting", run.id);
          }
          run = await follow(run);
          if (run.state === "complete") {
            await record(step, "done", run.id);
            code = null;
            break;
          }
          if (run.state !== "incomplete-rerun" || i === CUTOVER_RERUNS) {
            code = await ended(step, run);
            break;
          }
          run = null;
        }
        break;
      }
      case "subscriptions": {
        for (const mode of ["--dry-run", "--config-deployed"]) {
          const b = await api.ok("POST", `/apps/${app}/run`, { args: ["node", o.sub, mode] });
          if (!c.json) c.io.err(`subscriptions: ${o.sub} ${mode} as ${clean(b.run)}`);
          const until = c.now() + 30 * 60_000;
          let r      = { state: "running" };
          while (r.state === "running" && c.now() <= until) {
            await sleepFor(c.sleep, 5_000);
            r = await api.ok("GET", `/apps/${app}/runs/${encodeURIComponent(b.run)}`);
          }
          if (r.state !== "succeeded") {
            code = await (r.state === "running" ? wait("the run", `${o.sub} ${mode} is still running.`, `glow run status ${app} ${b.run} --wait`) : fail(step, `${o.sub} ${mode} ${r.state}${r.error ? `: ${r.error}` : ""} (glow logs ${app} --source task --execution ${b.execution ?? "-"})`, b.run));
            break;
          }
        }
        if (code === null) await record(step, "done", null, `${o.sub} --config-deployed, as ${app}`);
        break;
      }
      case "catch-up":
        code = await exportsUntil(step, ref, false);
        break;
      case "schedules": {
        const answers                                                 = {};
        let on      = null;
        while (on === null) {
          const r = await api.call("POST", `/moves/${move}/cutover/schedules`, answers);
          if (r.status >= 200 && r.status < 300) {
            on = r.body;
            break;
          }
          const why = String(r.body?.error ?? "");
          const said = clean(r.body?.message ?? "");
          if (r.status === 409 && /^shopify_config_(failed|rolled_back|missing)$/.test(why) && answers.goOnDespite !== why) {
            const typed = c.io.terminal ? await c.io.terminal([], `\n${said}\nIf you know the live Shopify app already points at the Platform (you deployed the config by hand), type "go on anyway"; anything else stops: `) : null;
            if (typed?.trim() !== "go on anyway") {
              code = await wait("the Platform's owner", said, `glow releases ${app}`);
              break;
            }
            answers.goOnDespite = why;
          } else if (r.status === 409 && why === "source_schedules_unconfirmed" && !answers.sourceStopped) {
            code = await owner(null, "Check the Source now: every schedule there must be stopped, or emails and purchases can happen twice.", "stopped", said, "In Gadget's production logs, check that no scheduled action has run since the Source went quiet.");
            if (code !== null) break;
            answers.sourceStopped = true;
          } else throw refusal(r);
        }
        if (on === null) break;
        const ws         = String(on.worker?.status ?? "none");
        if (!c.json) c.io.err(`schedules: ${clean(on.worker?.message ?? "")}`);
        if (ws === "failed") {
          code = await fail(step, `the Worker was not moved: ${on.worker?.message ?? "no reason given"}`);
          break;
        }
        if (ws === "left") {
          code = await wait("the Platform's operations", `the Worker was not moved: ${on.worker?.message ?? "no reason given"}`, `glow status ${app}`);
          break;
        }
        const names = await api.ok("GET", `/apps/${app}/migrate/settings/names`);
        const set           = Array.isArray(names.set) ? names.set : [];
        const releasing           = Array.isArray(names.releasing) ? names.releasing : [];
        if (releasing.includes("JOBS_SCHEDULES")) {
          code = await wait("the config release", "A config release changing JOBS_SCHEDULES is under way.", `glow releases ${app}`);
          break;
        }
        if (set.includes("JOBS_SCHEDULES")) {
          const b = await api.ok("POST", `/apps/${app}/env`, { set: {}, unset: ["JOBS_SCHEDULES"] });
          if ((await followConfig(c, app, String(b.config?.id))) !== 0) {
            code = await fail(step, `the config release removing JOBS_SCHEDULES (${b.config?.id}) did not succeed: glow env status ${app} ${b.config?.id}`, String(b.config?.id));
            break;
          }
        }
        let r      = null;
        const until = c.now() + CUTOVER_WORKER_WAIT_MS;
        for (;;) {
          r = await api.call("POST", `/moves/${move}/cutover/steps`, { step, state: "done", note: set.includes("JOBS_SCHEDULES") ? "The Move's hold lifted, JOBS_SCHEDULES unset; the tick resumes and the Worker runs its schedules" : "The Move's hold lifted; the tick resumes and the Worker runs its schedules" });
          if (r.status === 409 && (r.body?.error === "worker_moving" || r.body?.error === "worker_schedules_off") && c.now() <= until) {
            await sleepFor(c.sleep, 10_000);
            if (r.body?.error === "worker_schedules_off") await api.ok("POST", `/moves/${move}/cutover/schedules`, {});
            continue;
          }
          break;
        }
        if (r.status === 409 && (r.body?.error === "worker_moving" || r.body?.error === "worker_schedules_off")) {
          code = await wait("the Worker", clean(r.body?.message ?? "the Worker still runs with its schedules off"), `glow status ${app}`);
          break;
        }
        if (r.status < 200 || r.status >= 300) throw refusal(r);
        done.push(step);
        break;
      }
      case "monitoring":
        code = await owner(step, "Set up monitoring for the App: ENV=prod ops/monitoring/setup.sh, then its --check, now that its schedules run.", "monitored", "the monitoring setup is the owner's, and said so at the terminal.", "ENV=prod ops/monitoring/setup.sh, then ENV=prod ops/monitoring/setup.sh --check");
        break;
      case "post-check": {
        if (!o.planned) {
          code = await wait("the operator", "The post-switch check compares the live Shopify app against the planned config.", `glow migrate cutover ${move} --planned <file>`);
          break;
        }
        if (typeof rec.client !== "string" || typeof rec.organization !== "string" || typeof rec.shopifyApp !== "string") {
          code = await fail(step, "the Move does not name its Client, organization and Shopify app, so the live config cannot be read.");
          break;
        }
        const b = await api.ok("POST", `/clients/${rec.client}/migrate/switch-check`, { organization: rec.organization, app: rec.shopifyApp, phase: "post", planned: o.planned });
        if (b.verdict !== "ok") {
          code = await fail(step, b.verdict === "lapsed" ? `the Partner Link lapsed: ${b.warning}` : `the live Shopify app does not point at the Platform everywhere: ${(b.problems ?? []).join("; ")}`);
          break;
        }
        await record(step, "done", null, "the active version carries the Platform's URLs, webhooks and app proxy");
        break;
      }
      default:
        throw new CliError(`The Platform names a step this glow does not know (${clean(step)}): update glow and run this again.`);
    }
    if (code !== null) return code;
  }
  return wait("the operator", "The sitting went round more times than it has steps.", `glow migrate cutover ${move}`);
}
const ENCRYPTED_COLUMNS = "kit/encrypted-columns.json";
function encryptedColumnsIn(dir        )           {
  const file = join(dir, ENCRYPTED_COLUMNS);
  if (!existsSync(file)) return [];
  const name = /^[A-Za-z][A-Za-z0-9_]{0,63}$/;
  const bad = () => usage(`${ENCRYPTED_COLUMNS} is not a list of fields for each model, as { "<model>": ["<field>"] }.`);
  let v         ;
  try {
    v = JSON.parse(readFileSync(file, "utf8"));
  } catch {
    throw bad();
  }
  if (!v || typeof v !== "object" || Array.isArray(v)) throw bad();
  const named = Object.entries(v).flatMap(([model, fields]) => {
    if (!name.test(model) || !Array.isArray(fields) || !fields.length || !fields.every((f) => typeof f === "string" && name.test(f))) throw bad();
    return fields.map((f) => `${model}.${f}`);
  });
  if (named.length > 200) throw bad();
  return [...new Set(named)].sort();
}
const REHEARSE_CASES = "kit/compare-cases.ts";
const REHEARSE_PERMISSIONS = "accessControl/permissions.gadget.ts";
const REHEARSE_TYPES = ["types.json", "db/types.json", "gadget-types.json"];
const REHEARSE_EXPORTS = 3;
const REHEARSE_FRESH_MS = 24 * 3_600_000;
const PCD_TOPIC = /^(?:orders|order_transactions|customers|customer|customer_payment_methods|customers_marketing_consent|customers_email_marketing_consent|customer_account_settings|draft_orders|fulfillments|fulfillment_orders|fulfillment_events|checkouts|carts|refunds|returns|reverse_deliveries|reverse_fulfillment_orders|subscription_contracts|subscription_billing_attempts|subscription_billing_cycles|disputes|tender_transactions)\//;
const COMPLIANCE_TOPICS = new Set(["customers/data_request", "customers/redact", "shop/redact"]);
const REHEARSE_BUSY_MS = 15 * 60_000;
const REHEARSE_BUSY_POLL_MS = 30_000;
const RUN_ENDS = new Set(["complete", "incomplete-rerun", "redactions-waiting", "conflicts", "refused", "failed", "unknown", "stopped"]);
function readText(file        )                {
  try {
    return readFileSync(file, "utf8");
  } catch {
    return null;
  }
}
export function customerDataTopics(dir        )           {
  let files          ;
  try {
    files = readdirSync(dir).filter((f) => /^shopify[.]app(?:[.][A-Za-z0-9_-]+)?[.]toml$/.test(f));
  } catch {
    return [];
  }
  const found = new Set        ();
  for (const f of files) {
    const text = readText(join(dir, f)) ?? "";
    for (const m of text.matchAll(/(?<![A-Za-z_])topics\s*=\s*\[([^\]]*)\]/g)) {
      for (const t of m[1].matchAll(/["']([a-z_]+\/[a-z_]+)["']/g)) if (PCD_TOPIC.test(t[1]) && !COMPLIANCE_TOPICS.has(t[1])) found.add(t[1]);
    }
  }
  return [...found].sort();
}
export function extensionsOf(dir        , deployIn               )                  {
  let names          ;
  try {
    names = readdirSync(join(dir, "extensions")).sort();
  } catch {
    return [];
  }
  const out                  = [];
  for (const name of names) {
    const toml = readText(join(dir, "extensions", name, "shopify.extension.toml"));
    if (toml === null) continue;
    const type = /^\s*type\s*=\s*["']([^"']+)["']/m.exec(toml)?.[1] ?? "unknown";
    let why                = null;
    if (deployIn !== "cloud-build") why = "the Platform does not release this App's extensions: its registry entry does not deploy them (shopify.deployIn is not cloud-build). Deploy them with the Shopify CLI, or ask a Platform operator to turn it on.";
    else if (existsSync(join(dir, "extensions", name, "Cargo.toml"))) why = "a Rust Function: the Platform's build has no Rust toolchain, so it is not released. Build and deploy it with the Shopify CLI.";
    else {
      const pkg = readText(join(dir, "extensions", name, "package.json"));
      let deps = 0;
      try {
        const p = pkg ? JSON.parse(pkg) : {};
        deps = Object.keys(p.dependencies ?? {}).length + Object.keys(p.devDependencies ?? {}).length;
      } catch {
        deps = 1;
      }
      if (deps && !existsSync(join(dir, "extensions", name, "package-lock.json"))) why = "it has dependencies and no package-lock.json, so the Platform's build refuses it. Commit a package-lock.json (npm install) to have it released.";
    }
    out.push({ name, type, released: why === null, why });
  }
  return out;
}
export function typesDrift(committed     , live     )           {
  const show = (t     ) => `${t.list ? "[" : ""}${t.type}${t.list ? "]" : ""}${t.nonNull ? "!" : ""}`;
  const a = committed?.models ?? {};
  const b = live?.models ?? {};
  const out           = [];
  for (const m of [...new Set([...Object.keys(a), ...Object.keys(b)])].sort()) {
    if (!a[m]) out.push(`${m}: in Gadget, not in the snapshot`);
    else if (!b[m]) out.push(`${m}: in the snapshot, not in Gadget`);
    else
      for (const f of [...new Set([...Object.keys(a[m]), ...Object.keys(b[m])])].sort()) {
        const x = a[m][f];
        const y = b[m][f];
        if (!x) out.push(`${m}.${f}: ${show(y)} in Gadget, not in the snapshot`);
        else if (!y) out.push(`${m}.${f}: in the snapshot, not in Gadget`);
        else if (show(x) !== show(y) || x.kind !== y.kind) out.push(`${m}.${f}: ${show(x)} (${x.kind}) in the snapshot, ${show(y)} (${y.kind}) in Gadget`);
      }
  }
  return out;
}
export function exportChanges(report     )                {
  if (!Array.isArray(report?.models)) return null;
  return report.models.reduce((n        , m     ) => n + (Number(m?.inserted) || 0) + (Number(m?.updated) || 0), 0);
}
export function kitNames(kit     )           {
  const NAME = /^(?:@[a-z0-9-]{1,60}\/)?[a-z0-9-]{1,60}$/;
  const given            = Array.isArray(kit?.packages) ? kit.packages.slice(0, 4) : [kit?.package];
  return [...new Set(given.filter((n)              => typeof n === "string" && NAME.test(n)))];
}
function kitIn(dir        , pkg        )                                                                     {
  const k = join(dir, "node_modules", pkg);
  let version                = null;
  try {
    version = JSON.parse(readFileSync(join(k, "package.json"), "utf8")).version ?? null;
  } catch {}
  return { version, casesFlag: (readText(join(k, "dist/cli/compare.js")) ?? "").includes("--cases"), generator: existsSync(join(k, "dist/cli/compare-cases.js")) };
}
const REHEARSE_MANIFEST = "db/manifest.ts";
async function releaseLacks(c     , api     , dev        , branch               , dir        , given          )                         {
  const files = given.filter((f) => !isAbsolute(f) && !f.split(/[\\/]/).includes(".."));
  if (!files.length) return null;
  const LIST = 50;
  let b     ;
  try {
    b = await api.ok("GET", `/apps/${dev}/releases`, undefined, { limit: String(LIST), released: "1" });
  } catch (error) {
    if (!(error instanceof CliError)) throw error;
    c.io.err(`glow: the Dev App's releases were not read (${error.message}), so whether its release has ${files.join(", ")} was not checked.`);
    return null;
  }
  const SHA = /^[0-9a-f]{40}$/;
  let sha               ;
  if (b && "released" in b) sha = typeof b.released?.sha === "string" && SHA.test(b.released.sha) ? b.released.sha : null;
  else {
    const list        = Array.isArray(b?.releases) ? b.releases : [];
    sha = list.find((r) => r?.state === "succeeded" && typeof r.sha === "string" && SHA.test(r.sha))?.sha ?? null;
    if (!sha && list.length >= LIST) {
      c.io.err(`glow: none of the Dev App's last ${LIST} releases succeeded, and this Platform does not name an older one, so whether its release has ${files.join(", ")} was not checked.`);
      return null;
    }
  }
  if (!sha) return null;
  const from = branch ? `the branch ${clean(branch)}` : "the branch it releases from";
  const git = (...args          ) => autoExec(c, "git", ["-C", dir, ...args], dir);
  if ((await git("cat-file", "-e", `${sha}^{commit}`)).code !== 0) {
    c.io.err(`glow: ${dir} does not have ${sha.slice(0, 12)}, the Dev App's release, so whether it has ${files.join(", ")} was not checked (git fetch, then run this again, to check).`);
    return null;
  }
  const missing           = [];
  for (const f of files) if ((await git("cat-file", "-e", `${sha}:./${f}`)).code !== 0) missing.push(f);
  if (!missing.length) return null;
  const head = (await git("rev-parse", "HEAD")).out[0]?.trim() ?? "";
  const headSha = /^[0-9a-f]{40}$/.test(head) ? head : null;
  const uncommitted           = [];
  if (headSha) for (const f of missing) if ((await git("cat-file", "-e", `${headSha}:./${f}`)).code !== 0) uncommitted.push(f);
  const release = headSha ? `the checkout's commit ${headSha.slice(0, 12)}` : "the checkout's commit";
  return (
    `The Dev App ${clean(dev)} runs ${sha.slice(0, 12)} (its last release, from ${from}), which has no ${missing.join(", ")}: the runs read ${missing.length > 1 ? "them" : "it"} from the released App, not from this checkout. ` +
    (uncommitted.length ? `Commit ${uncommitted.join(", ")} first. ` : "") +
    `Release ${release} first: push it to ${from} (glow deploy ${clean(dev)} releases that branch's head), wait for glow releases ${clean(dev)} to show it succeeded, and run this again.`
  );
}
const FINISH_USAGE = "glow migrate finish <move> [--json]";
const FORWARD_USAGE = "glow migrate finish forward <move> (--dir <checkout of the Gadget branch> --to https://<the App's address> [--keep <path>]... | --pr <its pull request's URL>)";
const FINISH_MARK_USAGE = 'glow migrate finish mark <move> <item> <done|kept|open> [--reason "<why>"] [--ref <pull request or run>]';
const FINISH_ITEMS = ["forward", "handover", "watch-week", "rollback-window", "key", "reports", "shopify-config", "source"];
const FORWARD_FILE = "api/utils/forwardToPlatform.ts";
const SCOPE_FILE = "api/routes/+scope.ts";
const MOVE_NAME_ARG = /^[a-z][a-z0-9-]{2,39}$/;
const KEEP_PATH = /^\/[A-Za-z0-9._~\/-]{0,200}$/;
function forwardSource(origin        , keep          )         {
  return `export const WRITTEN_BY = "glow migrate finish forward";
export const PLATFORM_ORIGIN = ${JSON.stringify(origin)};
export const VIA = "via=gadget";
const STAYS = new Set<string>(${JSON.stringify(keep)});

interface RequestLike {
  method?: string;
  url?: string;
}

export function forwardToPlatform(
  request: RequestLike,
  environment: string | undefined = process.env.GADGET_ENV,
  setting: string | undefined = process.env.FORWARD_TO_PLATFORM
): { status: 302 | 307; location: string } | null {
  if (setting !== "on") return null;
  if (environment === "development") return null;
  const method = (request.method ?? "GET").toUpperCase();
  if (method === "OPTIONS") return null;

  const url = request.url ?? "/";
  const at = url.indexOf("?");
  const path = at === -1 ? url : url.slice(0, at);
  const query = at === -1 ? "" : url.slice(at + 1);
  if (STAYS.has(path.replace(/\\/+$/, ""))) return null;

  const safePath = \`/\${path.replace(/^[/\\\\]+/, "")}\`;
  return {
    status: method === "GET" || method === "HEAD" ? 302 : 307,
    location: \`\${PLATFORM_ORIGIN}\${safePath}?\${query ? \`\${query}&\` : ""}\${VIA}\`,
  };
}
`;
}
const FORWARD_HOOK = `  server.addHook("onRequest", async (request, reply) => {
    const to = forwardToPlatform(request);
    if (!to) return;
    return reply
      .code(to.status)
      .header("Access-Control-Allow-Origin", "*")
      .header("Cache-Control", "no-store")
      .redirect(to.location);
  });`;
function scopeSource()         {
  return `${["import type { Server } from \"gadget-server\";", "import { forwardToPlatform } from \"../utils/forwardToPlatform\";"].join("\n")}

export default async function (server: Server) {
${FORWARD_HOOK}
}
`;
}
function finishLines(st     )           {
  const items        = Array.isArray(st?.items) ? st.items : [];
  const out = [clean(st?.line ?? "")];
  if (!st?.started) return out;
  out.push(
    ...table([
      ["ITEM", "STATE", "DUE", "WHAT, OR WHO IT WAITS ON"],
      ...items.map((i) => [
        clean(i.item),
        clean(i.state),
        i.due ? when(i.due).slice(0, 10) : "-",
        i.waitingOn ? `${clean(i.line)} Waits on ${clean(i.waitingOn.who)}${i.waitingOn.command ? `: ${clean(i.waitingOn.command)}` : "."}` : clean(i.line),
      ]),
    ]),
  );
  const shops            = Array.isArray(st.tail?.shops) ? st.tail.shops : [];
  if (st.tail?.waiting && shops.length) {
    out.push(`Shops that have not reopened the App since the handover (${shops.length}):`);
    for (const s of shops.slice(0, 50)) out.push(`  ${clean(s)}`);
    if (shops.length > 50) out.push(`  and ${shops.length - 50} more: --json lists them all.`);
  }
  const a = st.arrivals;
  if (a) {
    out.push(`Requests that still arrive by the old address (marked via=gadget): ${clean(a.line)}`);
    if (a.readable && Array.isArray(a.weeks))
      out.push(...table([["WEEK FROM", "TO", "REQUESTS"], ...a.weeks.map((w     ) => [when(w.from).slice(0, 10), when(w.to).slice(0, 10), `${w.capped ? "at least " : ""}${Number(w.count) || 0}`])]).map((l) => `  ${l}`));
    const fwd = items.find((i) => i.item === "forward");
    if (fwd && fwd.state !== "done") out.push("  The forward is not recorded as on, so these counts say nothing yet about who still uses the old address.");
  }
  return out;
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
async function devKeyRead(c     , k     )               {
  const app = tx(k.app);
  if (!APP_ARG.test(app)) return k;
  let base = c.base;
  try {
    if (typeof k.api === "string" && k.api) base = apiBase(k.api);
  } catch {
    return { ...k, note: `The Platform named no usable API for ${app}.` };
  }
  const api = base === c.base ? c.api() : c.apiAt(base);
  const unread = (why        ) => ({ ...k, note: `Not read here: ${why}. The App's owner reads it with ${tx(k.show) || `glow migrate key show ${app} --api ${base}`}.` });
  if (!api) return unread(`not signed in to ${base} (glow login --api ${base})`);
  let keys       ;
  try {
    const b = await api.ok("GET", `/apps/${app}/migrate/keys`);
    keys = Array.isArray(b.keys) ? b.keys : [];
  } catch (error) {
    if (!(error instanceof CliError)) throw error;
    return unread(`${base} did not show ${app}'s keys (${error.message})`);
  }
  const dev = keys.find((x) => x?.env === "development") ?? null;
  if (dev && dev.version !== null && dev.version !== undefined) {
    const warn = dev.access === "not-admin" ? " Not system-admin: the runs cannot read records with it. Store a system-admin key." : "";
    return { ...k, state: "done", at: dev.setAt ?? null, by: dev.setBy ?? null, where: `Secret Manager ${tx(dev.secret)}, version ${tx(dev.version)}`, note: `${tx(dev.gadgetApp)}'s development key.${warn}` };
  }
  return { ...k, state: "waiting", note: dev ? "A store did not finish: no version is recorded. Store the key again." : `No development key is stored for ${app}: the port's type snapshot and the rehearsal stop for it.` };
}
function keyStatusLine(k     )         {
  const head = `${clean(k.env)} key on ${k.app ? clean(k.app) : "an App not created yet"}, for ${clean(k.for)}: ${clean(k.state)}`;
  if (k.state === "done") return `${head} (${k.by ? `${clean(k.by)}, ` : ""}${k.at ? when(k.at) : "-"})${k.where ? `, ${clean(k.where)}` : ""}${k.note ? `. ${clean(k.note)}` : ""}`;
  const note = k.note ? ` ${clean(k.note)}` : "";
  const who = k.who && !note.includes(clean(k.who)) ? ` (${clean(k.who)})` : "";
  return `${head}.${note}${k.command ? ` Stored with: ${clean(k.command)}${who}.` : ""}`;
}
const AUTO_USAGE =
  'glow migrate auto <move> [--dir <checkout>] [--kit <dir>] [--name "<Name>" --plan starter|standard|business] [--store <dev store>] [--customer-data-requested] [--planned <file>] [--source-plan <file>] [--subscriptions <script>] [--until <step>] [--dry-run] [--json]';
const AUTO_STEPS = ["assess", "survey", "provision", "port", "settings", "rehearse", "key", "cutover", "finish"]         ;
const autoAssessOut = (bin        ) => join(`.${bin}`, "assess");
const autoPortBranch = (move        ) => `move/${move}-port`;
const AUTO_MAX_ROUNDS = AUTO_STEPS.length * 2 + 2;
const AUTO_STOP_TITLE                               = {
  "gadget-key": "the Gadget key",
  "partner-link": "the Partner Link",
  "customer-data": "the protected customer data request",
  port: "the port's remaining items",
  install: "the Install click",
  owner: "the owner's Platform steps",
  go: "the go at the sitting",
  billing: "billing",
  settings: "the settings and secrets a person enters",
  person: "a person's step",
};
const OWNER_WHO = /\bPlatform's owner\b/;
const keyOnApi = (command               , base        )                =>
  command && /\bmigrate key set\b/.test(command) && !/(^|\s)--api(\s|=)/.test(command) ? `${command} --api ${base}` : command;
const tx = (v         ) => (typeof v === "string" ? v : v === null || v === undefined ? "" : String(v));
const autoWait = (w     , what         )           => ({ who: tx(w?.who) || "someone", what: tx(what ?? w?.what ?? w?.line ?? w?.why), command: w?.command ? tx(w.command) : null, page: w?.page ? tx(w.page) : null });
async function autoCommand(c     , argv          , base         = c.base)                                                                     {
  const out           = [];
  const err           = [];
  const io     = {
    out: (l) => out.push(l),
    err: (l) => err.push(l),
    stdinIsTty: false,
    stdoutIsTty: false,
    readStdin: async () => Buffer.alloc(0),
    prompt: async () => {
      throw new CliError("glow migrate auto never answers a prompt meant for a person: run the command named here yourself.", 6);
    },
    openUrl() {},
  };
  const code = await c.again([...argv, "--json", "--api", base], io);
  let json      = null;
  for (let i = out.length - 1; i >= 0 && json === null; i--) {
    try {
      json = JSON.parse(out[i]);
    } catch {}
  }
  return { code, out, err, json };
}
async function autoExec(c     , cmd        , args          , cwd        )                                                                                       {
  const out           = [];
  const all           = [];
  const child = c.dev.spawn(cmd, args, { env: childEnv(c.env, {}), inherit: false, cwd, onLine: (l) => all.push(l), onStdout: (l) => out.push(l) });
  const code = await child.exited;
  return { code, out, all, error: child.startError() };
}
function autoKitName(info     )                                                                 {
  const names = kitNames(info?.kit);
  const bin = typeof info?.kit?.bin === "string" && /^[a-z0-9-]{1,60}$/.test(info.kit.bin) ? info.kit.bin : null;
  return names.length && bin ? { names, bin, pinned: typeof info.kit.pinned === "string" ? info.kit.pinned : null } : null;
}
function autoKitWith(bin        , candidates                                 , sub        )                                                   {
  for (const { root, pkg } of candidates) {
    let p     ;
    try {
      p = JSON.parse(readFileSync(join(root, "package.json"), "utf8"));
    } catch {
      continue;
    }
    if (p?.name !== pkg) continue;
    const rel = typeof p.bin === "string" ? p.bin : p.bin?.[bin];
    if (typeof rel !== "string" || !existsSync(join(root, "dist", "cli", `${sub}.js`))) continue;
    return { entry: join(root, rel), version: typeof p.version === "string" ? p.version : null };
  }
  return null;
}
const portingOpen = (text               ) => (text ?? "").split("\n").filter((l) => /^\s*[-*] \[ \]/.test(l));
const portingLeft = (text               ) => portingOpen(text).length;
const PORT_ADDRESS_ITEMS = ["Point the production Shopify app at the Platform", "Webhook subscriptions still deliver to Gadget", "No dev Shopify app config", "The dev app's address", "Dev webhook subscriptions"];
const PORT_DEV_NAME_ITEM = "Name the dev Shopify app";
const portAddressItem = (line        , flags          ) =>
  /#port-shopify-config\)\)\s*$/.test(line) && [...PORT_ADDRESS_ITEMS, ...(flags.includes("--dev-name") ? [PORT_DEV_NAME_ITEM] : [])].some((t) => line.includes(`**${t}**`));
const shellWord = (w        ) => (/^[A-Za-z0-9_@%+=:,./-]+$/.test(w) ? w : `'${w.replaceAll("'", `'\\''`)}'`);
const PORT_DEV_NAME_KIT = "0.21.0";
function kitAtLeast(version               , min        )          {
  const parse = (v        ) => /^(\d+)\.(\d+)\.(\d+)(-\S+)?$/.exec(v);
  const a = version ? parse(version) : null;
  const b = parse(min) ;
  if (!a) return false;
  for (let i = 1; i <= 3; i++) if (Number(a[i]) !== Number(b[i])) return Number(a[i]) > Number(b[i]);
  return !a[4];
}
const devNameOk = (x         )              => typeof x === "string" && /^[^\s\p{Cc}](?:[^\p{Cc}\p{Zl}\p{Zp}]{0,98}[^\s\p{Cc}])?$/u.test(x);
function portAddressArgs(port     , prod               , kit               )           {
  const v = (x         , re        ) => (typeof x === "string" && re.test(x) ? x : null);
  const topic = /^[a-z][a-z0-9]{2,19}-shopify-[a-z0-9]{8,32}$/;
  const prodTopic = v(port?.pubsubTopic, topic);
  const platformId = prodTopic ? null : v(prod, /^[a-z][a-z0-9]{2,19}$/);
  const devClient = v(port?.devClientId, /^[a-f0-9]{32}$/);
  const devUrl = v(port?.devUrl, /^https:\/\/[^/\s]+$/);
  const devTopic = v(port?.devPubsubTopic, topic);
  return [
    ...(prodTopic ? ["--pubsub-topic", prodTopic] : platformId ? ["--platform-id", platformId] : []),
    ...(devClient ? ["--dev-client-id", devClient] : []),
    ...(devClient && devUrl ? ["--dev-url", devUrl] : []),
    ...(devClient && devTopic ? ["--dev-pubsub-topic", devTopic] : []),
    ...(devClient && devNameOk(port?.devName) && kitAtLeast(kit, PORT_DEV_NAME_KIT) ? ["--dev-name", port.devName] : []),
  ];
}
function autoPlanOf(m     , steps       , until                     , o                 )                                                                   {
  const name = tx(m.name);
  const out                                                                   = [];
  for (const st of steps) {
    const step = tx(st.step)                ;
    if (!AUTO_STEPS.includes(step)) continue;
    if (st.state === "done") {
      if (step === "cutover") out.push({ step: "billing", state: "-", runs: `reads ${tx(m.apps?.prod)}'s billing; starts nothing`, stops: [AUTO_STOP_TITLE.billing] });
      if (step === until) break;
      continue;
    }
    const p = (runs        , ...stops                ) => out.push({ step, state: tx(st.state), runs, stops: stops.map((k) => AUTO_STOP_TITLE[k]) });
    switch (step) {
      case "assess":
        p(`the Kit's assess on ${o.dir}, then glow migrate record ${name} assess (exit 4 if the Kit cannot move something)`);
        break;
      case "survey":
        p("nothing: a Platform operator surveys the Client's Shopify app", "person");
        break;
      case "port":
        p(`the Kit's port on ${o.dir}, on the branch ${autoPortBranch(name)}, and a pull request in ${tx(m.repo)} it never merges`, "gadget-key", "port");
        break;
      case "provision":
        p(`glow migrate provision ${name}`, "partner-link", "owner");
        break;
      case "key":
        p("nothing: the production key is made in Gadget and typed by a person, before the cutover", "gadget-key");
        break;
      case "settings":
        p(`glow migrate settings ${name} (with the assess inventory when the list is not uploaded yet)`, "settings");
        break;
      case "rehearse":
        p(`glow migrate rehearse ${name} --dir ${o.dir}`, "gadget-key", "settings", "customer-data", "install");
        break;
      case "cutover":
        p(`glow migrate cutover ${name} --plan-only: the checks and the plan, never the go`, "go");
        out.push({ step: "billing", state: "-", runs: `reads the production App's billing; starts nothing`, stops: [AUTO_STOP_TITLE.billing] });
        break;
      case "finish":
        p(`glow migrate finish ${name}: the checklist, as status`);
        break;
    }
    if (step === until) break;
  }
  return out;
}
function autoLines(o             , plan                                )           {
  if (plan) {
    return [
      `The plan for ${clean(o.move)} from where its record stands. Nothing was run.`,
      ...table([["STEP", "STATE", "RUNS", "MAY STOP FOR"], ...plan.map((p) => [clean(p.step), clean(p.state), clean(p.runs), p.stops.map(clean).join("; ") || "-"])]),
      "glow migrate auto never gives the go, types a key or a value, merges the port's pull request, starts a subscription or deploys.",
    ];
  }
  const l = o.ran.map((r) => `${clean(r.step)}: ${clean(r.line)} (exit ${r.exit})`);
  if (o.failed) {
    l.push(`Failed: ${clean(o.failed.step)}, ${clean(o.failed.command)}, exit ${o.failed.exit}. Its own output:`, ...o.failed.output.map((x) => `  ${clean(x)}`));
    l.push("Nothing after it was run. Fix what it says, then run glow migrate auto again: it carries on from the Move's record.");
  } else if (o.stop) {
    const w = o.stop;
    l.push(`Stop: ${clean(w.title)} (${clean(w.step)}). Waiting on ${clean(w.who)}: ${clean(w.what)}`);
    if (w.command) l.push(`  ${clean(w.command)}`);
    if (w.page) l.push(`  ${clean(w.page)}`);
    for (const a of w.also) l.push(`  Also waiting on ${clean(a.who)}: ${clean(a.what)}${a.command ? `\n    ${clean(a.command)}` : ""}${a.page ? `\n    ${clean(a.page)}` : ""}`);
    l.push(`Run glow migrate auto ${clean(o.move)} again once that is done: it carries on from the Move's record.`);
  } else if (o.reached) l.push(`Reached ${clean(o.reached)}: stopped there, as --until asked.`);
  else if (o.finished) l.push(`The Move ${clean(o.move)} is finished.`);
  return l;
}
async function migrateAuto(c     )                  {
  if (c.args.rest !== null || c.args.positionals.length !== 1) throw usage(AUTO_USAGE);
  const move = c.args.positionals[0];
  if (!MOVE_NAME_ARG.test(move)) throw usage(`${clean(move)} is not a Move's name. ${AUTO_USAGE}`);
  for (const f of ["name", "store", "planned", "source-plan", "subscriptions"]) notAKey(flag(c.args, f), "a flag's value");
  const untilFlag = flag(c.args, "until");
  if (untilFlag !== undefined && !(AUTO_STEPS                     ).includes(untilFlag)) throw usage(`--until is a step of the Move: ${AUTO_STEPS.join(", ")}.`);
  const until = (untilFlag ?? null)                       ;
  const plan = flag(c.args, "plan");
  if (plan !== undefined && !["starter", "standard", "business"].includes(plan)) throw usage("--plan is starter, standard or business: the production App's plan, given to glow migrate provision.");
  const dir = flag(c.args, "dir") ?? process.cwd();
  const kitDir = flag(c.args, "kit");
  const api = c.api();
  const out              = { move, ran: [], stop: null, failed: null, reached: null, finished: false, exit: 0 };
  const status = async () => api.ok("GET", `/moves/${move}`);
  if (has(c.args, "dry-run")) {
    const b = await status();
    const p = autoPlanOf(b.move ?? {}, Array.isArray(b.steps) ? b.steps : [], until, { dir });
    print(c, { ...out, dryRun: true, plan: p }, () => autoLines(out, p));
    return 0;
  }
  const end = (code        ) => {
    out.exit = code;
    print(c, out, () => autoLines(out));
    return code;
  };
  const stop = (kind              , step        , w          , also             = []) => {
    out.stop = { kind, title: AUTO_STOP_TITLE[kind], step, ...w, also };
    return end(6);
  };
  const failed = (step        , command        , exit        , output          ) => {
    out.failed = { step, command, exit, output: output.slice(-60) };
    return end(exit || 1);
  };
  const step = async (name        , argv          , line                                                        , base         ) => {
    const r = await autoCommand(c, argv, base);
    out.ran.push({ step: name, command: `glow ${argv.join(" ")}`, exit: r.code, line: line(r) });
    return r;
  };
  const record = async (name        , state                               , where        , digest               , note               ) => {
    const argv = ["migrate", "record", move, name, state, "--where", where.slice(0, 300), ...(digest ? ["--digest", digest] : []), ...(note ? ["--note", note.slice(0, 500)] : [])];
    const r = await autoCommand(c, argv);
    if (r.code !== 0) return failed(name, `glow ${argv.join(" ")}`, r.code, [...r.err, ...r.out]);
    return null;
  };
  const checkout = async (m     )                                              => {
    const url = await autoExec(c, "git", ["-C", dir, "config", "--get", "remote.origin.url"], dir);
    const want = tx(m.repo).toLowerCase();
    const got = (url.out[0] ?? "").trim().toLowerCase().replace(/\.git$/, "");
    if (url.code !== 0 || !(got.endsWith(`github.com/${want}`) || got.endsWith(`github.com:${want}`)))
      return { code: failed("checkout", `git -C ${dir} config --get remote.origin.url`, 2, [`${dir} is not a checkout of ${tx(m.repo)} (its origin is ${got || "not set"}). Give --dir <a checkout of ${tx(m.repo)}>.`]) };
    const head = await autoExec(c, "git", ["-C", dir, "rev-parse", "HEAD"], dir);
    return { sha: (head.out[0] ?? "").trim() };
  };
  const autoTypes = async (m     )                                               => {
    const dev = tx(m.apps?.dev);
    if (!APP_ARG.test(dev)) return { code: failed("port", `glow migrate status ${move}`, 1, [`${move} has no Dev App yet, and the port's type snapshot is taken on it. Provision comes first.`]) };
    const info = await api.call("GET", `/moves/${move}/rehearsal`);
    if (info.status < 200 || info.status >= 300) return { code: failed("port", `GET /moves/${move}/rehearsal`, 1, [clean(info.body?.message ?? `HTTP ${info.status}`)]) };
    let base        ;
    try {
      base = (await settingsApi(c, info.body ?? {}, "dev", dev)).base;
    } catch (e) {
      return { code: failed("port", `glow migrate run ${dev} types`, 1, [e instanceof Error ? e.message : String(e)]) };
    }
    const argv = ["migrate", "run", dev, "types"];
    const r = await step("port", argv, (r) => (r.code === 0 ? "took the Source's type snapshot" : r.code === 6 ? "the type snapshot waits on a person" : "the type snapshot did not finish"), base);
    if (r.code === 6 && r.json?.stopped) {
      const w = r.json.waitingOn;
      const kind               = /\bmigrate key set\b/.test(tx(w?.command)) ? "gadget-key" : OWNER_WHO.test(tx(w?.who)) ? "owner" : "person";
      return { code: stop(kind, "port", { ...autoWait(w, tx(r.json.message)), command: keyOnApi(w?.command ? tx(w.command) : null, base) }) };
    }
    const run = tx(r.json?.run?.id);
    if (r.code !== 0 || !MIGRATE_RUN_ID.test(run)) return { code: failed("port", `glow ${argv.join(" ")}`, r.code || 1, [...r.err, ...r.out]) };
    const rep = await autoCommand(c, ["migrate", "runs", dev, run, "--report"], base);
    const report = rep.json?.report;
    if (rep.code !== 0 || !report || typeof report !== "object" || typeof report.models !== "object")
      return { code: failed("port", `glow migrate runs ${dev} ${run} --report`, rep.code || 1, [`${run} completed, but its report is not a type snapshot.`, ...rep.err]) };
    return { text: `${JSON.stringify(report, null, 2)}\n` };
  };
  let kitNamed                                            ;
  const kitName = async () => (kitNamed === undefined ? (kitNamed = autoKitName(await api.ok("GET", `/moves/${move}/rehearsal`))) : kitNamed);
  const kitCandidates = (kit                                             ) =>
    (kitDir ? [kitDir, dir] : [dir]).flatMap((d) => kit.names.flatMap((pkg) => [{ root: d, pkg }, { root: join(d, "node_modules", pkg), pkg }]));
  const kitFor = async (sub                   , stepName        )                                                                        => {
    const kit = await kitName();
    if (!kit) return { code: failed(stepName, `the Kit's ${sub}`, 3, ["The Platform did not name the Kit this step runs; nothing was run."]) };
    const candidates = kitCandidates(kit);
    const found = autoKitWith(kit.bin, candidates, sub);
    if (!found)
      return {
        code: failed(stepName, `${kit.bin} ${sub}`, 3, [
          `No Kit with ${sub} was found (looked for ${kit.names.join(" or ")} in ${[...new Set(candidates.map((c) => c.root))].join(", ")}). ${sub} comes in a Kit later than the one the Platform pins${kit.pinned ? ` (${kit.pinned})` : ""}.`,
          `Give --kit <a folder with that Kit>, or run ${kit.bin} ${sub} yourself and record it with glow migrate record ${move} ${stepName} done --where <where its report is>. Nothing was run.`,
        ]),
      };
    return { entry: found.entry, version: found.version };
  };
  const portKitVersion = async () => {
    const kit = await kitName();
    return kit ? (autoKitWith(kit.bin, kitCandidates(kit), "port")?.version ?? null) : null;
  };
  const sha256 = (b                 ) => `sha256:${createHash("sha256").update(b).digest("hex")}`;
  const lastRun = new Map                ();
  for (let round = 0; round < AUTO_MAX_ROUNDS; round++) {
    const b = await status();
    const m = b.move ?? {};
    const steps        = Array.isArray(b.steps) ? b.steps : [];
    const at = (n        ) => steps.find((x) => x.step === n) ?? null;
    if (until && at(until)?.state === "done") {
      out.reached = until;
      return end(0);
    }
    const next = steps.find((x) => x.state !== "done") ?? null;
    const name = tx(next?.step);
    if (next && lastRun.get(name) === 0 && !["port", "cutover", "finish"].includes(name))
      return failed(name, out.ran.filter((r) => r.step === name).at(-1)?.command ?? name, 1, [`${name}'s command ended 0, but the Move does not record ${name} as done (it is ${tx(next.state)}). Read glow migrate status ${move}.`]);
    if (next?.state === "failed" && !["assess", "port", "key"].includes(name)) {
      return failed(name, tx(next.command) || `glow migrate status ${move}`, 1, [
        `${tx(next.title) || name} failed${next.at ? ` (${when(next.at)}${next.by ? `, ${tx(next.by)}` : ""})` : ""}${next.note ? `: ${tx(next.note)}` : "."}`,
        `glow migrate auto does not run a step that failed, nor anything after it. Fix it, then run ${tx(next.command) || "its command"} yourself; auto carries on once the Move records it done.`,
      ]);
    }
    if (!next || name === "finish") {
      const cut = at("cutover");
      const prod = tx(m.apps?.prod);
      if (cut?.state === "done" && APP_ARG.test(prod)) {
        const r = await api.call("GET", `/apps/${prod}/billing`);
        const bill = r.body ?? {};
        const live = r.status >= 200 && r.status < 300 && (bill.billingMode === "external" || (typeof bill.subscription === "string" && bill.subscription));
        out.ran.push({ step: "billing", command: `glow billing status ${prod}`, exit: live ? 0 : 6, line: live ? `${prod} is billed (${bill.billingMode === "external" ? "invoice-billed" : tx(bill.subscription)})` : `${prod} has no subscription yet` });
        if (!live)
          return stop("billing", "billing", {
            who: "the Platform's owner",
            what: `start ${prod}'s subscription now that it serves its merchants. glow migrate auto never starts one: it charges the Client's card, so it is the owner's alone.${r.status >= 300 ? ` (This session could not read ${prod}'s billing: ${clean(r.body?.message ?? `HTTP ${r.status}`)}.)` : ""}`,
            command: `glow billing subscribe ${prod}`,
            page: null,
          });
      }
      if (!next) {
        out.finished = true;
        return end(0);
      }
    }
    if (!next) break;
    lastRun.set(name, -1);
    switch (name                ) {
      case "assess": {
        const co = await checkout(m);
        if ("code" in co) return co.code;
        const k = await kitFor("assess", "assess");
        if ("code" in k) return k.code;
        const r = await autoExec(c, process.execPath, [k.entry, "assess", dir], dir);
        const cmd = `the Kit's assess ${dir}`;
        const outDir = autoAssessOut((await kitName()) .bin);
        out.ran.push({ step: "assess", command: cmd, exit: r.code ?? 1, line: r.code === 0 ? "the Kit can move it" : r.code === 4 ? "the Kit found something it does not support" : "ended badly" });
        const inv = readText(join(dir, outDir, "inventory.json"));
        const where = `${tx(m.repo)} at ${co.sha.slice(0, 12)}: ${join(outDir, "report.md")}`;
        if (r.code === 0 && inv !== null) {
          const e = await record("assess", "done", where, sha256(inv), null);
          if (e !== null) return e;
          lastRun.set(name, 0);
          continue;
        }
        if (r.code === 4) {
          const e = await record("assess", "failed", where, inv === null ? null : sha256(inv), `not supported by the Kit: read ${join(outDir, "report.md")} in the checkout`);
          if (e !== null) return e;
        }
        return failed("assess", cmd, r.code ?? 1, [...(r.error ? [`could not start: ${r.error}`] : []), ...r.all, ...(r.code === 0 ? [`It wrote no ${join(outDir, "inventory.json")}.`] : [])]);
      }
      case "survey":
      case "key": {
        const w = next.waitingOn ?? { who: "a Platform operator", command: next.command, page: null };
        const what =
          name === "key"
            ? `the rehearsal has passed, and the cutover needs the production key: make a system-admin key for ${tx(m.sourceApp)}'s production environment in Gadget's editor and type it at the hidden prompt (or on an Invitation page). Nobody else may see it.${next.note ? ` ${tx(next.note)}` : ""}`
            : tx(next.note ?? next.title ?? "survey the Client's Shopify app and record it on the Move");
        return stop(name === "key" ? "gadget-key" : "person", name, autoWait(w, what));
      }
      case "port": {
        const co = await checkout(m);
        if ("code" in co) return co.code;
        const repo = tx(m.repo);
        const branch = autoPortBranch(move);
        const gh = async (args          ) => autoExec(c, "gh", args, dir);
        const git = async (...args          ) => autoExec(c, "git", ["-C", dir, ...args], dir);
        const view = await gh(["repo", "view", repo, "--json", "defaultBranchRef"]);
        let def = "";
        try {
          def = tx(JSON.parse(view.out.join("\n")).defaultBranchRef?.name);
        } catch {}
        if (view.code !== 0 || !def) return failed("port", `gh repo view ${repo}`, view.code || 1, [...(view.error ? [`gh could not start: ${view.error}`] : []), ...view.all]);
        if (def === branch) return failed("port", `gh repo view ${repo}`, 1, [`${repo}'s default branch is ${branch}, the port's own branch: nothing is pushed to a default branch.`]);
        const listed = await gh(["pr", "list", "--repo", repo, "--head", branch, "--state", "all", "--json", "url,state,mergeCommit"]);
        let prs        = [];
        try {
          prs = JSON.parse(listed.out.join("\n"));
        } catch {}
        if (listed.code !== 0 || !Array.isArray(prs)) return failed("port", `gh pr list --repo ${repo} --head ${branch}`, listed.code || 1, listed.all);
        const pr = prs.find((p) => p.state === "OPEN") ?? prs.find((p) => p.state === "MERGED") ?? prs[0] ?? null;
        const finish = `${branch}-finish`;
        const porting = async (ref        ) => {
          if ((await git("fetch", "--quiet", "origin", ref)).code !== 0) return null;
          const r = await git("show", `origin/${ref}:PORTING.md`);
          return r.code === 0 ? r.out.join("\n") : null;
        };
        let addressed                  = null;
        const addresses = async () => {
          if (addressed) return addressed;
          const r = await api.call("GET", `/moves/${move}/rehearsal`);
          return (addressed = r.status >= 200 && r.status < 300 ? portAddressArgs(r.body?.port, m.apps?.prod ? tx(m.apps.prod) : null, await portKitVersion()) : []);
        };
        const unaddressed = async (text               , url        , on                                    )                         => {
          const open = portingOpen(text);
          if (!open.length) return null;
          const flags = await addresses();
          const bin = (await kitName())?.bin;
          if (!flags.length || !bin || !open.every((l) => portAddressItem(l, flags))) return null;
          const cmd = `npx ${bin} port . ${flags.map(shellWord).join(" ")}`;
          const what = `the ${open.length} item(s) left in PORTING.md are the Shopify configs' addresses${flags.includes("--dev-name") ? " and the dev Shopify app's name" : ""}, which the port was not given then and provisioning has made since.`;
          return stop("port", "port", {
            who: "an agent (or the App's developer), then the App's maintainer",
            what: on.fresh
              ? `${what} On a new branch from the default branch (${def}), ${on.branch}, run ${cmd} in the App's checkout, tick the items it resolved, push that branch and open a pull request into ${def}: the App's maintainer reviews and merges it (glow migrate auto never merges, and nothing is pushed to ${def}).`
              : `${what} On the branch ${on.branch}, run ${cmd} in the App's checkout, tick the items it resolved and push. Then the App's maintainer reviews and merges ${url}: glow migrate auto never merges it.`,
            command: on.fresh ? `git switch -c ${on.branch} origin/${def} && ${cmd}` : `git fetch origin ${on.branch} && git switch ${on.branch} && git merge --ff-only origin/${on.branch} && ${cmd}`,
            page: url,
          });
        };
        const left = (n        , url        , on = branch) =>
          stop("port", "port", {
            who: n ? "an agent (or the App's developer), then the App's maintainer" : "the App's maintainer",
            what: n
              ? `finish the ${n} item(s) left in PORTING.md on the branch ${on}, each with its file and line: tick each one done and push. Then the App's maintainer reviews and merges ${url}: glow migrate auto never merges it.`
              : `review and merge ${url}${on === branch ? ", the port" : `, which finishes the items the port left open`}: glow migrate auto never merges it.`,
            command: n ? "PORTING.md, in the App's checkout" : null,
            page: url,
          });
        const noteLeft = async (where        , text               , note        ) => {
          if (tx(next.note) === note) return;
          const argv = ["migrate", "record", move, "port", "waiting", "--where", where.slice(0, 300), ...(text === null ? [] : ["--digest", sha256(text)]), "--note", note.slice(0, 500)];
          const r = await autoCommand(c, argv);
          if (r.code !== 0) out.ran.push({ step: "port", command: `glow ${argv.join(" ")}`, exit: r.code, line: "the port's count of items left was not recorded" });
        };
        const mergedOpen = async (n        , text        , url        , at               ) => {
          const read = at ? `on ${def} at ${at.slice(0, 12)}` : `at the merge commit of ${url} (PORTING.md could not be read on ${def})`;
          const listed = await gh(["pr", "list", "--repo", repo, "--head", finish, "--state", "open", "--json", "url,state"]);
          let fu                = null;
          try {
            const found = (JSON.parse(listed.out.join("\n"))         ).find((p) => p?.state === "OPEN");
            if (found && /^https:\/\/\S+$/.test(tx(found.url))) fu = tx(found.url);
          } catch {
            fu = "";
          }
          if (listed.code !== 0 || fu === "") return failed("port", `gh pr list --repo ${repo} --head ${finish}`, listed.code || 1, listed.all);
          if (fu) {
            const ft = await porting(finish);
            if (ft === null)
              return failed("port", `git show origin/${finish}:PORTING.md`, 1, [
                `${url} was merged with ${n} item(s) open in PORTING.md ${read}, and the pull request ${fu} that finishes them is open, but its PORTING.md could not be read on the branch ${finish}, so nothing shows what is left on it. The port is not recorded done and nothing after it runs.`,
                `Check that the branch ${finish} carries PORTING.md and that this checkout can fetch ${repo}, then run glow migrate auto again.`,
              ]);
            const k = portingLeft(ft);
            if (!k) return left(0, fu, finish);
            const addr = await unaddressed(ft, fu, { branch: finish, fresh: false });
            if (addr !== null) return addr;
            return stop("port", "port", {
              who: "an agent (or the App's developer), then the App's maintainer",
              what: `the port ${url} was merged with items open, and ${n} are still open in PORTING.md ${read}. The pull request ${fu} on the branch ${finish} finishes them and has ${k} left: finish them there, each with its file and line, tick each one done and push. Then the App's maintainer reviews and merges ${fu}: glow migrate auto never merges it.`,
              command: "PORTING.md, in the App's checkout",
              page: fu,
            });
          }
          const addr = await unaddressed(text, url, { branch: finish, fresh: true });
          if (addr !== null) return addr;
          return stop("port", "port", {
            who: "an agent (or the App's developer), then the App's maintainer",
            what: `the port ${url} was merged with items open, and ${n} are still open in PORTING.md ${read}, each with its file and line. Finish them on a new branch from ${def}, ${finish}: tick each one done, push that branch and open a pull request into ${def}. The App's maintainer reviews and merges it: glow migrate auto never merges, and nothing is pushed to ${def}.`,
            command: `git switch -c ${finish} origin/${def}`,
            page: url,
          });
        };
        if (pr?.state === "MERGED") {
          const oid = /^[0-9a-f]{40}$/.test(tx(pr.mergeCommit?.oid)) ? tx(pr.mergeCommit.oid) : null;
          let text                = null;
          if (oid) {
            await git("fetch", "--quiet", "origin", def);
            const r = await git("show", `${oid}:PORTING.md`);
            if (r.code === 0) text = r.out.join("\n");
          }
          text ??= await porting(branch);
          if (text === null)
            return failed("port", `git show ${oid ?? `origin/${branch}`}:PORTING.md`, 1, [
              `${tx(pr.url)} is merged, but its PORTING.md could not be read${oid ? ` at its merge commit ${oid.slice(0, 12)}` : ""} or on the branch ${branch}, so nothing shows the items in it were finished. The port is not recorded done and nothing after it runs.`,
              `Check that the merged pull request carries PORTING.md and that this checkout can fetch ${repo}, then run glow migrate auto again.`,
            ]);
          const n = portingLeft(text);
          if (!n) {
            const e = await record("port", "done", tx(pr.url), sha256(text), "merged; PORTING.md has no item left");
            if (e !== null) return e;
            out.ran.push({ step: "port", command: `gh pr list --repo ${repo} --head ${branch}`, exit: 0, line: `${tx(pr.url)} is merged with nothing left in PORTING.md` });
            lastRun.set(name, 0);
            continue;
          }
          let at                = null;
          let head                = null;
          if ((await git("fetch", "--quiet", "origin", def)).code === 0) {
            const sha = (await git("rev-parse", "--verify", "--quiet", `refs/remotes/origin/${def}^{commit}`)).out[0]?.trim() ?? "";
            const r = /^[0-9a-f]{40}$/.test(sha) ? await git("show", `${sha}:PORTING.md`) : null;
            if (r?.code === 0) [at, head] = [sha, r.out.join("\n")];
          }
          if (at !== null && head !== null) {
            const where = `https://github.com/${repo}/blob/${at}/PORTING.md`;
            const m2 = portingLeft(head);
            if (!m2) {
              const e = await record("port", "done", where, sha256(head), `${tx(pr.url)} was merged with ${n} item(s) open; PORTING.md on ${def} at ${at.slice(0, 12)} has no item left`);
              if (e !== null) return e;
              out.ran.push({ step: "port", command: `git show origin/${def}:PORTING.md`, exit: 0, line: `${tx(pr.url)} was merged with ${n} item(s) open, and ${def} at ${at.slice(0, 12)} has nothing left in PORTING.md` });
              lastRun.set(name, 0);
              continue;
            }
            await noteLeft(where, head, `${m2} item(s) left in PORTING.md on ${def} at ${at.slice(0, 12)}; ${tx(pr.url)} was merged with ${n} open`);
            return mergedOpen(m2, head, tx(pr.url), at);
          }
          await noteLeft(tx(pr.url), text, `${n} item(s) left in PORTING.md at the merge commit of ${tx(pr.url)}; PORTING.md could not be read on ${def}`);
          return mergedOpen(n, text, tx(pr.url), null);
        }
        if (pr?.state === "OPEN") {
          const text = await porting(branch);
          const n = portingLeft(text);
          out.ran.push({ step: "port", command: `gh pr list --repo ${repo} --head ${branch}`, exit: 6, line: `${tx(pr.url)} is open, ${n} item(s) left in PORTING.md on the branch ${branch}` });
          if (text !== null) await noteLeft(tx(pr.url), text, `${n} item(s) left in PORTING.md on the branch ${branch}`);
          return (n ? await unaddressed(text, tx(pr.url), { branch, fresh: false }) : null) ?? left(n, tx(pr.url));
        }
        if (pr)
          return stop("port", "port", {
            who: "the App's maintainer",
            what: `the port's pull request ${tx(pr.url)} was closed without a merge. Reopen it, or delete the branch ${branch} in ${repo} for glow migrate auto to port again.`,
            command: null,
            page: tx(pr.url),
          });
        const k = await kitFor("port", "port");
        if ("code" in k) return k.code;
        let types                                               = REHEARSE_TYPES.filter((f) => existsSync(join(dir, f))).map((file) => ({ file, text: null }))[0] ?? null;
        if (!types) {
          const got = await autoTypes(m);
          if ("code" in got) return got.code;
          types = { file: "types.json", text: got.text };
        }
        const own = `.${(await kitName()) .bin}`;
        const dirty = (await git("status", "--porcelain")).out.filter((l) => l.trim() && !l.slice(3).startsWith(`${own}/`));
        if (dirty.length) return failed("port", `git -C ${dir} status`, 1, [`The checkout has changes of its own, which the port's commit would take with it. Commit or set them aside first:`, ...dirty.slice(0, 20)]);
        const cur = (await git("rev-parse", "--abbrev-ref", "HEAD")).out[0]?.trim();
        if (cur !== branch) {
          const sw = await git("switch", "-c", branch);
          if (sw.code !== 0) {
            const again = await git("switch", branch);
            if (again.code !== 0) return failed("port", `git switch -c ${branch}`, again.code ?? 1, [...sw.all, ...again.all]);
          }
        }
        if (types.text !== null) writeFileSync(join(dir, types.file), types.text);
        const args = [k.entry, "port", dir, "--types", types.file, ...(m.shopify?.clientId ? ["--client-id", tx(m.shopify.clientId)] : []), ...(m.apps?.prod ? ["--app", tx(m.apps.prod)] : []), ...(await addresses())];
        const r = await autoExec(c, process.execPath, args, dir);
        out.ran.push({ step: "port", command: `the Kit's port ${dir}`, exit: r.code ?? 1, line: r.code === 0 ? "wrote the mechanical edits and PORTING.md" : "ended badly" });
        if (r.code !== 0) return failed("port", `the Kit's port ${dir}`, r.code ?? 1, [...(r.error ? [`could not start: ${r.error}`] : []), ...r.all]);
        const add = await git("add", "-A");
        if (add.code !== 0) return failed("port", "git add -A", add.code ?? 1, add.all);
        const keep = await git("rm", "-r", "--cached", "--quiet", "--ignore-unmatch", "--", own);
        if (keep.code !== 0) return failed("port", `git rm --cached ${own}`, keep.code ?? 1, keep.all);
        if ((await git("diff", "--cached", "--quiet")).code === 0) return failed("port", `the Kit's port ${dir}`, 1, ["The port changed nothing, so there is nothing to propose. Read PORTING.md in the checkout."]);
        const commit = await git("commit", "--quiet", "-m", `Port to the Kit for the Move ${move}`, "-m", "The mechanical half of the move, written by the Kit's port. PORTING.md lists what is left, each with its file and line.");
        if (commit.code !== 0) return failed("port", "git commit", commit.code ?? 1, commit.all);
        const push = await git("push", "--quiet", "origin", `HEAD:refs/heads/${branch}`);
        if (push.code !== 0) return failed("port", `git push origin ${branch}`, push.code ?? 1, push.all);
        const text = readText(join(dir, "PORTING.md"));
        const n = portingLeft(text);
        const made = await gh([
          "pr", "create", "--repo", repo, "--head", branch, "--base", def,
          "--title", `Port to the Kit for the Move ${move}`,
          "--body", `The mechanical half of the move, written by the Kit's port. PORTING.md lists the ${n} item(s) left, each with its file and line: an agent finishes them on this branch, and a person reviews and merges it. glow migrate auto opened it and never merges it.`,
        ]);
        const url = made.out.map((l) => l.trim()).filter((l) => /^https:\/\/\S+$/.test(l)).at(-1);
        if (made.code !== 0 || !url) return failed("port", `gh pr create --repo ${repo} --head ${branch}`, made.code || 1, made.all);
        out.ran.push({ step: "port", command: `gh pr create --repo ${repo} --head ${branch} --base ${def}`, exit: 0, line: `opened ${url}` });
        const e = await record("port", "waiting", url, text === null ? null : sha256(text), `${n} item(s) left in PORTING.md on the branch ${branch}`);
        if (e !== null) return e;
        return left(n, url);
      }
      case "provision": {
        const argv = ["migrate", "provision", move, ...(flag(c.args, "name") !== undefined ? ["--name", flag(c.args, "name") ] : []), ...(plan ? ["--plan", plan] : [])];
        const r = await step("provision", argv, (r) => (r.code === 0 ? "the App pair is made" : r.code === 6 ? `waiting at ${tx(r.json?.step)}` : "stopped"));
        if (r.code === 6) {
          const stops        = Array.isArray(r.json?.stops) ? r.json.stops : [];
          const [first, ...rest] = stops.map((x) => autoWait(x));
          const kind               = r.json?.step === "link" ? "partner-link" : stops.length && stops.every((x) => OWNER_WHO.test(tx(x.who))) ? "owner" : "person";
          return stop(kind, "provision", first ?? autoWait(null, tx(r.json?.message)), rest);
        }
        if (r.code !== 0) return failed("provision", `glow ${argv.join(" ")}`, r.code, [...r.err, ...r.out, ...(/name_required|plan_required/.test(r.err.join(" ")) ? [`Give glow migrate auto ${move} --name "<Name>" --plan starter|standard|business for the first provision.`] : [])]);
        lastRun.set(name, 0);
        continue;
      }
      case "settings": {
        const kit = next.state === "not-started" ? await kitName() : null;
        const inv = kit ? join(dir, autoAssessOut(kit.bin), "inventory.json") : null;
        const argv = ["migrate", "settings", move, ...(inv && existsSync(inv) ? ["--inventory", inv] : [])];
        const r = await step("settings", argv, (r) => (r.code === 0 ? "every name has its value" : r.code === 6 ? "values still to enter" : "stopped"));
        if (r.code === 6) return stop("settings", "settings", autoWait(r.json?.next, tx(r.json?.next?.line ?? next.note)));
        if (r.code !== 0) return failed("settings", `glow ${argv.join(" ")}`, r.code, [...r.err, ...r.out]);
        lastRun.set(name, 0);
        continue;
      }
      case "rehearse": {
        const store = flag(c.args, "store");
        const argv = ["migrate", "rehearse", move, "--dir", dir, ...(store ? ["--store", store] : []), ...(has(c.args, "customer-data-requested") ? ["--customer-data-requested"] : [])];
        const r = await step("rehearse", argv, (r) => (r.code === 0 ? "passed, recorded on the Move" : r.code === 6 ? "stopped for a person" : "did not pass"));
        if (r.code === 6) {
          const res = r.json?.result ?? {};
          const w = autoWait(res, tx(res.why));
          const kind               = /--customer-data-requested/.test(tx(res.command))
            ? "customer-data"
            : /\bmigrate key set\b/.test(tx(res.command))
              ? "gadget-key"
            : /hidden prompt|settings/.test(tx(res.who) + tx(res.command))
              ? "settings"
              : /development store/.test(tx(res.who)) && /Install the App/.test(tx(res.why))
                ? "install"
                : OWNER_WHO.test(tx(res.who)) || /\bthe owner\b/.test(tx(res.who))
                  ? "owner"
                  : "person";
          if (kind === "customer-data") w.command = `glow migrate auto ${move} --customer-data-requested (once it is requested)`;
          return stop(kind, "rehearse", w);
        }
        if (r.code !== 0) return failed("rehearse", `glow ${argv.join(" ")}`, r.code, [...r.err, ...r.out]);
        lastRun.set(name, 0);
        continue;
      }
      case "cutover": {
        const st = await api.ok("GET", `/moves/${move}/cutover`);
        const owner = (more        ) => ({
          who: "the Platform's owner, in a terminal, signed in as themselves",
          what: more,
          command: `glow migrate cutover ${move}${flag(c.args, "planned") ? ` --planned ${flag(c.args, "planned")}` : " --planned <file>"} --dir ${dir}`,
          page: null,
        });
        if (st.go) {
          out.ran.push({ step: "cutover", command: `GET /moves/${move}/cutover`, exit: 6, line: `the go was given (${tx(st.go.by)}, ${when(st.go.at)}): the sitting is the owner's` });
          return stop("go", "cutover", owner(`the go was given; the sitting after it is the owner's to carry on (${tx(st.line)}). glow migrate auto runs nothing after the go, and never the release that points Shopify at the Platform.`));
        }
        const argv = ["migrate", "cutover", move, "--plan-only", "--dir", dir];
        for (const f of ["planned", "source-plan", "subscriptions"]) if (flag(c.args, f) !== undefined) argv.push(`--${f}`, flag(c.args, f) );
        const r = await step("cutover", argv, (r) => (r.json?.ready === true ? `ready: the plan ${tx(r.json?.plan?.digest)} is printed` : "not ready"));
        if (r.code === 6 && r.json?.ready === true)
          return stop("go", "cutover", owner(`the sitting is ready and its plan is printed (glow migrate cutover ${move} --plan-only shows it again). The go is the owner's alone: they read the plan and type the go at the terminal. glow migrate auto never gives it.`));
        if (r.code === 6) {
          const bad        = (Array.isArray(r.json?.plan?.checks) ? r.json.plan.checks : []).filter((x     ) => !x.ok);
          const [first, ...rest] = bad.map((x) => autoWait({ who: x.who ?? "the operator", command: x.command }, `${tx(x.name)}: ${tx(x.line)}`));
          const kind               = bad.length && bad.every((x) => OWNER_WHO.test(tx(x.who))) ? "owner" : "person";
          return stop(kind, "cutover", first ?? autoWait(null, "the sitting is not ready; glow migrate cutover --plan-only says why"), rest);
        }
        if (r.code !== 0) return failed("cutover", `glow ${argv.join(" ")}`, r.code, [...r.err, ...r.out]);
        lastRun.set(name, 0);
        continue;
      }
      case "finish": {
        const argv = ["migrate", "finish", move];
        const r = await step("finish", argv, (r) => tx(r.json?.line) || (r.code === 0 ? "finished" : "waiting"));
        if (r.code === 0) {
          out.finished = true;
          return end(0);
        }
        if (r.code === 6) {
          const items        = Array.isArray(r.json?.items) ? r.json.items : [];
          const waits = items.filter((i) => i.state === "waiting").map((i) => autoWait(i.waitingOn ?? { who: "time: nobody can hurry it" }, `${tx(i.item)}: ${tx(i.line)}`));
          const [first, ...rest] = waits;
          return stop("person", "finish", first ?? autoWait(null, tx(r.json?.line)), rest);
        }
        return failed("finish", `glow ${argv.join(" ")}`, r.code, [...r.err, ...r.out]);
      }
    }
  }
  return failed("auto", `glow migrate auto ${move}`, 1, ["The Move went round more times than it has steps; glow migrate status says where it stands."]);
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
      const child = spawn(cmd, args, { env: o.env, stdio: o.inherit ? "inherit" : ["ignore", "pipe", "pipe"], ...(o.cwd ? { cwd: o.cwd } : {}) });
      if (!o.inherit) {
        for (const s of [child.stdout, child.stderr]) {
          let buf = "";
          const line = (l        ) => {
            o.onLine?.(l);
            if (s === child.stdout) o.onStdout?.(l);
          };
          s?.on("data", (d        ) => {
            buf += d.toString("utf8");
            let i        ;
            while ((i = buf.indexOf("\n")) >= 0) {
              line(buf.slice(0, i));
              buf = buf.slice(i + 1);
            }
            if (buf.length > 8192) buf = buf.slice(-4096);
          });
          if (o.onStdout) s?.on("end", () => {
            if (buf) line(buf);
            buf = "";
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
        print(c, { ...b, token: undefined, packages: undefined, stored: join(c.dir, "credentials.json"), replaced }, () => [
          `Signed in to ${c.base} as ${clean(b.login)} until ${when(b.expiresAt)} (session ${clean(b.session)}).`,
          ...(replaced ? [replaced] : []),
          `Stored in ${join(c.dir, "credentials.json")} (mode 0600).`,
          ...((b.apps ?? []).length ? table([["APP", "ROLE"], ...(b.apps ?? []).map((a     ) => [clean(a.app), clean(a.role)])]) : ["No App role yet."]),
          ...(b.invitationPending ? ["You hold an invitation to the developer preview: accept it with glow invite accept <code>."] : []),
          ...(Array.isArray(b.creatorOf) && b.creatorOf.length ? [`You may create Apps for ${b.creatorOf.map(clean).join(", ")}: glow app create "<Name>".`] : []),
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
      print(c, { ...b, packages: undefined }, () => [
        b.kind === "token"
          ? b.token?.agent
            ? `Agent token ${clean(b.token?.name)} (${clean(b.id)}), created by ${clean(b.login)}: on ${clean(b.token?.app)} only, ${b.token.agent.grants?.length ? `reads and may ${b.token.agent.grants.map(clean).join(" and ")}` : "read only"}, until ${when(b.expiresAt)}.`
            : `GLOW_TOKEN ${clean(b.token?.name)} (${clean(b.id)}), created by ${clean(b.login)}: ${clean(b.token?.role)} on ${clean(b.token?.app)} at most, until ${when(b.expiresAt)}.`
          : `${clean(b.login)} (GitHub user ${clean(b.githubUserId)}), session ${clean(b.id)} until ${when(b.expiresAt)}${b.endsBy ? `, kept 30 days past each use, but never past ${when(b.endsBy)} (then glow login)` : ""}.`,
        ...table([["APP", "ROLE", ""], ...(b.apps ?? []).map((a     ) => [clean(a.id), clean(a.role), clean(a.note ?? "")])]),
        `Roles are read from GitHub at most every ${every(Number(b.permissionTtlSeconds))} (write: developer; maintain or admin: maintainer).`,
      ]);
    },
  },
  {
    path: ["apps"],
    usage: "glow apps [--search <text>]",
    summary: "The Apps you can act on, and what each is for; --search finds one by its id, name, repository or note",
    group: "Session",
    audience: "developer",
    flags: ["search"],
    async run(c) {
      const b = await c.api().ok("GET", "/apps");
      const words = (flag(c.args, "search") ?? "").toLowerCase().split(/\s+/).filter(Boolean);
      const apps = (b.apps ?? []).filter((a     ) => {
        const all = [a.id, a.name, a.repo, a.note?.text].join("\n").toLowerCase();
        return words.every((w) => all.includes(w));
      });
      print(c, { ...b, apps }, () =>
        words.length && !apps.length
          ? ["No App you can act on matches. glow apps lists them all."]
          : table([["APP", "ROLE", "REPOSITORY", "PLAN", "NAME", "NOTE"], ...apps.map((a     ) => [clean(a.id), clean(a.role), `${clean(a.repo)}@${clean(a.branch)}`, clean(a.plan), clean(a.name), noteLine(a.note)])]),
      );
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
    path: ["migrate", "start"],
    usage: "glow migrate start <app> --source gadget --source-app <slug> --repo <owner/name> [--client <client>] [--shopify-app <client id>]",
    summary: "Open a Move's record on the Platform: the Client, the Source and its app, the repository, the App pair and the surveyed Shopify app (operator)",
    group: "Session",
    audience: "operator",
    flags: ["source", "source-app", "repo", "client", "shopify-app"],
    async run(c) {
      const u = "glow migrate start <app> --source gadget --source-app <slug> --repo <owner/name> [--client <client>] [--shopify-app <client id>]";
      const [name, ...extra] = c.args.positionals;
      if (!name || extra.length || c.args.rest !== null) throw usage(u);
      for (const [v, what] of [[name, "an App id"], [flag(c.args, "source-app"), "a Source app's slug"], [flag(c.args, "repo"), "a repository"], [flag(c.args, "shopify-app"), "a Shopify client ID"]]         ) notAKey(v, what);
      if (!/^[a-z][a-z0-9-]{2,39}$/.test(name)) throw usage(`${clean(name)} is not a Move's name: the production App's id, or a name of lowercase letters, digits and dashes.`);
      const source = flag(c.args, "source") ?? "";
      if (source !== "gadget") throw usage("--source is where the App runs before the move: gadget.");
      const sourceApp = flag(c.args, "source-app") ?? "";
      if (!/^[a-z][a-z0-9-]{1,40}$/.test(sourceApp)) throw usage("--source-app is the Source's app slug, as in <slug>.gadget.app.");
      const repo = flag(c.args, "repo") ?? "";
      if (!/^[A-Za-z0-9_.-]{1,100}\/[A-Za-z0-9_.-]{1,100}$/.test(repo)) throw usage("--repo is the App's repository, as <owner>/<name>.");
      const body                         = { source, sourceApp, repo };
      if (flag(c.args, "client") !== undefined) body.client = clientFlag(c);
      const shopifyApp = flag(c.args, "shopify-app");
      if (shopifyApp !== undefined) {
        if (!/^[A-Za-z0-9]{8,64}$/.test(shopifyApp)) throw usage("--shopify-app is the Shopify app's client ID, as glow migrate survey lists it.");
        body.shopifyApp = shopifyApp;
      }
      const b = await c.api().ok("POST", `/moves/${name}`, body);
      const m = b.move ?? {};
      print(c, b, () => [
        b.changed
          ? m.version === 1
            ? `Started the Move ${clean(m.name)} (version 1).`
            : `Updated the Move ${clean(m.name)} to version ${clean(String(m.version))}: recorded ${(Array.isArray(b.filled) ? b.filled : []).map(clean).join(", ")}.`
          : `The Move ${clean(m.name)} already records all of this: nothing changed (version ${clean(String(m.version))}).`,
        `  Client: ${clean(m.client)}`,
        `  Source: ${clean(m.source)}, app ${clean(m.sourceApp)}`,
        `  Repository: ${clean(m.repo)}`,
        `  Apps: ${m.apps?.prod ? `${clean(m.apps.prod)} (production)` : "production App not created yet"}, ${m.apps?.dev ? `${clean(m.apps.dev)} (dev)` : "Dev App not created yet"}`,
        `  Shopify app: ${m.shopify?.clientId ? `${clean(m.shopify.clientId)} in ${clean(m.shopify.organizationId)} (survey snapshot ${clean(m.shopify.snapshot)})` : "not recorded yet"}`,
        ...(Array.isArray(b.notes) ? b.notes.map((n         ) => clean(n)) : []),
        `See every step and what comes next: glow migrate status ${clean(m.name)}`,
      ]);
    },
  },
  {
    path: ["migrate", "status"],
    usage: "glow migrate status <app> [--json]",
    summary: "Show a Move's steps in order: done (when, by whom, where its evidence is), waiting on whom, or not started, and what comes next",
    group: "Session",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      if (c.args.positionals.length > 1 || c.args.positionals.some((p) => !APP_ARG.test(p)) || c.args.rest !== null) throw usage("glow migrate status <app> [--json]");
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/moves/${app}`);
      const m = b.move ?? {};
      const steps        = Array.isArray(b.steps) ? b.steps : [];
      const cut = steps.find((s) => s.step === "cutover");
      const finish = cut?.state === "done" && MOVE_NAME_ARG.test(String(m.name ?? "")) ? await c.api().ok("GET", `/moves/${m.name}/finish`).catch(() => null) : null;
      if (finish) b.finish = finish;
      if (b.keys?.development?.state === "unread") b.keys.development = await devKeyRead(c, b.keys.development);
      print(c, b, () => [
        `Move ${clean(m.name)}: ${clean(m.source)} app ${clean(m.sourceApp)} to ${m.apps?.prod ? clean(m.apps.prod) : "an App not created yet"}, for ${clean(m.client)} (${clean(m.repo)})`,
        ...table([
          ["STEP", "STATE", "WHEN", "BY", "EVIDENCE OR WHAT IT WAITS ON"],
          ...steps.map((s) => [
            clean(s.step),
            clean(s.state) + (s.built === false ? " (no command yet)" : ""),
            s.at ? when(s.at) : "-",
            s.by ? clean(s.by) : "-",
            s.waitingOn ? `${clean(s.waitingOn.who)}: ${clean(s.waitingOn.command ?? s.waitingOn.page ?? "")}` : s.evidence ? `${clean(s.evidence.where)}${s.evidence.digest ? ` (${clean(s.evidence.digest)})` : ""}` : clean(s.note ?? "-"),
          ]),
        ]),
        ...(Array.isArray(b.notes) ? b.notes.map((n         ) => clean(n)) : []),
        ...(b.keys ? ["Gadget keys:", ...[b.keys.development, b.keys.production].filter(Boolean).map((k     ) => `  ${keyStatusLine(k)}`)] : []),
        b.next ? `Next: ${clean(b.next.line)}` : "Every step is done.",
        ...(finish ? ["Finish:", ...finishLines(finish).map((l) => `  ${l}`)] : []),
      ]);
    },
  },
  {
    path: ["migrate", "auto"],
    usage: AUTO_USAGE,
    summary: "Drive a Move: run each step through its own command until one needs a person, then name who and the one command or page (exit 6); run again to carry on (operator)",
    group: "Session",
    audience: "operator",
    flags: ["dir", "kit", "name", "plan", "store", "customer-data-requested", "planned", "source-plan", "subscriptions", "until", "dry-run"],
    run: migrateAuto,
  },
  {
    path: ["migrate", "run"],
    usage: "glow migrate run <app> <types|count|export|compare|handover> [--gadget-env <env>] [--confirm-env <env>] [--i-have-repointed] [--over-limits] [--no-wait] [--json]",
    summary: "Run a Move's Gadget step (types, count, export, compare, handover) as a job under the App's own identities, with the stored key for that run only",
    group: "Session",
    audience: "developer",
    flags: ["app", "gadget-env", "confirm-env", "i-have-repointed", "over-limits", "no-wait"],
    async run(c) {
      const u = "glow migrate run <app> <types|count|export|compare|handover> [--gadget-env <env>] [--confirm-env <env>] [--i-have-repointed] [--over-limits] [--no-wait]";
      if (c.args.rest !== null) throw usage(u);
      const kind = c.args.positionals.at(-1);
      if (!kind || !(MIGRATE_RUN_KINDS                     ).includes(kind)) throw usage(`Name the step: ${MIGRATE_RUN_KINDS.join(", ")}. ${u}`);
      const { app } = await appOf(c, 1);
      const body                          = { kind };
      for (const [f, k] of [["gadget-env", "gadgetEnv"], ["confirm-env", "confirmEnv"]]         ) {
        const v = flag(c.args, f);
        if (v === undefined) continue;
        notAKey(v, "a Gadget environment's slug");
        if (!/^[a-z][a-z0-9-]{0,40}$/.test(v)) throw usage(`--${f} is a Gadget environment's slug, such as development or production.`);
        body[k] = v;
      }
      if (has(c.args, "i-have-repointed")) body.repointed = true;
      if (has(c.args, "over-limits")) body.overLimits = true;
      const r = await c.api().call("POST", `/apps/${app}/migrate/runs`, body);
      if (r.status === 409 && r.body?.stopped) return stopped(c, r.body);
      if (r.status < 200 || r.status >= 300) throw refusal(r);
      let run = r.body?.run ?? {};
      if (!c.json) c.io.err(`Started ${clean(run.kind)} on ${clean(run.gadgetApp)} (${clean(run.gadgetEnv)}) as ${clean(run.id)}: follow it with glow migrate runs ${app} ${clean(run.id)}`);
      if (has(c.args, "no-wait")) {
        print(c, { run }, () => migrateRunLines(run));
        return 0;
      }
      const until = c.now() + 3 * 3_600_000 + 40 * 60_000;
      let last = "";
      while (run.state === "running") {
        if (c.now() > until) throw new CliError(`${clean(run.id)} is still running; follow it with glow migrate runs ${app} ${clean(run.id)}.`);
        await sleepFor(c.sleep, MIGRATE_RUN_POLL_MS);
        run = (await c.api().ok("GET", `/apps/${app}/migrate/runs/${encodeURIComponent(run.id)}`)).run ?? {};
        if (!c.json && run.line && run.line !== last) c.io.err(clean(run.line));
        last = run.line ?? last;
      }
      print(c, { run }, () => migrateRunLines(run));
      return MIGRATE_RUN_EXIT[run.state] ?? 1;
    },
  },
  {
    path: ["migrate", "runs"],
    usage: "glow migrate runs <app> [<run>] [--report] [--json]",
    summary: "List a Move's runs on an App, or show one run: its end, what it means, what comes next and where its report is",
    group: "Session",
    audience: "developer",
    flags: ["app", "report"],
    async run(c) {
      const u = "glow migrate runs <app> [<run>] [--report] [--json]";
      if (c.args.rest !== null) throw usage(u);
      const last = c.args.positionals.at(-1);
      const id = last !== undefined && (c.args.positionals.length === 2 || last.startsWith("mr-")) ? last : undefined;
      if (c.args.positionals.length > 2 || (id !== undefined && !MIGRATE_RUN_ID.test(id))) throw usage(`A run is named like mr-0123456789ab (glow migrate runs <app> lists them). ${u}`);
      if (has(c.args, "report") && id === undefined) throw usage("--report reads one run's report: name the run.");
      const { app } = await appOf(c, id === undefined ? 0 : 1);
      if (id === undefined) {
        const b = await c.api().ok("GET", `/apps/${app}/migrate/runs`);
        const runs        = Array.isArray(b.runs) ? b.runs : [];
        print(c, b, () =>
          runs.length
            ? table([["RUN", "STEP", "GADGET", "STATE", "STARTED", "BY"], ...runs.map((x) => [clean(x.id), clean(x.kind), `${clean(x.gadgetApp)} (${clean(x.gadgetEnv)})`, clean(x.state), when(x.startedAt), clean(x.startedBy)])])
            : [`No glow migrate run on ${app} yet. Start with: glow migrate run ${app} count`],
        );
        return;
      }
      const b = await c.api().ok("GET", `/apps/${app}/migrate/runs/${id}`, undefined, has(c.args, "report") ? { report: "1" } : undefined);
      print(c, b, () => [...migrateRunLines(b.run ?? {}), ...(has(c.args, "report") ? ["Report:", ...JSON.stringify(b.report ?? null, null, 2).split("\n").map((l) => `  ${clean(l)}`)] : [])]);
      return b.run?.state === "running" ? 0 : (MIGRATE_RUN_EXIT[b.run?.state] ?? 1);
    },
  },
  {
    path: ["migrate", "rehearse"],
    usage: "glow migrate rehearse <move> [--dir <checkout>] [--types <file>] [--cases <file>] [--permissions <file>] [--store <dev store>] [--customer-data-requested] [--json]",
    summary: "Rehearse a Move on its Dev App: types, count, export twice, compare and a dev store's token handover, through glow migrate run; recorded on the Move",
    group: "Session",
    audience: "developer",
    flags: ["app", "dir", "types", "cases", "permissions", "store", "customer-data-requested"],
    async run(c) {
      const u = "glow migrate rehearse <move> [--dir <checkout>] [--types <file>] [--cases <file>] [--permissions <file>] [--store <dev store>] [--customer-data-requested] [--json]";
      if (c.args.rest !== null || c.args.positionals.length > 1) throw usage(u);
      const { app } = await appOf(c, 0);
      const dir = flag(c.args, "dir") ?? process.cwd();
      const store = flag(c.args, "store");
      if (store !== undefined && !/^[a-z0-9][a-z0-9-]{0,60}[.]myshopify[.]com$/.test(store)) throw usage("--store is the dev store's domain, such as your-store.myshopify.com.");
      const cases = flag(c.args, "cases") ?? REHEARSE_CASES;
      const permissions = flag(c.args, "permissions") ?? REHEARSE_PERMISSIONS;
      for (const [f, v] of [["cases", cases], ["permissions", permissions]]         )
        if (isAbsolute(v) || v.split(/[\\/]/).includes("..")) throw usage(`--${f} is a path in the App's checkout, such as ${f === "cases" ? REHEARSE_CASES : REHEARSE_PERMISSIONS}: the compare reads it from the released App.`);
      const info = await c.api().ok("GET", `/moves/${app}/rehearsal`);
      const move = String(info.move);
      const dev = info.apps?.dev;
      const prodApp = typeof info.apps?.prod === "string" ? info.apps.prod : move;
      if (typeof dev !== "string" || !APP_ARG.test(dev)) throw new CliError(`${clean(move)} has no Dev App yet: the rehearsal runs on it. A Platform operator makes the pair with glow migrate provision ${clean(move)}.`);
      const shopify = info.dev?.shopify ?? null;
      const handover = info.handover?.rehearse === false ? { rehearse: false, line: typeof info.handover.line === "string" ? info.handover.line : "The Dev App does not share the Source's development Shopify app: handover not rehearsed." } : { rehearse: true, line: null };
      const out      = { move, dev, gadgetApp: info.gadgetApp ?? null, handover: handover.rehearse ? "rehearsed" : "not rehearsed", steps: [], extensions: [], customerData: [], result: null };
      const lines = ()           => {
        const l = [`Rehearsal of ${clean(move)} on its Dev App ${clean(dev)} (Gadget ${clean(out.gadgetApp)}, development):`];
        for (const s of out.steps) l.push(`  ${clean(s.step).padEnd(9)} ${clean(s.run ?? "-")} ${clean(s.state ?? "")}${s.resumed ? " (from an earlier run)" : ""}${s.line ? `: ${clean(s.line)}` : ""}`);
        if (out.extensions.length) {
          l.push("Extensions:");
          for (const e of out.extensions) l.push(`  ${clean(e.name)} (${clean(e.type)}): ${e.released ? "released by the Platform with the Dev App" : `not released by the Platform: ${clean(e.why)}`}`);
        }
        if (out.held) l.push("  The Dev App's Shopify config is held: no release deploys its extensions or config until it is lifted.");
        const r = out.result;
        if (r?.state === "passed")
          l.push(
            handover.rehearse
              ? "Passed: the second export wrote nothing, the compare found no unexplained difference and the handover verified."
              : "Passed: the second export wrote nothing and the compare found no unexplained difference. Handover not rehearsed: the Dev App has a Shopify app of its own, so the cutover's handover will be its first.",
          );
        if (r?.state === "failed") l.push(`Failed: ${clean(r.why)}`, ...(r.detail ?? []).map((d        ) => `  ${clean(d)}`), ...(r.next ? [`Next: ${clean(r.next)}`] : []));
        if (r?.state === "stopped") l.push(`Stopped: ${clean(r.why)}`, `Waiting on: ${clean(r.who)}`, ...(r.command ? [`  ${clean(r.command)}`] : []), ...(r.page ? [`  ${clean(r.page)}`] : []), "Run this again once it is done: the rehearsal carries on from the runs already complete.");
        if (out.restore) l.push(`Restore: ${clean(out.restore)}`);
        if (out.recorded) l.push(`Recorded on ${clean(move)}: rehearse ${clean(out.recorded.state)}.`);
        return l;
      };
      const stop = (who        , why        , command               , page               ) => {
        out.result = { state: "stopped", who, why, command, page };
        print(c, out, lines);
        return 6;
      };
      const seen = await devNamesOf(c, info);
      if (seen) {
        try {
          await c.api().ok("POST", `/moves/${move}/settings/observed`, { app: dev, names: seen.names });
        } catch (error) {
          if (!(error instanceof CliError)) throw error;
          c.io.err(`glow: the Dev App's names were read but not recorded (${error.message}).`);
        }
      }
      const check = await c.api().ok("GET", `/moves/${move}/settings/check`, undefined, { for: "rehearse" });
      if (check.ready !== true) {
        const missing = Array.isArray(check.missing) && check.missing.length ? ` Missing: ${check.missing.join(", ")}.` : "";
        return stop("the App's owner, at a hidden prompt (or whoever holds the values, on a page a Platform operator sends with glow migrate settings invite)", `${check.line}${missing}`, `glow migrate settings enter ${prodApp}`, null);
      }
      const at = (f        ) => (isAbsolute(f) ? f : join(dir, f));
      const names = kitNames(info.kit);
      const bin = typeof info.kit?.bin === "string" && /^[a-z0-9-]{1,60}$/.test(info.kit.bin) ? info.kit.bin : null;
      if (!names.length || !bin) throw new CliError("The Platform did not name the Kit this rehearsal checks for; nothing was run.");
      const found = names.map((n) => ({ pkg: n, kit: kitIn(dir, n) })).find((k) => k.kit.version) ?? { pkg: names[0], kit: kitIn(dir, names[0]) };
      const { pkg, kit } = found;
      out.kit = { package: kit.version ? pkg : null, version: kit.version, lookedFor: names };
      if (kit.version && names.length > 1) c.io.err(`glow: the App's Kit is ${pkg} ${kit.version}.`);
      const refused           = [];
      if (!kit.version) refused.push(`No Kit in ${names.map((n) => join(dir, "node_modules", n)).join(" or ")}: run this from the App's checkout after npm ci, or give --dir.`);
      else if (!kit.casesFlag) refused.push(`This App's Kit (${kit.version}) is too old for the compare's cases (--cases): update ${pkg}${info.kit?.pinned ? ` (the Platform pins ${clean(info.kit.pinned)})` : ""}, release the Dev App, and run this again.`);
      if (!existsSync(at(cases)))
        refused.push(
          kit.generator
            ? `No cases file at ${cases}. Generate one with: npx ${bin} compare cases <the App's admin pages folder, such as web> --out ${cases}. Read it, commit it, release the Dev App, and run this again.`
            : `No cases file at ${cases}, and this App's Kit (${kit.version ?? "none"}) has no generator for one: its compare cases command comes in a later Kit. Update the Kit and run npx ${bin} compare cases <the App's admin pages folder> --out ${cases}, or write the file by hand as the Kit's README says under "The cases file". Commit it, release the Dev App, and run this again.`,
        );
      if (!existsSync(at(REHEARSE_MANIFEST))) refused.push(`No manifest at ${REHEARSE_MANIFEST}: the count, the exports and the compare all read it from the released App. The Kit's port writes it (npx ${bin} port .); commit it, release the Dev App, and run this again.`);
      if (!existsSync(at(permissions))) refused.push(`No permissions file at ${permissions}: the compare checks each case as the role Gadget's permissions give it. Port them there (or name the file with --permissions), commit it and release the Dev App.`);
      const typesFile = flag(c.args, "types") ?? REHEARSE_TYPES.find((f) => existsSync(join(dir, f)));
      let snapshot      = null;
      let typesDigest                = null;
      if (!typesFile) refused.push(`No type snapshot in the checkout (looked for ${REHEARSE_TYPES.join(", ")}). Make one with npx ${bin} introspect-types api/models --app ${clean(out.gadgetApp)} --out types.json, commit it, or name yours with --types.`);
      else {
        const bytes = readText(at(typesFile));
        try {
          snapshot = bytes === null ? null : JSON.parse(bytes);
        } catch {}
        if (!snapshot?.models || typeof snapshot.models !== "object") refused.push(`${typesFile} is not a type snapshot (the JSON the Kit's introspect-types writes).`);
        else typesDigest = `sha256:${createHash("sha256").update(bytes ).digest("hex")}`;
      }
      if (!refused.length) {
        let devAt                      = null;
        try {
          devAt = await settingsApi(c, info, "dev", dev);
        } catch (error) {
          if (!(error instanceof CliError)) throw error;
        }
        const read = [cases, permissions, REHEARSE_MANIFEST];
        const branch = typeof info.dev?.branch === "string" ? info.dev.branch : null;
        const lacks = devAt ? await releaseLacks(c, devAt.api, dev, branch, dir, read) : null;
        if (lacks) refused.push(lacks);
      }
      if (refused.length) {
        out.result = { state: "refused", why: refused };
        print(c, out, () => ["Refused before anything ran:", ...refused.map((r) => `  ${clean(r)}`)]);
        return 3;
      }
      out.types = { file: typesFile, digest: typesDigest };
      out.extensions = extensionsOf(dir, shopify?.deployIn ?? null);
      out.held = shopify?.configDeploy === "held" && out.extensions.length > 0;
      out.customerData = customerDataTopics(dir);
      if (!c.json) for (const e of out.extensions) if (!e.released) c.io.err(`glow: extension ${clean(e.name)} (${clean(e.type)}) is not released by the Platform: ${clean(e.why)}`);
      const org = typeof shopify?.organizationId === "string" && /^[0-9]{1,20}$/.test(shopify.organizationId) ? shopify.organizationId : null;
      if (out.customerData.length && !has(c.args, "customer-data-requested"))
        return stop(
          "the owner of the Dev App's Shopify app, in the Partner Dashboard",
          `The App subscribes to ${out.customerData.join(", ")}, which Shopify sends only to an app with protected customer data access. Request it for the Dev App's Shopify app (API access, then Protected customer data access: pick the data and say why), then run this again with --customer-data-requested.`,
          `glow migrate rehearse ${move} --customer-data-requested`,
          org ? `https://partners.shopify.com/${org}/apps` : "the Partner Dashboard: Apps, the Dev App's Shopify app, API access",
        );
      const clientId = typeof shopify?.clientId === "string" && /^[A-Za-z0-9]{1,64}$/.test(shopify.clientId) ? shopify.clientId : null;
      const installPage =
        store && clientId
          ? `https://${store}/admin/oauth/install?client_id=${clientId}`
          : `${org ? `https://partners.shopify.com/${org}/apps` : "the Partner Dashboard"}: the Shopify app, Test your app, then pick a development store${clientId ? "" : " (or give --store for a direct link)"}`;
      const install = () =>
        stop(
          "whoever owns the development store",
          "Gadget's development environment has no installed Shop, so there is no token to hand over. Install the App on a development store through the Shopify app Gadget's development environment uses, then run this again.",
          null,
          installPage,
        );
      const { api, base: devBase } = await settingsApi(c, info, "dev", dev);
      const reportOf = async (id        ) => (await api.ok("GET", `/apps/${dev}/migrate/runs/${encodeURIComponent(id)}`, undefined, { report: "1" })).report ?? null;
      const start = async (kind        , extra                          = {})                                   => {
        const busyUntil = c.now() + REHEARSE_BUSY_MS;
        let r = await api.call("POST", `/apps/${dev}/migrate/runs`, { kind, ...extra });
        while (r.status === 409 && r.body?.error === "run_busy") {
          if (c.now() > busyUntil)
            return { run: null, stop: { waitingOn: { who: "the ops lane (no one, unless it stays like this)" }, message: `${clean(r.body?.message ?? "The ops lane is still taking back the previous run's grant.")} Run this again in a few minutes.` } };
          if (!c.json) c.io.err(`${kind}: waiting for the ops lane to take back the previous run's grant`);
          await sleepFor(c.sleep, REHEARSE_BUSY_POLL_MS);
          r = await api.call("POST", `/apps/${dev}/migrate/runs`, { kind, ...extra });
        }
        if (r.status === 409 && r.body?.stopped) return { run: null, stop: r.body };
        if (r.status < 200 || r.status >= 300) throw refusal(r);
        let run = r.body?.run ?? {};
        if (!c.json) c.io.err(`${kind}: started ${clean(run.id)}`);
        const until = c.now() + 3 * 3_600_000 + 40 * 60_000;
        let last = "";
        while (!RUN_ENDS.has(run.state)) {
          if (c.now() > until) throw new CliError(`${clean(run.id)} is still ${clean(run.state)}: follow it with glow migrate runs ${dev} ${clean(run.id)}, then run this again.`);
          await sleepFor(c.sleep, MIGRATE_RUN_POLL_MS);
          run = (await api.ok("GET", `/apps/${dev}/migrate/runs/${encodeURIComponent(run.id)}`)).run ?? {};
          if (!c.json && run.line && run.line !== last) c.io.err(`${kind}: ${clean(run.line)}`);
          last = run.line ?? last;
        }
        return { run, stop: null };
      };
      const step = (name        , run     , resumed         , line         ) => out.steps.push({ step: name, run: run?.id ?? null, state: run?.state ?? null, resumed, line: line ?? run?.line ?? null });
      const record = async (state                   , note        ) => {
        const runs = [...new Set(out.steps.map((s     ) => s.run).filter((r         ) => typeof r === "string" && MIGRATE_RUN_ID.test(r)))].slice(-12);
        if (!runs.length) return null;
        const digest = `sha256:${createHash("sha256").update(JSON.stringify(out.steps)).digest("hex")}`;
        try {
          const r = await c.api().ok("POST", `/moves/${move}/rehearsal`, { state, runs, digest, types: typesDigest, note, handover: handover.rehearse ? "rehearsed" : "not-rehearsed" });
          out.recorded = { state: r.result?.state ?? state, at: r.result?.at ?? null };
          return null;
        } catch (error) {
          if (!(error instanceof CliError)) throw error;
          c.io.err(`glow: the result was not recorded on ${clean(move)} (${error.message}). Run this again, signed in, to record it.`);
          return error.message;
        }
      };
      const fail = async (why        , detail           = [], next                = null) => {
        out.result = { state: "failed", why, detail, next };
        await record("failed", why.slice(0, 200));
        print(c, out, lines);
        return 1;
      };
      const restore = () => {
        out.restore = `the handover took the dev store's token from Gadget's development environment. To give it back, open the Gadget development app in the dev store's admin once Gadget's access token has expired (within the hour) and wait 10 to 15 seconds: Gadget exchanges a fresh set. Until then Gadget's development environment cannot call Shopify for that store.`;
      };
      const ended = async (kind        , run     ) => {
        step(kind, run, false);
        if (run.state === "unknown") return stop("whoever can open the Gadget App's editor", clean(run.line ?? "Gadget's development environment is paused."), null, run.next ?? null);
        if (run.state === "stopped") {
          const why = clean(run.note ?? run.line ?? `${kind} stopped.`);
          const page = why.match(/https:\/\/[^\s)]+/)?.[0] ?? null;
          return stop(/\bowner\b/.test(why) ? "the owner" : "whoever the stop names", why, run.next ?? null, page);
        }
        if (run.state === "incomplete-rerun") {
          restore();
          return stop("whoever owns the development store", "Shopify retired the handed-over token for a Shop (a token exchange): open the App in the dev store's admin, then run this again.", null, store ? `https://${store}/admin/apps` : "the dev store's admin: Apps, then the App");
        }
        if (kind === "handover") restore();
        return fail(`${kind} ended ${run.state}${run.line ? `: ${run.line}` : ""}`, Array.isArray(run.decide) ? run.decide.map(String) : [], run.next ?? `glow migrate runs ${dev} ${run.id} --report`);
      };
      const begun = async (kind        , extra                          = {}) => {
        const r = await start(kind, extra);
        if (r.stop) return { run: null, code: stop(clean(r.stop.waitingOn?.who ?? "someone"), clean(r.stop.message ?? "The Platform stopped before the run."), keyOnApi(r.stop.waitingOn?.command ?? null, devBase), r.stop.waitingOn?.page ?? null) };
        if (r.run.state !== "complete") return { run: null, code: await ended(kind, r.run) };
        return { run: r.run, code: null };
      };
      const listed        = (await api.ok("GET", `/apps/${dev}/migrate/runs`)).runs ?? [];
      const asc = [...listed].reverse().filter((r) => c.now() - Date.parse(r.startedAt) < REHEARSE_FRESH_MS);
      const done                      = {};
      const ti = asc.map((r) => r.kind === "types" && r.state === "complete").lastIndexOf(true);
      if (ti >= 0) {
        done.types = asc[ti];
        for (const r of asc.slice(ti + 1)) {
          if (r.state !== "complete") continue;
          if (r.kind === "count" && !done.export) done.count = r;
          else if (r.kind === "export" && done.count && !done.again) {
            if (!done.export) done.export = r;
            else if (exportChanges(await reportOf(r.id)) === 0) done.again = r;
            else done.export = r;
          } else if (r.kind === "compare" && done.again && !done.compare) done.compare = r;
          else if (r.kind === "handover" && handover.rehearse && done.compare && !done.handover && Number(r.summary?.counts?.verified) > 0) done.handover = r;
        }
      }
      if (done.compare) {
        const since = Date.parse(done.compare.startedAt);
        const changed = [cases, permissions].filter((f) => {
          try {
            return !(statSync(at(f)).mtimeMs <= since);
          } catch {
            return true;
          }
        });
        if (changed.length) {
          if (!c.json) c.io.err(`compare: ${changed.join(" and ")} changed since ${clean(done.compare.id)} ran, so the compare runs again`);
          delete done.compare;
          delete done.handover;
        }
      }
      const forget = () => Object.keys(done).forEach((k) => delete done[k]);
      let drift           = [];
      if (done.types) {
        drift = typesDrift(snapshot, await reportOf(done.types.id));
        if (drift.length) forget();
        else step("types", done.types, true);
      }
      if (!done.types) {
        const r = await begun("types");
        if (!r.run) return r.code ;
        drift = typesDrift(snapshot, await reportOf(r.run.id));
        step("types", r.run, false, drift.length ? `${drift.length} difference(s) from ${typesFile}` : `matches ${typesFile}`);
        done.types = r.run;
      }
      if (drift.length)
        return fail(`${typesFile} does not match Gadget's development environment (${drift.length} difference(s)), so the export would not match the schema.`, drift.slice(0, 50), `npx ${bin} introspect-types api/models --app ${clean(out.gadgetApp)} --out ${typesFile}, port the changes to the App's schema, release the Dev App, and run this again.`);
      const shopsOf = (r     ) => r?.summary?.count?.perModel?.shopifyShop;
      if (done.count && shopsOf(done.count) === 0) {
        const types = done.types;
        forget();
        done.types = types;
      }
      if (done.count) step("count", done.count, true);
      else {
        const r = await begun("count");
        if (!r.run) return r.code ;
        step("count", r.run, false);
        done.count = r.run;
      }
      if (shopsOf(done.count) === 0 && handover.rehearse) return install();
      let exports = 0;
      if (done.export) step("export", done.export, true);
      else {
        const r = await begun("export");
        if (!r.run) return r.code ;
        exports++;
        step("export", r.run, false);
        done.export = r.run;
      }
      if (done.again) step("again", done.again, true, "nothing written");
      while (!done.again) {
        if (exports >= REHEARSE_EXPORTS)
          return fail(`The export still wrote rows after ${exports} runs: something changes Gadget's development data while the rehearsal runs, or the export does not settle.`, [], `glow migrate runs ${dev} ${out.steps.at(-1)?.run} --report shows what each model wrote.`);
        const r = await begun("export");
        if (!r.run) return r.code ;
        exports++;
        const n = exportChanges(await reportOf(r.run.id));
        if (n === null) return fail(`The export's report cannot be read, so the rehearsal cannot tell whether it wrote anything.`, [], `glow migrate runs ${dev} ${r.run.id} --report`);
        if (n === 0) {
          step("again", r.run, false, "nothing written");
          done.again = r.run;
        } else {
          step("export", r.run, false, `${n} row(s) written: exporting again`);
          done.export = r.run;
        }
      }
      if (done.compare) step("compare", done.compare, true);
      else {
        const r = await begun("compare", { cases, permissions });
        if (!r.run) return r.code ;
        step("compare", r.run, false);
      }
      if (!handover.rehearse) out.steps.push({ step: "handover", run: null, state: "not rehearsed", resumed: false, line: handover.line });
      else if (done.handover) {
        step("handover", done.handover, true);
        restore();
      } else {
        const r = await begun("handover");
        if (!r.run) return r.code ;
        if (r.run.summary?.shops == null && r.run.summary?.counts == null) {
          step("handover", r.run, false, "no installed Shop");
          return install();
        }
        restore();
        const verified = Number(r.run.summary?.counts?.verified) || 0;
        step("handover", r.run, false, `${verified} Shop(s) verified`);
        if (!verified) return fail("The handover verified no Shop.", [], `glow migrate runs ${dev} ${r.run.id} --report`);
      }
      out.result = { state: "passed" };
      const unrecorded = await record("done", `passed: types, count, export ${exports || 1}x then nothing written, compare, ${handover.rehearse ? "handover verified" : "handover not rehearsed"}; ${out.extensions.filter((e     ) => !e.released).length} extension(s) not released by the Platform`);
      if (unrecorded !== null) {
        out.result = { state: "failed", why: `Every step passed, but the result was not recorded on ${move}, so cutover's check does not see it.`, detail: [unrecorded], next: `glow migrate rehearse ${move} (signed in; the runs carry on)` };
        print(c, out, lines);
        return 1;
      }
      print(c, out, lines);
      return 0;
    },
  },
  {
    path: ["migrate", "cutover"],
    usage: CUTOVER_USAGE,
    summary: "The cutover sitting: checks and the plan (exit 6), the owner's go typed at a terminal, then each step recorded on the Move, resumable (operator)",
    group: "Session",
    audience: "operator",
    flags: ["dir", "types", "planned", "source-plan", "subscriptions", "api-version", "plan-only"],
    async run(c) {
      if (c.args.rest !== null || c.args.positionals.length !== 1) throw usage(CUTOVER_USAGE);
      const move = c.args.positionals[0];
      if (!/^[a-z][a-z0-9-]{2,39}$/.test(move)) throw usage(`${clean(move)} is not a Move's name. ${CUTOVER_USAGE}`);
      const sub = flag(c.args, "subscriptions");
      if (sub !== undefined && !CUTOVER_SCRIPT.test(sub)) throw usage("--subscriptions is a script's path in the App's checkout, such as scripts/ensureShopSubscriptions.ts.");
      const apiVersion = flag(c.args, "api-version");
      if (apiVersion !== undefined && !/^\d{4}-\d{2}$/.test(apiVersion)) throw usage("--api-version is the App's Shopify webhook API version, such as 2026-10.");
      const plannedFile = flag(c.args, "planned");
      const planned = plannedFile === undefined ? null : plannedConfig(plannedFile);
      const api = c.api();
      let st = await api.ok("GET", `/moves/${move}/cutover`);
      if (!st.go) {
        const code = await cutoverPlan(c, move, st, { sub, planned, plannedFile });
        if (code !== null) return code;
        st = await api.ok("GET", `/moves/${move}/cutover`);
      } else if (has(c.args, "plan-only")) {
        print(c, st, () => cutoverLines(st));
        return st.done ? 0 : 6;
      } else if (st.owner === false && !st.done) {
        print(c, st, () => cutoverLines(st));
        if (!c.json) c.io.err(`The sitting after the go is the Platform owner's alone: they run glow migrate cutover ${move} again in a terminal, signed in as themselves, to carry on. Nothing was changed.`);
        return 6;
      }
      return cutoverSitting(c, move, st, { sub: sub ?? CUTOVER_SUBSCRIPTIONS, planned, apiVersion: apiVersion ?? webhookApiVersion(planned) });
    },
  },
  {
    path: ["migrate", "redeliver"],
    usage: "glow migrate redeliver <app> <export run> --api-version <YYYY-MM> [--topic <Pub/Sub topic>] [--yes]",
    summary: "Re-deliver the redaction requests an export listed as unapplied, all together on one operator's yes",
    group: "Session",
    audience: "operator",
    flags: ["app", "api-version", "topic", "yes"],
    async run(c) {
      const u = "glow migrate redeliver <app> <export run> --api-version <YYYY-MM> [--topic <Pub/Sub topic>] [--yes]";
      if (c.args.rest !== null) throw usage(u);
      const from = c.args.positionals.at(-1);
      if (!from || !MIGRATE_RUN_ID.test(from)) throw usage(`Name the export run whose redaction requests to re-deliver. ${u}`);
      const apiVersion = flag(c.args, "api-version") ?? "";
      if (!/^\d{4}-\d{2}$/.test(apiVersion)) throw usage("--api-version is the App's Shopify webhook API version, such as 2026-10.");
      const topic = flag(c.args, "topic");
      if (topic !== undefined && !/^[a-zA-Z][a-zA-Z0-9._~%+-]{2,254}$/.test(topic)) throw usage("--topic is the Pub/Sub topic's id that the App reads webhooks from.");
      const { app } = await appOf(c, 1);
      const run = (await c.api().ok("GET", `/apps/${app}/migrate/runs/${from}`, undefined, { report: "1" }));
      const batch        = Array.isArray(run.report?.redactions) ? run.report.redactions : [];
      if (!has(c.args, "yes")) {
        print(c, { from, batch: batch.length, yes: false }, () => [
          `${from} lists ${batch.length} redaction request(s) waiting. One yes re-delivers them all:`,
          `  glow migrate redeliver ${app} ${from} --api-version ${apiVersion}${topic ? ` --topic ${clean(topic)}` : ""} --yes`,
        ]);
        return 6;
      }
      const body                         = { from, apiVersion };
      if (topic) body.topic = topic;
      const r = await c.api().call("POST", `/apps/${app}/migrate/redeliver`, body);
      if (r.status === 409 && r.body?.stopped) return stopped(c, r.body);
      if (r.status < 200 || r.status >= 300) throw refusal(r);
      const b = r.body ?? {};
      print(c, b, () => [`Re-delivering ${Array.isArray(b.batch) ? b.batch.length : 0} redaction request(s) as ${clean(b.run?.id)}.`, `Follow it: glow migrate runs ${app} ${clean(b.run?.id)}`]);
      return 0;
    },
  },
  {
    path: ["migrate", "record"],
    usage: "glow migrate record <move> <step> <done|waiting|failed|incomplete> [--where <where the evidence is>] [--digest sha256:<hex>] [--note <text>]",
    summary: "Record a step's result on a Move: its state and where its evidence is kept (operator)",
    group: "Session",
    audience: "operator",
    flags: ["where", "digest", "note"],
    async run(c) {
      const u = "glow migrate record <move> <step> <done|waiting|failed|incomplete> [--where <where>] [--digest sha256:<hex>] [--note <text>]";
      const [move, step, state, ...extra] = c.args.positionals;
      if (!move || !step || !state || extra.length || c.args.rest !== null) throw usage(u);
      if (!/^[a-z][a-z0-9-]{2,39}$/.test(move)) throw usage(`${clean(move)} is not a Move's name.`);
      if (!/^[a-z]{2,20}$/.test(step)) throw usage("Name the step as glow migrate status lists it, such as rehearse.");
      if (!["done", "waiting", "failed", "incomplete"].includes(state)) throw usage(`The state is done, waiting, failed or incomplete. ${u}`);
      const where = flag(c.args, "where");
      const digest = flag(c.args, "digest");
      const note = flag(c.args, "note");
      for (const v of [where, note]) notAKey(v, "where a step's evidence is");
      if (digest !== undefined && !/^sha256:[0-9a-f]{64}$/.test(digest)) throw usage("--digest is sha256: and 64 hex characters.");
      if (digest !== undefined && where === undefined) throw usage("--digest goes with --where: say where the evidence it is the digest of is kept.");
      const body                          = { step, state };
      if (where !== undefined) body.evidence = digest ? { where, digest } : { where };
      if (note !== undefined) body.note = note;
      const b = await c.api().ok("POST", `/moves/${move}/steps`, body);
      print(c, b, () => [`Recorded ${clean(b.result?.step)} as ${clean(b.result?.state)} on the Move ${clean(b.move)}.`, `See every step: glow migrate status ${clean(b.move)}`]);
    },
  },
  {
    path: ["migrate", "finish"],
    usage: FINISH_USAGE,
    summary: "Show a Move's finish after the cutover: each item done, waiting on whom, or kept on purpose; arrivals by the old address each week; the Shops still to hand over",
    group: "Session",
    audience: "developer",
    flags: [],
    async run(c) {
      if (c.args.positionals.length !== 1 || c.args.rest !== null || !MOVE_NAME_ARG.test(c.args.positionals[0])) throw usage(FINISH_USAGE);
      const st = await c.api().ok("GET", `/moves/${c.args.positionals[0]}/finish`);
      print(c, st, () => finishLines(st));
      return st.finished === true ? 0 : 6;
    },
  },
  {
    path: ["migrate", "finish", "forward"],
    usage: FORWARD_USAGE,
    summary: "Write the forward for the Source's old address into a Gadget checkout (off until its setting is on), or record its pull request (operator)",
    group: "Session",
    audience: "operator",
    flags: ["dir", "to", "keep", "pr"],
    async run(c) {
      if (c.args.positionals.length !== 1 || c.args.rest !== null || !MOVE_NAME_ARG.test(c.args.positionals[0])) throw usage(FORWARD_USAGE);
      const move = c.args.positionals[0];
      const pr = flag(c.args, "pr");
      const dir = flag(c.args, "dir");
      const to = flag(c.args, "to");
      if (pr !== undefined) {
        if (dir !== undefined || to !== undefined || c.args.flags.has("keep")) throw usage(`--pr goes alone. ${FORWARD_USAGE}`);
        if (!/^https:\/\/[A-Za-z0-9.-]+\/[A-Za-z0-9_.:/#?=&%+-]{1,190}$/.test(pr)) throw usage("--pr is the forward's pull request, as an https URL.");
        const st = await c.api().ok("POST", `/moves/${move}/finish/marks`, { item: "forward", mark: "prepared", ref: pr });
        print(c, st, () => [`Recorded the forward as prepared: ${clean(pr)}.`, ...finishLines(st).slice(0, 1), `See the checklist: glow migrate finish ${move}`]);
        return 0;
      }
      if (dir === undefined || to === undefined) throw usage(FORWARD_USAGE);
      let origin        ;
      try {
        const u = new URL(to);
        if (u.protocol !== "https:" || u.username || u.password || (u.pathname !== "/" && u.pathname !== "") || u.search || u.hash) throw new Error();
        origin = u.origin;
      } catch {
        throw usage("--to is the App's own address on the Platform, as https://<host> with no path.");
      }
      if (/\.gadget\.app$/i.test(new URL(origin).hostname)) throw usage("--to is where the App runs now, on the Platform, not the Source's own address.");
      const keep = c.args.flags.get("keep") ?? [];
      for (const k of keep) if (!KEEP_PATH.test(k)) throw usage("--keep is a path the Source still answers, such as /health.");
      const pkg = readText(join(dir, "package.json"));
      if (pkg === null) throw usage(`${clean(dir)} has no package.json: give a checkout of the App's Gadget branch.`);
      if (!/"gadget-server"\s*:/.test(pkg)) throw usage(`${clean(dir)} is not a Gadget app (its package.json does not depend on gadget-server).`);
      const lines           = [];
      const fwdPath = join(dir, FORWARD_FILE);
      const fwd = forwardSource(origin, [...new Set(keep.map((k) => k.replace(/\/+$/, "") || "/"))]);
      const had = readText(fwdPath);
      if (had !== null && had !== fwd && !had.includes('WRITTEN_BY = "glow migrate finish forward"')) throw usage(`${clean(FORWARD_FILE)} is already there and was not written by this command: nothing was changed.`);
      mkdirSync(dirname(fwdPath), { recursive: true });
      writeFileSync(fwdPath, fwd);
      lines.push(`Wrote ${FORWARD_FILE}: forwards to ${origin}, off until FORWARD_TO_PLATFORM is "on" in Gadget's environment settings.`);
      const scopePath = join(dir, SCOPE_FILE);
      const scope = readText(scopePath);
      let code = 0;
      if (scope === null) {
        mkdirSync(dirname(scopePath), { recursive: true });
        writeFileSync(scopePath, scopeSource());
        lines.push(`Wrote ${SCOPE_FILE}: its onRequest hook forwards every route under api/routes.`);
      } else if (scope.includes("forwardToPlatform(")) {
        lines.push(`${SCOPE_FILE} already calls forwardToPlatform: left as it is.`);
      } else {
        code = 6;
        lines.push(
          `${SCOPE_FILE} is already there, so it was left as it is. Add the import and the hook to its default function by hand:`,
          `  import { forwardToPlatform } from "../utils/forwardToPlatform";`,
          ...FORWARD_HOOK.split("\n"),
        );
      }
      lines.push(
        "Nothing was committed, pushed or deployed. Next, in that checkout:",
        `  git checkout -b forward-to-platform && git add ${FORWARD_FILE} ${SCOPE_FILE} && git commit -m "Forward the old address to the Glow Platform"`,
        "  git push -u origin forward-to-platform, then open a pull request against the Gadget branch (never main)",
        `  glow migrate finish forward ${move} --pr <its URL>`,
        "Whoever deploys the Source to Gadget (the Client, or the owner) merges it, deploys it to Gadget's production, and sets FORWARD_TO_PLATFORM to on there.",
        `Then: glow migrate finish mark ${move} forward done`,
      );
      print(c, { move, wrote: [FORWARD_FILE, ...(scope === null ? [SCOPE_FILE] : [])], origin, keep, hookByHand: code === 6 }, () => lines);
      return code;
    },
  },
  {
    path: ["migrate", "finish", "mark"],
    usage: FINISH_MARK_USAGE,
    summary: "Mark one item of a Move's finish done, kept on purpose with a reason, or open again (operator)",
    group: "Session",
    audience: "operator",
    flags: ["reason", "ref"],
    async run(c) {
      const [move, item, mark, ...extra] = c.args.positionals;
      if (!move || !item || !mark || extra.length || c.args.rest !== null || !MOVE_NAME_ARG.test(move)) throw usage(FINISH_MARK_USAGE);
      if (!FINISH_ITEMS.includes(item)) throw usage(`The items are ${FINISH_ITEMS.join(", ")}.`);
      if (!["done", "kept", "open"].includes(mark)) throw usage(`The mark is done, kept or open. ${FINISH_MARK_USAGE}`);
      const reason = flag(c.args, "reason");
      const ref = flag(c.args, "ref");
      notAKey(reason, "a reason");
      notAKey(ref, "a pull request or a run");
      if (mark === "kept" && !reason?.trim()) throw usage('Kept on purpose needs its reason: --reason "<why>". It is kept with the mark.');
      const st = await c.api().ok("POST", `/moves/${move}/finish/marks`, { item, mark, ...(reason !== undefined ? { reason } : {}), ...(ref !== undefined ? { ref } : {}) });
      const it = Array.isArray(st.items) ? st.items.find((i     ) => i.item === item) : null;
      print(c, st, () => [`${clean(item)}: ${clean(it?.line ?? mark)}`, clean(st.line), `See the checklist: glow migrate finish ${move}`]);
      return 0;
    },
  },
  {
    path: ["migrate", "reports", "delete"],
    usage: "glow migrate reports delete <app>",
    summary: "Delete every run report kept for an App, as a Move's finish step does; the runs stay listed (operator)",
    group: "Session",
    audience: "operator",
    flags: ["app"],
    async run(c) {
      if (c.args.positionals.length > 1 || c.args.positionals.some((p) => !APP_ARG.test(p)) || c.args.rest !== null) throw usage("glow migrate reports delete <app>");
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("POST", `/apps/${app}/migrate/reports/delete`, {});
      print(c, b, () => [`Deleted ${clean(b.deleted)} run report(s) kept for ${clean(b.app)}. The runs stay listed, each marked report deleted.`]);
    },
  },
  {
    path: ["migrate", "provision"],
    usage: 'glow migrate provision <move> [--name "<Name>" --plan starter|standard|business] [--dev-shopify-app <client id>] [--client-agreed | --own-dev-app] [--json]',
    summary: "Make a Move's App pair on the Client's live Shopify app, held and locked until the cutover; stops (exit 6) at each step that is someone else's (operator)",
    group: "Session",
    audience: "operator",
    flags: ["name", "plan", "dev-shopify-app", "client-agreed", "own-dev-app"],
    async run(c) {
      const u = 'glow migrate provision <move> [--name "<Name>" --plan starter|standard|business] [--dev-shopify-app <client id>] [--client-agreed | --own-dev-app]';
      const [move, ...extra] = c.args.positionals;
      if (!move || extra.length || c.args.rest !== null) throw usage(u);
      for (const [v, what] of [[move, "a Move's name"], [flag(c.args, "name"), "an App's name"], [flag(c.args, "dev-shopify-app"), "a Shopify client ID"]]         ) notAKey(v, what);
      if (!/^[a-z][a-z0-9-]{2,39}$/.test(move)) throw usage(`${clean(move)} is not a Move's name: the name glow migrate start gave it.`);
      const body                          = {};
      const name = flag(c.args, "name");
      if (name !== undefined) body.name = name;
      const plan = flag(c.args, "plan");
      if (plan !== undefined && !["starter", "standard", "business"].includes(plan)) throw usage("--plan is starter, standard or business: the production App's plan, which its database login is made for.");
      if (plan !== undefined) body.plan = plan;
      const devApp = flag(c.args, "dev-shopify-app");
      if (has(c.args, "own-dev-app") && (devApp !== undefined || has(c.args, "client-agreed")))
        throw usage("--own-dev-app gives the Dev App a Shopify app of its own: it goes without --dev-shopify-app and --client-agreed, which are for the Source's development app.");
      if (devApp !== undefined) {
        if (!/^[A-Za-z0-9]{8,64}$/.test(devApp)) throw usage("--dev-shopify-app is the Source's development Shopify app's client ID.");
        body.devShopifyApp = devApp;
      }
      if (has(c.args, "client-agreed")) body.clientAgreed = true;
      if (has(c.args, "own-dev-app")) body.ownDevApp = true;
      const api = c.api();
      const again = `glow migrate provision ${move}`;
      const until = c.now() + 15 * 60_000;
      let follow = false;
      let last = "";
      for (;;) {
        const r = await api.call("POST", `/moves/${move}/provision`, { ...body, follow });
        if ((r.status === 409 && r.body?.error === "provision_busy") || ((r.status === 429 || r.status === 503) && r.retryAfterMs !== undefined)) {
          if (c.now() > until) throw new CliError(`${refusal(r).message} Run ${again} again.`);
          await sleepFor(c.sleep, Math.max(1000, r.retryAfterMs ?? 5000));
          continue;
        }
        if (r.status < 200 || r.status >= 300) throw refusal(r);
        follow = true;
        const v = r.body ?? {};
        const line = `${clean(v.step)}: ${v.status === "running" ? `Working on ${clean(v.step)}.` : clean(v.message)}`;
        if (!c.json && line !== last) c.io.err(line);
        last = line;
        if (v.status === "running") {
          if (c.now() > until) {
            if (c.json) c.io.out(jsonOut(v));
            throw new CliError(`glow migrate provision is still at ${clean(v.step)} after 15 minutes: it carries on where it is when you run ${again} again.`);
          }
          await sleepFor(c.sleep, Math.max(1000, Number(v.pollMs) || 0));
          continue;
        }
        const stopLines = (stops       ) =>
          stops.flatMap((s) => [`  ${clean(s.who)}: ${clean(s.what)}`, ...(s.command ? [`    ${clean(s.command)}`] : []), ...(s.page ? [`    ${clean(s.page)}`] : [])]);
        const stops        = Array.isArray(v.stops) ? v.stops : [];
        const ahead        = Array.isArray(v.ahead) ? v.ahead : [];
        if (v.status === "done") {
          const note = await moveDevNote(c, v);
          print(c, { ...v, devNoteWritten: note.written }, () => [
            clean(v.message),
            ...table([
              ["production App", `${clean(v.apps?.prod)} (${clean(v.plan)}, held on Shopify app ${clean(v.shopify?.prod)}, locked)`],
              ["Dev App", `${clean(v.apps?.dev)} (Shopify app ${clean(v.shopify?.dev)}${v.shopify?.devAdopted ? ", the one the Client agreed to" : ""})`],
            ]).map((l) => `  ${l}`),
            ...note.lines,
            `See every step of the Move: glow migrate status ${clean(v.move)}`,
          ]);
          return 0;
        }
        if (v.status === "waiting") {
          print(c, v, () => [
            "Waiting on:",
            ...stopLines(stops),
            ...(ahead.length ? ["Still to come, the owner's:", ...stopLines(ahead)] : []),
            `Once that is done, run ${again} again: it carries on from ${clean(v.step)}.`,
          ]);
          return 6;
        }
        if (c.json) c.io.out(jsonOut(v));
        else c.io.err(`Stopped at ${clean(v.step)}${v.code ? ` (${clean(v.code)})` : ""}. Run ${again} again once that is fixed.`);
        return 1;
      }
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
    path: ["migrate", "settings"],
    usage: "glow migrate settings <app> [--inventory <file>] [--json]",
    summary: "Show every name a migrating App reads, where each value comes from, and which the App pair still lacks; --inventory uploads the Kit's assess list (names only)",
    group: "Session",
    audience: "developer",
    flags: ["app", "inventory"],
    async run(c) {
      const u = "glow migrate settings <app> [--inventory <file>] [--json]";
      noValuesGiven(c);
      if (c.args.positionals.length > 1 || c.args.positionals.some((p) => !APP_ARG.test(p)) || c.args.rest !== null) throw usage(u);
      const { app } = await appOf(c, 0);
      const file = flag(c.args, "inventory");
      let b     ;
      if (file !== undefined) {
        const inv = readInventory(file);
        b = await c.api().ok("POST", `/moves/${app}/settings/names`, { entries: inv.entries, digest: inv.digest });
        if (!c.json) c.io.err(`Uploaded ${clean(String(b.names))} names from ${clean(file)} (${inv.digest}).`);
      } else {
        b = await c.api().ok("GET", `/moves/${app}/settings`);
      }
      if (typeof b.apps?.dev === "string" && APP_ARG.test(b.apps.dev)) {
        const seen = await devNamesOf(c, b);
        if (seen) {
          try {
            b = await c.api().ok("POST", `/moves/${app}/settings/observed`, { app: b.apps.dev, names: seen.names });
          } catch (error) {
            if (!(error instanceof CliError)) throw error;
            c.io.err(`glow: the Dev App's names were read but not recorded (${error.message}); its column shows the last ones recorded.`);
          }
        }
      }
      print(c, b, () => settingsLines(b));
      return settingsStop(c, b);
    },
  },
  {
    path: ["migrate", "settings", "enter"],
    usage: "glow migrate settings enter <app> [NAME...] [--env prod|dev]",
    summary: "Enter a migrating App's missing settings and secrets at hidden prompts, for the production App and the Dev App, one release each (the App's owner)",
    group: "Session",
    audience: "developer",
    flags: ["app", "env"],
    async run(c) {
      noValuesGiven(c);
      if (c.args.rest !== null) throw usage("glow migrate settings enter <app> [NAME...] [--env prod|dev]");
      if (!c.io.stdinIsTty || c.json)
        throw usage("Use an interactive terminal: values are read only at hidden prompts, never from a pipe, a file or an argument. If someone else holds them, a Platform operator sends a page: glow migrate settings invite <app>.");
      const env = settingsEnv(c, true);
      const { app, rest } = await appOf(c, "names");
      const b = await c.api().ok("GET", `/moves/${app}/settings`);
      const wanted = enterable(b, rest);
      const targets = (["prod", "dev"]         ).filter((e) => (env === "both" || env === e) && typeof b.apps?.[e] === "string");
      const plan = targets.map((e) => ({ env: e, app: b.apps[e]          , names: wanted.filter((v) => rest.length || v[e] === "missing") }));
      if (!plan.some((p) => p.names.length)) {
        c.io.out(`Nothing to enter: every setting and secret ${app} reads has a value on ${targets.map((e) => b.apps[e]).join(" and ") || "its Apps"}, or is marked not needed. glow migrate settings ${app} shows them.`);
        return;
      }
      const apis = new Map                                    ();
      for (const p of plan) if (p.names.length) apis.set(p.env, await settingsApi(c, b, p.env, p.app));
      c.io.err(`Each value is read at a hidden prompt and sent once, to the App's own API: it is never printed, logged or kept anywhere but Secret Manager and the App's service. Leave one empty to skip it.`);
      const typed = new Map                ();
      for (const p of plan) {
        if (!p.names.length) continue;
        const values                                                     = [];
        for (const v of p.names) {
          const kind = v.group === "secret" ? "secret" : "setting";
          const same = p.env === "dev" && typed.has(v.name);
          const got = stripNewline(Buffer.from(await c.io.prompt(`${v.name} (${kind}) for ${p.env === "prod" ? `${p.app}, production` : `the Dev App ${p.app}`}${same ? "; Enter for the same value as production" : ""} (not shown): `), "utf8"));
          const value = got.length ? got : same ? typed.get(v.name)  : null;
          if (!value) continue;
          if (p.env === "prod") typed.set(v.name, value);
          values.push({ name: v.name, secret: v.group === "secret", value: value.toString("base64") });
        }
        if (!values.length) {
          c.io.err(`Nothing entered for ${p.app}.`);
          continue;
        }
        const { api } = apis.get(p.env) ;
        const out = await api.ok("POST", `/apps/${p.app}/migrate/settings`, { values });
        if (c.json) c.io.out(jsonOut({ app: p.app, env: p.env, ...out }));
        else
          c.io.out(
            `Entered ${(out.names ?? []).map(clean).join(", ")} on ${p.app} in config release ${clean(out.config?.id)} (${clean(out.config?.state)})${out.secrets?.length ? `; stored as secrets: ${out.secrets.map(clean).join(", ")}` : ""}. Follow it with glow status ${p.app}${p.env === "dev" ? ` --api ${apis.get(p.env) .base}` : ""}.`,
          );
      }
      typed.clear();
      if (!c.json) c.io.out(`See what is left: glow migrate settings ${app}`);
    },
  },
  {
    path: ["migrate", "settings", "invite"],
    usage: "glow migrate settings invite <app> [NAME...] [--env prod|dev]",
    summary: "Issue a page that takes a migrating App's missing settings and secrets from whoever holds them (operator)",
    group: "Session",
    audience: "operator",
    flags: ["app", "env"],
    async run(c) {
      noValuesGiven(c);
      if (c.args.rest !== null) throw usage("glow migrate settings invite <app> [NAME...] [--env prod|dev]");
      const env = settingsEnv(c, false)                  ;
      const { app, rest } = await appOf(c, "names");
      const b = await c.api().ok("GET", `/moves/${app}/settings`);
      const target = b.apps?.[env];
      if (typeof target !== "string" || !APP_ARG.test(target)) throw new CliError(`${app}'s ${env === "prod" ? "production" : "Dev"} App does not exist yet.`);
      const names = enterable(b, rest).filter((v) => rest.length || v[env] === "missing");
      if (!names.length) {
        c.io.out(`Nothing to ask for: ${target} has every setting and secret it reads, or they are marked not needed.`);
        return;
      }
      const { api, base } = await settingsApi(c, b, env, target);
      const r = await api.ok("POST", `/apps/${target}/migrate/settings/invitations`, { names: names.map((v) => ({ name: v.name, secret: v.group === "secret" })) });
      const page = String(r.page ?? "");
      if (!/^\/migrate-settings\/[0-9a-f-]{36}#[A-Za-z0-9_-]{43}$/.test(page)) throw new CliError("The Platform answered without an invitation page.");
      const apiFlag = base === c.base ? "" : ` --api ${base}`;
      print(c, { ...r, url: `${base}${page}` }, () => [
        `${base}${page}`,
        `A settings Invitation for ${target} (${env === "prod" ? "production" : "dev"}): ${names.map((v) => v.name).join(", ")}. It stores them once, in one release, until ${when(r.expiresAt)}. Send it from your own mail to whoever holds these values, and to them alone: anyone holding it can set them on ${target}.`,
        `See it with glow migrate settings invitations ${target}${apiFlag}; revoke it with glow migrate settings invitations revoke ${target} ${clean(r.invitation)}${apiFlag}.`,
      ]);
    },
  },
  {
    path: ["migrate", "settings", "invitations"],
    usage: "glow migrate settings invitations <app>",
    summary: "An App's settings Invitations: open, used, revoked or expired (operator; --api for a Dev App's)",
    group: "Session",
    audience: "operator",
    flags: ["app"],
    async run(c) {
      if (c.args.positionals.length > 1 || c.args.rest !== null) throw usage("glow migrate settings invitations <app>");
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/migrate/settings/invitations`);
      const list = Array.isArray(b.invitations) ? b.invitations : [];
      print(c, b, () =>
        list.length
          ? table([["INVITATION", "NAMES", "ISSUED BY", "EXPIRES", "TRIES", "STATE"], ...list.map((i     ) => [clean(i.id), (Array.isArray(i.names) ? i.names : []).map((n     ) => clean(n?.name)).join(","), clean(i.issuedBy), when(i.expiresAt), clean(String(i.attempts)), clean(i.state) + (i.usedConfig ? ` (config ${clean(i.usedConfig)})` : "")])])
          : [`${app} has no settings Invitation. Issue one with glow migrate settings invite ${app}.`],
      );
    },
  },
  {
    path: ["migrate", "settings", "invitations", "revoke"],
    usage: "glow migrate settings invitations revoke <app> <invitation id>",
    summary: "Revoke a settings Invitation that has stored nothing: its page stops working (operator)",
    group: "Session",
    audience: "operator",
    flags: ["app"],
    async run(c) {
      const u = "glow migrate settings invitations revoke <app> <invitation id>";
      if (c.args.rest !== null || c.args.positionals.length !== (flag(c.args, "app") ? 1 : 2)) throw usage(u);
      const { app, rest } = await appOf(c, 1);
      const [id, ...extra] = rest;
      if (!id || extra.length) throw usage(u);
      const b = await c.api().ok("POST", `/apps/${app}/migrate/settings/invitations/revoke`, { invitation: id });
      print(c, b, () => [`Revoked settings Invitation ${clean(b.invitation)} of ${app}: its page no longer works.`]);
    },
  },
  {
    path: ["migrate", "settings", "mark"],
    usage: 'glow migrate settings mark <app> <NAME> (--not-needed --reason "<why>" | --needed)',
    summary: "Mark a name a migrating App reads as not needed for the move, with the reason, or as needed again (operator)",
    group: "Session",
    audience: "operator",
    flags: ["app", "not-needed", "needed", "reason"],
    async run(c) {
      const u = 'glow migrate settings mark <app> <NAME> (--not-needed --reason "<why>" | --needed)';
      noValuesGiven(c);
      if (c.args.rest !== null) throw usage(u);
      const { app, rest } = await appOf(c, "names");
      const [name, ...extra] = rest;
      if (!name || extra.length || !/^[A-Za-z_][A-Za-z0-9_]{0,99}$/.test(name)) throw usage(u);
      const not = has(c.args, "not-needed");
      if (not === has(c.args, "needed")) throw usage(u);
      const reason = flag(c.args, "reason");
      if (not && !reason?.trim()) throw usage('Say why it is not needed: --reason "<why>". It is kept with the mark.');
      if (!not && reason !== undefined) throw usage("--reason goes with --not-needed.");
      const b = await c.api().ok("POST", `/moves/${app}/settings/marks`, { name, mark: not ? "not-needed" : "needed", ...(not ? { reason } : {}) });
      print(c, b, () => [not ? `Marked ${clean(b.name)} not needed for ${clean(b.move)}: ${clean(b.reason)}` : `Marked ${clean(b.name)} needed again for ${clean(b.move)}.`, `See the list: glow migrate settings ${app}`]);
    },
  },
  {
    path: ["migrate", "settings", "check"],
    usage: "glow migrate settings check <app> --for rehearse|cutover",
    summary: "Exit 0 when the App a rehearsal (the Dev App) or cutover (production) runs on has every name it reads, else 6 with what is missing",
    group: "Session",
    audience: "developer",
    flags: ["app", "for"],
    async run(c) {
      const purpose = flag(c.args, "for");
      if ((purpose !== "rehearse" && purpose !== "cutover") || c.args.positionals.length > 1 || c.args.rest !== null) throw usage("glow migrate settings check <app> --for rehearse|cutover");
      const { app } = await appOf(c, 0);
      const r = await c.api().ok("GET", `/moves/${app}/settings/check`, undefined, { for: purpose });
      print(c, r, () => [clean(r.line)]);
      return r.ready === true ? 0 : 6;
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
    usage: "glow client pay-link <client> --app <name> --plan <plan> [--price <amount> --currency <usd|cad> [--term <months>]] [--name <billing name> --email <billing email>] | <client> --list | <client> <link-id> --revoke | <client> <link-id> --restore",
    summary: "Operator: a no-login payment link (30 days) where a Client agrees to an App's plan and adds a card; the first release then bills on that agreement",
    group: "Session",
    audience: "operator",
    flags: ["app", "plan", "price", "currency", "term", "name", "email", "list", "revoke", "restore"],
    async run(c) {
      const [client, id, ...extra] = c.args.positionals;
      const shape = "glow client pay-link <client> --app <name> --plan <plan> [--price <amount> --currency <usd|cad> [--term <months>]] [--name <billing name> --email <billing email>], or <client> --list, or <client> <link-id> --revoke, or <client> <link-id> --restore";
      if (!client || extra.length) throw usage(shape);
      if (!/^[a-z][a-z0-9]{2,39}$/.test(client)) throw usage("That is not a Client id.");
      const app = flag(c.args, "app"), plan = flag(c.args, "plan"), name = flag(c.args, "name"), email = flag(c.args, "email");
      const revoke = has(c.args, "revoke"), list = has(c.args, "list"), restore = has(c.args, "restore");
      const price = flag(c.args, "price"), currency = flag(c.args, "currency"), term = flag(c.args, "term");
      if ((list || revoke || restore) && (price !== undefined || currency !== undefined || term !== undefined)) throw usage(shape);
      let contract                                                                            ;
      if (price !== undefined || currency !== undefined || term !== undefined) {
        if (price === undefined || currency === undefined) throw usage("A contract price names both its amount and its currency: --price 249 --currency cad (and --term <months>, 12 unless given).");
        if (!/^[0-9]{1,5}(\.[0-9]{2})?$/.test(price)) throw usage("--price is the monthly amount before tax, such as 249 or 249.00.");
        if (currency !== "usd" && currency !== "cad") throw usage("--currency is usd or cad.");
        if (term !== undefined && !/^[1-9][0-9]?$/.test(term)) throw usage("--term is a number of months, such as 12.");
        contract = { monthlyCents: Math.round(Number(price) * 100), currency, termMonths: term === undefined ? 12 : Number(term) };
      }
      if (list) {
        if (app !== undefined || plan !== undefined || revoke || restore || id !== undefined) throw usage(shape);
        const b = await c.api().ok("GET", `/clients/${client}/pay-links`);
        const links        = Array.isArray(b.links) ? b.links : [];
        print(c, b, () => (links.length ? table([["LINK", "APP", "PLAN", "PRICE", "STATE", "MADE", "EXPIRES"], ...links.map((l) => [clean(l.id), clean(l.app), clean(l.plan), l.monthlyCents === undefined ? "-" : `${moneyOf(l.monthlyCents, l.currency)}${l.contract ? " (contract)" : ""}`, clean(l.state), when(l.createdAt), when(l.expiresAt)])]) : [`${client} has no payment link.`]));
        return;
      }
      if (restore) {
        if (!id || revoke || app !== undefined || plan !== undefined) throw usage(shape);
        if (!/^pl_[A-Za-z0-9]{20}$/.test(id)) throw usage("That is not a payment link's id: glow client pay-link <client> --list shows them.");
        const b = await c.api().ok("POST", `/clients/${client}/pay-links/restore`, { id });
        print(c, b, () => [`Payment link ${clean(b.restored)} is put back: the Client's agreement on it stands. ${clean(b.revoked)}, which had replaced it with the same offer, is revoked.`]);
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
    usage: 'glow app create "<Name>" [--client <client>] [--plan starter|standard|business] [--files] [--no-shopify] [--repo <owner/name>] [--organization <id>] [--email <billing email>] [--note <text>] [--print]',
    summary: "Create an App (a Shopify App, or with --no-shopify one without Shopify) and its Dev App on the Platform for your Client (developer preview, by invitation); run it again to resume",
    group: "Session",
    audience: "developer",
    flags: ["client", "plan", "files", "no-shopify", "repo", "organization", "email", "note", "print"],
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
      for (const k of ["repo", "organization", "email", "note"]) {
        const v = flag(c.args, k);
        if (v !== undefined) body[k] = v;
      }
      const quote = (s        ) => /^[a-zA-Z0-9_./:@=-]+$/.test(s) ? s : "'" + s.replaceAll("'", "'\\''") + "'";
      const resumeArgs = ["glow", "app", "create", name];
      for (const k of ["client", "plan", "files", "no-shopify", "repo", "organization", "email", "note", "print"]) {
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
            ...(has(c.args, "note") ? [] : [`Once it is listed in glow apps, say what it is for, so anyone can find out later: glow app note ${clean(v.apps?.prod)} "<text>"`]),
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
    path: ["app", "note"],
    usage: 'glow app note <app> ["<text>" | --clear]',
    summary: "What the App is and what it is for: read its note, or write it",
    group: "Session",
    audience: "developer",
    flags: ["clear"],
    async run(c) {
      const [id, text, ...extra] = c.args.positionals;
      notAKey(id, "an App id");
      const clear = has(c.args, "clear");
      if (!id || !APP_ARG.test(id) || extra.length || (clear && text !== undefined)) throw usage('glow app note <app> shows the note; glow app note <app> "<text>" writes it, in one quoted argument; --clear removes it.');
      if (!clear && text === undefined) {
        const b = await c.api().ok("GET", `/apps/${id}/note`);
        print(c, b, () => [
          `${clean(b.app?.id)}  ${clean(b.app?.name)}  (${clean(b.app?.repo)})`,
          ...(b.note ? [...clean(b.note.text).split("\n"), `Written by ${clean(b.note.by)} at ${when(b.note.at)}.`] : [`No note. Say what it is and what it is for: glow app note ${clean(b.app?.id)} "<text>"`]),
        ]);
        return;
      }
      const b = await c.api().ok("POST", `/apps/${id}/note`, clear ? { clear: true } : { note: text });
      print(c, b, () => [clean(b.message), ...(b.was ? ["It said:", ...clean(b.was).split("\n").map((l) => `  ${l}`)] : [])]);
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
    usage: "glow tokens create [app] --name <name> [--role developer|maintainer] [--days 1-90] [--agent [--grant deploy] [--grant rollback]]",
    summary: "A GLOW_TOKEN for CI, or with --agent for a coding agent: one App, your role at most, shown once",
    group: "Session",
    audience: "developer",
    flags: ["app", "name", "role", "days", "agent", "grant"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const name = flag(c.args, "name");
      if (!name) throw usage("--name is required (what the token is for, e.g. github-actions).");
      const days = flag(c.args, "days");
      const agent = has(c.args, "agent");
      const grants = c.args.flags.get("grant") ?? [];
      if (grants.length && !agent) throw usage("--grant is for an agent token: add --agent.");
      if (agent && flag(c.args, "role") !== undefined) throw usage("An agent token is a developer token: leave out --role.");
      const b = await c.api().ok("POST", "/tokens", {
        app,
        role: flag(c.args, "role") ?? "developer",
        name,
        days: days === undefined ? undefined : Number(days),
        ...(agent ? { agent: true, grants } : {}),
      });
      if (c.json) {
        c.io.out(jsonOut(b));
        return;
      }
      const kind = b.agent ? `agent token, ${b.agent.grants?.length ? `may ${b.agent.grants.map(clean).join(" and ")}` : "read only"}` : clean(b.role);
      c.io.err(`GLOW_TOKEN ${clean(b.name)} (${clean(b.id)}): ${kind} on ${clean(b.app)}, until ${when(b.expiresAt)}.`);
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
          ...(b.tokens ?? []).map((t     ) => [clean(t.id), clean(t.name), clean(t.app), t.agent ? `agent${t.agent.grants?.length ? ` (${t.agent.grants.map(clean).join(", ")})` : " (read only)"}` : clean(t.role), clean(t.createdBy), when(t.expiresAt), when(t.lastUsedAt), t.revokedAt ? "revoked" : "live"]),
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
    summary: "What serves, the Release Lock, the kill switch, recent releases",
    group: "Observe",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/status`);
      print(c, b, () => [
        `${clean(b.app?.id)}  ${clean(b.app?.name)}  (${clean(b.app?.repo)}@${clean(b.app?.branch)}, ${clean(b.app?.plan)})`,
        `  note:      ${b.note ? noteLine(b.note) : `none; say what it is for with glow app note ${clean(b.app?.id)} "<text>"`}`,
        `  url:       ${clean(b.url)}`,
        `  serving:   ${clean(b.serving?.revision ?? "-")}  release ${clean(b.serving?.release ?? "-")}`,
        `  traffic:   ${(b.traffic ?? []).map((t     ) => `${clean(t.revision)} ${clean(t.percent)}%${t.tag ? ` (tag ${clean(t.tag)})` : ""}`).join(", ") || "-"}`,
        `  lock:      ${lockLine(b, app) ?? "none"}`,
        ...stopLines(b),
        `  kill switch: ${b.killSwitch?.tripped === null ? "unreadable" : b.killSwitch?.tripped ? `TRIPPED (${clean(b.killSwitch.reason)})` : "not tripped"}`,
        ...(b.worker ? [`  worker:    ${clean(b.worker.pool)} ${b.worker.state === "matches" ? `on the serving image, ${clean(b.worker.count)} instance(s)` : b.worker.state === "parked" ? "parked at 0" : b.worker.state === "drift" ? `ON ANOTHER IMAGE: ${clean(b.worker.message)}` : `unknown: ${clean(b.worker.message)}`}`] : []),
        "  releases:",
        ...(b.billing ? [`  billing:   not confirmed: ${clean(b.billing.sha).slice(0, 12)} holds before traffic for a yes to quote ${clean(b.billing.quote)}; see it with glow billing confirm ${clean(b.app?.id)}`] : []),
        ...(b.releases ?? []).flatMap((r     ) => {
          const row = `    ${clean(r.sha).slice(0, 12)}  ${clean(r.state)}${r.state === "running" ? ` at ${clean(r.step)}` : ""}${r.billing ? " (billing not confirmed)" : ""}  ${when(r.at)}`;
          const shopify = shopifyUnfinished(r);
          if (shopify) {
            const dup = r.error && r.shopify.reason && clean(r.error).includes(clean(r.shopify.reason));
            return [`${row}${r.error && !dup ? `  ${clean(r.error)}` : ""}`, `      ${shopify}`];
          }
          return [`${row}${r.message || r.error ? `  ${clean(r.message || r.error)}` : ""}`];
        }),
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
    usage: "glow logs [app] [--since 1h] [--severity warning] [--source service|migrate|task|build] [--commit <sha>] [--revision <rev>] [--execution <exec>] [--grep <text>] [--limit 100]",
    summary: "The App's recent log lines from Cloud Logging",
    group: "Observe",
    audience: "developer",
    flags: ["app", "since", "severity", "source", "commit", "revision", "execution", "grep", "limit"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const q                                     = {};
      for (const k of ["since", "severity", "source", "commit", "revision", "execution", "grep", "limit"]) q[k] = flag(c.args, k);
      if (q.commit && q.source !== "build") throw usage("--commit goes with --source build.");
      const b = await c.api().ok("GET", `/apps/${app}/logs`, undefined, q);
      const of = b.build ? [`Build ${clean(b.build.id)} of ${clean(b.build.sha).slice(0, 12)}: ${clean(b.build.status ?? "unknown").toLowerCase()}${b.build.step ? `, in step ${clean(b.build.step)}` : ""}${b.build.url ? ` ${clean(b.build.url)}` : ""}`] : [];
      print(c, b, () => [...of, ...(b.entries ?? [])
        .filter((e     ) => clean(e.text).trim() || ["WARNING", "ERROR", "CRITICAL", "ALERT", "EMERGENCY"].includes(e.severity))
        .map((e     ) => `${when(e.time)} ${clean(e.severity).padEnd(8)} ${e.where ? `[${clean(e.where)}] ` : ""}${clean(e.text).trim() ? clean(e.text) : "(no text; use --json)"}`)]);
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
    usage: "glow releases [app] [--limit 20] [--rollback-target]",
    summary: "Recent releases and config releases",
    group: "Release",
    audience: "developer",
    flags: ["app", "limit", "rollback-target"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/releases`, undefined, { limit: flag(c.args, "limit"), ...(has(c.args, "rollback-target") ? { rollback: "1" } : {}) });
      print(c, b, () => [
        ...(b.pin || b.lock ? [`LOCKED: ${lockLine(b, app)}.`] : []),
        ...table([
          ["RUN", "SHA", "STATE", "TRIGGER", "REVISION", "PUSHED", "FINISHED"],
          ...(b.releases ?? []).map((r     ) => [clean(r.id), clean(r.sha).slice(0, 12), r.state === "running" ? `running (${clean(r.step)}${r.billing ? ", billing not confirmed" : ""})` : clean(r.state), clean(r.trigger), clean(r.revision ?? "-"), when(r.pushedAt), when(r.finishedAt)]),
        ]).flatMap((line, i) => {
          const r = i > 0 ? (b.releases ?? [])[i - 1] : null;
          const why = r?.state === "running" && typeof r.message === "string" ? clean(r.message).replace(/\s+/g, " ").trim() : "";
          const shopify = shopifyUnfinished(r);
          return [line, ...(why ? [`  waiting: ${why}`] : []), ...(shopify ? [`  ${shopify}`] : [])];
        }),
        ...(b.releases ?? []).filter((r     ) => r.attempt > 1).map((r     ) => `attempt ${clean(r.attempt)}, ${clean(r.sha).slice(0, 12)}; earlier: ${(r.attempts ?? []).map((x     ) => `${clean(x.attempt)} ${clean(x.state)} at ${clean(x.step)}${x.error ? ` (${clean(x.error).replace(/\s+/g, " ").trim().slice(0, 160)})` : ""}`).join("; ")}`),
        ...(b.releases ?? []).flatMap((r     ) => (r.warnings ?? []).map((w        ) => `warning, ${clean(r.sha).slice(0, 12)}: ${clean(w)}`)),
        ...((b.releases ?? []).some((r     ) => r.billing) ? [`A first release holds before traffic until its billing quote is confirmed: glow billing confirm ${app}.`] : []),
        ...((b.config ?? []).length ? ["", ...table([["CONFIG", "STATE", "REVISION", "CHANGES"], ...b.config.map((x     ) => [clean(x.id), clean(x.state), clean(x.revision ?? "-"), (x.changes ?? []).map(clean).join(", ")])])] : []),
      ]);
    },
  },
  {
    path: ["deploy"],
    usage: "glow deploy [app] [--retry] [--wait]",
    summary: "Release the branch head now, through every gate a push goes through (--retry: run its failed release again)",
    group: "Release",
    audience: "developer",
    flags: ["app", "retry", "wait"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("POST", `/apps/${app}/deploy`, has(c.args, "retry") ? { retry: true } : undefined);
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
    usage: "glow rollback [app] [--to <sha or revision>] [--shopify] [--yes]",
    summary: "Pin an earlier release and move all traffic to it (--shopify: also release its Shopify app version); lists the migrations that stay, and asks when one removed data",
    group: "Release",
    audience: "developer",
    flags: ["app", "to", "shopify", "yes"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const ask = { to: flag(c.args, "to"), ...(has(c.args, "shopify") ? { shopify: true } : {}), ...(has(c.args, "yes") ? { confirm: true } : {}) };
      let r = await c.api().call("POST", `/apps/${app}/rollback`, ask);
      if (r.status === 409 && r.body?.error === "confirm_required" && r.body.question && r.body.to && c.io.stdinIsTty && !c.json) {
        c.io.err(clean(r.body.question));
        const q = `Roll ${clean(app)} back to ${clean(r.body.to)} anyway? [y/N] `;
        const a = (await (c.io.ask ? c.io.ask(q) : c.io.prompt(q))).trim();
        if (!/^(y|yes)$/i.test(a)) {
          c.io.err("Nothing was moved.");
          return 1;
        }
        r = await c.api().call("POST", `/apps/${app}/rollback`, { ...ask, to: r.body.to, confirm: true });
      }
      if (r.status < 200 || r.status >= 300) throw refusal(r);
      const b = r.body;
      print(c, b, () => [clean(b.message)]);
      const shopifyBad = b.shopify && b.shopify.status !== "released" && b.shopify.status !== "already";
      return b.moved === false || shopifyBad ? 1 : 0;
    },
  },
  {
    path: ["lock"],
    usage: 'glow lock [app] --reason "<text>" [--hold]',
    summary: "Hold the App's releases, with a reason everyone sees; what serves now stays. --hold also puts it to sleep",
    group: "Release",
    audience: "developer",
    flags: ["app", "reason", "hold"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const reason = (flag(c.args, "reason") ?? "").trim();
      if (!reason) throw usage('glow lock [app] --reason "<text>": --reason is required, why releases must wait (at most 200 characters; it is shown to everyone who meets the lock).');
      const b = await c.api().ok("POST", `/apps/${app}/lock`, has(c.args, "hold") ? { reason, hold: true } : { reason });
      print(c, b, () => [clean(b.message)]);
    },
  },
  {
    path: ["unlock"],
    usage: "glow unlock [app]",
    summary: "Lift the Release Lock, or a rollback's pin: the newest waiting release continues, and an App on hold wakes",
    group: "Release",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("POST", `/apps/${app}/unlock`);
      print(c, b, () => [clean(b.message)]);
    },
  },
  {
    path: ["unpin"],
    usage: "glow unpin [app]",
    summary: "Another name for glow unlock",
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
    path: ["agent-release", "status"],
    usage: "glow agent-release status [app]",
    summary: "Whether an agent token granted deploy may release the App to production (its agent release latch; off by default)",
    group: "Release",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("GET", `/apps/${app}/agent-release`);
      print(c, b, () => [
        b.on
          ? `The agent release latch is on for ${clean(b.app)}: an agent token granted deploy may release it to production. Turned on by ${clean(b.turnedOnBy)} on ${clean(String(b.turnedOnAt ?? "").slice(0, 10))}.`
          : `The agent release latch is off for ${clean(b.app)}: no agent token releases it to production. A maintainer turns it on with glow agent-release on ${clean(b.app)}.`,
        clean(b.warning),
      ]);
    },
  },
  {
    path: ["agent-release", "on"],
    usage: "glow agent-release on [app] [--yes]",
    summary: "Let agent tokens granted deploy release the App to production (a maintainer, signed in; shows what a rollback does not undo, and asks)",
    group: "Release",
    audience: "developer",
    flags: ["app", "yes"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const now = await c.api().ok("GET", `/apps/${app}/agent-release`);
      if (now.on) {
        print(c, now, () => [`The agent release latch is already on for ${clean(now.app)} (turned on by ${clean(now.turnedOnBy)}). Nothing was changed.`]);
        return 0;
      }
      const interactive = c.io.stdinIsTty && !c.json;
      if (!has(c.args, "yes")) {
        if (!interactive) throw usage(`${clean(now.warning)} To turn it on without a terminal, run glow agent-release on ${clean(app)} --yes.`);
        c.io.err(clean(now.warning));
        const a = (await (c.io.ask ? c.io.ask(`Turn the agent release latch on for ${clean(app)}? [y/N] `) : c.io.prompt(`Turn the agent release latch on for ${clean(app)}? [y/N] `))).trim();
        if (!/^(y|yes)$/i.test(a)) {
          c.io.err("Nothing was changed: the latch stays off.");
          return 1;
        }
      }
      const b = await c.api().ok("POST", `/apps/${app}/agent-release/on`, { confirm: true });
      print(c, b, () => [`The agent release latch is on for ${clean(b.app)}: an agent token granted deploy may now release it to production. Turn it off with glow agent-release off ${clean(b.app)}.`]);
    },
  },
  {
    path: ["agent-release", "off"],
    usage: "glow agent-release off [app]",
    summary: "Stop agent tokens releasing the App to production (a maintainer, signed in); takes effect on their next call",
    group: "Release",
    audience: "developer",
    flags: ["app"],
    async run(c) {
      const { app } = await appOf(c, 0);
      const b = await c.api().ok("POST", `/apps/${app}/agent-release/off`, {});
      print(c, b, () => [b.changed ? `The agent release latch is off for ${clean(b.app)}: no agent token releases it to production.` : `The agent release latch was already off for ${clean(b.app)}. Nothing was changed.`]);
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
      const plan = b.extra ? `${clean(b.extra)} Extra App  (group plan: ${clean(b.plan)})` : clean(b.plan);
      print(c, b, () => [
        `${clean(b.app)}  ${plan}  (client ${clean(b.client)}, ${b.billingMode === "external" ? "invoice-billed" : `Stripe: ${clean(b.subscription ?? "no subscription")}`})`,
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
    summary: "An MCP server on stdio for a coding agent: read tools (status, logs, releases, previews, run status, env status, billing status, agent release status), and deploy, unpin and rollback for an agent token granted them",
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
  { name: "status", path: ["status"], flags: {}, description: "What serves, the Release Lock (who, when, why), the kill switch and recent releases for an App (glow status)." },
  {
    name: "logs",
    path: ["logs"],
    description: "The App's recent log lines from Cloud Logging (glow logs).",
    flags: { since: "How far back, such as 1h or 30m.", severity: "Minimum severity, such as warning.", source: "service, migrate, task or build (a release's image build).", commit: "With source build: the release's commit sha. Default: the newest release that built.", revision: "Only this revision.", execution: "Only this task or job execution.", grep: "Only lines containing this text.", limit: "Most lines to return (a number)." },
  },
  { name: "releases", path: ["releases"], flags: { limit: "Most releases to return (a number)." }, description: "Recent releases and config releases (glow releases)." },
  { name: "previews", path: ["previews"], flags: {}, description: "The App's pull-request previews and their state; it does not open or share one (glow previews)." },
  { name: "run_status", path: ["run", "status"], flags: {}, id: "run", description: "Whether a one-off `glow run` finished (glow run status). It does not wait. isError is true for a failed run, even when the read succeeded." },
  { name: "env_status", path: ["env", "status"], flags: {}, id: "release", description: "Where a config release (env or secrets) is: names and state only, never values (glow env status). It does not wait. isError is true for a failed or refused release, even when the read succeeded." },
  { name: "billing_status", path: ["billing", "status"], flags: {}, description: "Plan, this month's webhook events and busy hours (Starter: this week's) against what the plan includes, the overage cap, and a pause and when it ends, if the signed-in person may read billing (glow billing status)." },
  { name: "agent_release_status", path: ["agent-release", "status"], flags: {}, description: "Whether an agent token granted deploy may release the App to production: its agent release latch, which a maintainer turns on and is off by default (glow agent-release status)." },
  {
    name: "deploy",
    path: ["deploy"],
    flags: {},
    grant: "deploy",
    description:
      "Release the branch head to production now, through every gate a push goes through (glow deploy). Only with an agent token granted deploy, and only while the App's agent release latch is on. It does not wait: follow the release with the releases tool. A rollback only puts an earlier revision of the code back: it does not undo database migrations, changes to data, or mail already sent.",
  },
  {
    name: "unpin",
    path: ["unpin"],
    flags: {},
    grant: "deploy",
    description: "Lift the App's Release Lock or pin so the newest waiting release goes out to production (glow unlock). Only when whoever set it agrees: its reason is in the status tool. Only with an agent token granted deploy, and only while the App's agent release latch is on.",
  },
  {
    name: "rollback",
    path: ["rollback"],
    flags: { to: "The release to go back to: a commit sha or a revision. Leave it out for the release before the one serving." },
    grant: "rollback",
    description:
      "Pin an earlier release and move all traffic to it (glow rollback). Only with an agent token granted rollback. It puts back only the code: it does not undo database migrations, changes to data, or mail already sent. When a migration that stays behind removed data, or that cannot be told, it is refused with the list and the command that confirms: show both to a person and let them decide, never confirm it yourself. isError is true when nothing moved.",
  },
];
const MCP_READ_ANNOTATIONS = { readOnlyHint: true, destructiveHint: false, idempotentHint: true, openWorldHint: false };
const MCP_RELEASE_ANNOTATIONS = { readOnlyHint: false, destructiveHint: true, idempotentHint: false, openWorldHint: false };
async function mcpGrants(c     )                    {
  if (!c.env.GLOW_TOKEN?.trim()) return [];
  const b = await c.api().ok("GET", "/whoami");
  const g = b?.token?.agent?.grants;
  return Array.isArray(g) ? g.filter((x         ) => x === "deploy" || x === "rollback") : [];
}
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
  let grantsP                               ;
  const grants = ()                    => (grantsP ??= mcpGrants(c).catch(() => ((grantsP = undefined), [])));
  const track = (id         , work                        ) => {
    const p                = work().then((result) => reply(id, result)).catch(() => {
      fail(id, -32603, "Internal error.");
    }).finally(() => pending.delete(p));
    pending.add(p);
  };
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
        case "tools/list": {
          const list = (granted          ) => ({
            tools: MCP_TOOLS.filter((t) => !t.grant || granted.includes(t.grant)).map((t) => ({ name: t.name, description: t.description, inputSchema: mcpSchema(t), annotations: t.grant ? MCP_RELEASE_ANNOTATIONS : MCP_READ_ANNOTATIONS })),
          });
          if (!c.env.GLOW_TOKEN?.trim()) return reply(m.id, list([]));
          if (pending.size >= MCP_MAX_PENDING) return fail(m.id, -32000, "Server busy: at most eight requests may run at once; retry after a response.");
          return track(m.id, async () => list(await grants()));
        }
        case "tools/call": {
          const t = typeof m.params?.name === "string" ? MCP_TOOLS.find((x) => x.name === m.params.name) : undefined;
          if (!t) return fail(m.id, -32602, `Unknown tool: ${clean(m.params?.name)}.`);
          const a = m.params.arguments ?? {};
          if (typeof a !== "object" || Array.isArray(a)) return fail(m.id, -32602, "arguments must be an object.");
          if (pending.size >= MCP_MAX_PENDING) return fail(m.id, -32000, "Server busy: at most eight tool calls may run at once; retry after a response.");
          return track(m.id, async () => {
            if (t.grant && !(await grants()).includes(t.grant)) {
              const text = `glow: ${t.name} runs only with an agent token granted ${t.grant} in GLOW_TOKEN; create one with glow tokens create --agent --grant ${t.grant}.`;
              return { content: [{ type: "text", text }], isError: true };
            }
            return mcpCall(c, t, a);
          });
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
    async terminal(shown, question) {
      let fd        ;
      try {
        fd = openSync("/dev/tty", "r+");
      } catch {
        return null;
      }
      try {
        if (!isatty(fd)) return null;
        if (!process.stdout.isTTY && shown.length) writeSync(fd, `${shown.join("\n")}\n`);
        writeSync(fd, question);
        let typed = "";
        const buf = Buffer.alloc(1024);
        while (!typed.includes("\n")) {
          const n = readSync(fd, buf, 0, buf.length, null);
          if (n <= 0) return "";
          typed += buf.subarray(0, n).toString("utf8");
          if (typed.length > 4096) return "";
        }
        return typed.split("\n")[0].trim();
      } catch {
        return null;
      } finally {
        closeSync(fd);
      }
    },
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
