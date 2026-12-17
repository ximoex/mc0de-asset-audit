#!/usr/bin/env node
"use strict";

const http = require("http");
const https = require("https");
const dns = require("dns");
const net = require("net");
const fs = require("fs");
const path = require("path");
const zlib = require("zlib");
const { performance } = require("perf_hooks");
const { URL } = require("url");
const { promisify } = require("util");

const defaultDnsLookup = promisify(dns.lookup);

const VERSION = "1.0.4";
const PRODUCT_NAME = "mC0de Asset Audit";
const USER_AGENT = `mC0deAssetAudit/${VERSION}`;
const PRODUCT_UA_TOKEN = "mc0deassetaudit";

const DEFAULT_MAX_ASSETS = 100;
const DEFAULT_MAX_REQUESTS = 150;
const DEFAULT_TIMEOUT_MS = 10000;
const MIN_MAX_ASSETS = 1;
const MAX_MAX_ASSETS = 500;
const MIN_MAX_REQUESTS = 1;
const MAX_MAX_REQUESTS = 1000;
const MIN_TIMEOUT_MS = 100;
const MAX_TIMEOUT_MS = 30000;
const MAX_REDIRECTS = 5;
const OVERALL_DEADLINE_MS = 120000;
const MAX_HTML_DECODED = 2 * 1024 * 1024;
const MAX_ROBOTS_BYTES = 512 * 1024;
const MAX_ASSET_ENCODED = 10 * 1024 * 1024;
const MAX_ASSET_DECODED = 10 * 1024 * 1024;
const MAX_TOTAL_ENCODED = 50 * 1024 * 1024;
const MAX_TOTAL_DECODED = 50 * 1024 * 1024;
const SAME_ORIGIN_GAP_MS = 250;

const FILE_EXISTS_MSG = "File exists: choose another filename or delete it yourself.";

const CREDENTIAL_QUERY_KEYS = new Set([
  "token",
  "key",
  "api_key",
  "apikey",
  "password",
  "secret",
  "signature",
  "sig",
  "auth",
  "access_token",
  "session",
]);

const KNOWN_MEDIA_TYPES = new Set([
  "text/html",
  "text/css",
  "text/javascript",
  "application/javascript",
  "application/x-javascript",
  "image/png",
  "image/jpeg",
  "image/gif",
  "image/webp",
  "image/svg+xml",
  "image/x-icon",
  "image/vnd.microsoft.icon",
  "image/avif",
  "image/bmp",
  "font/woff",
  "font/woff2",
  "font/ttf",
  "font/otf",
  "application/font-woff",
  "application/font-woff2",
  "application/octet-stream",
  "application/json",
]);

/* Incomplete reason codes (fixed set):
 * ROBOTS_UNAVAILABLE, ROBOTS_RATE_LIMITED, BUDGET_REQUESTS, BUDGET_ASSETS,
 * BUDGET_BYTES_ENCODED, BUDGET_BYTES_DECODED, BUDGET_TIME, ASSET_TRUNCATED,
 * ENCODING_UNSUPPORTED, DECOMPRESS_FAILED, SEED_INCONCLUSIVE, SEED_ROBOTS_BLOCKED,
 * CREDENTIAL_URL_SKIPPED, REDIRECT_FAILURE, NETWORK_ERROR, FETCH_INCONCLUSIVE,
 * PARSE_INCOMPLETE, ORIGIN_SKIPPED
 */

function defaultNow() {
  return performance.now();
}

function defaultSleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

// ===== mC0de net-safety v1.0.1 START =====
function expandIpv6Hextets(ip) {
  const normalized = String(ip || "")
    .toLowerCase()
    .replace(/^\[|\]$/g, "");
  if (normalized.includes(".")) {
    // Dotted IPv4 tail (e.g. ::ffff:127.0.0.1) — split and convert last part later via caller.
  }
  const sides = normalized.split("::");
  if (sides.length > 2) return null;
  const head = sides[0] ? sides[0].split(":") : [];
  const tail = sides.length === 2 && sides[1] ? sides[1].split(":") : [];
  if (sides.length === 1) {
    if (head.length !== 8) return null;
    return head.map((h) => h || "0");
  }
  // Drop a trailing dotted IPv4 from tail for hextet count, expand as two hextets.
  let ipv4Tail = null;
  if (tail.length && /^\d+\.\d+\.\d+\.\d+$/.test(tail[tail.length - 1])) {
    ipv4Tail = tail.pop().split(".").map(Number);
  }
  const missing = 8 - head.length - tail.length - (ipv4Tail ? 2 : 0);
  if (missing < 0) return null;
  const mid = Array(missing).fill("0");
  const hextets = [...head, ...mid, ...tail];
  if (ipv4Tail) {
    hextets.push(((ipv4Tail[0] << 8) | ipv4Tail[1]).toString(16));
    hextets.push(((ipv4Tail[2] << 8) | ipv4Tail[3]).toString(16));
  }
  if (hextets.length !== 8) return null;
  return hextets.map((h) => h || "0");
}

function ipv4FromHextetPair(hi, lo) {
  const a = parseInt(hi, 16);
  const b = parseInt(lo, 16);
  if (!Number.isFinite(a) || !Number.isFinite(b)) return null;
  return `${(a >> 8) & 255}.${a & 255}.${(b >> 8) & 255}.${b & 255}`;
}

function isPrivateIp(ip) {
  if (!ip) return false;
  const clean = String(ip).replace(/^\[|\]$/g, "");
  if (net.isIPv4(clean)) {
    const parts = clean.split(".").map(Number);
    if (parts[0] === 10) return true;
    if (parts[0] === 127) return true;
    if (parts[0] === 0) return true;
    if (parts[0] === 169 && parts[1] === 254) return true;
    if (parts[0] === 192 && parts[1] === 168) return true;
    if (parts[0] === 172 && parts[1] >= 16 && parts[1] <= 31) return true;
    if (parts[0] === 100 && parts[1] >= 64 && parts[1] <= 127) return true; // CGNAT
    return false;
  }
  if (net.isIPv6(clean)) {
    const hextets = expandIpv6Hextets(clean);
    if (!hextets) return false;
    const first = parseInt(hextets[0], 16);
    // Loopback ::1 and unspecified ::
    const allZero = hextets.every((h) => parseInt(h, 16) === 0);
    if (allZero) return true;
    if (
      hextets.slice(0, 7).every((h) => parseInt(h, 16) === 0) &&
      parseInt(hextets[7], 16) === 1
    ) {
      return true;
    }
    // Unique local fc00::/7
    if ((first & 0xfe00) === 0xfc00) return true;
    // Link-local fe80::/10
    if ((first & 0xffc0) === 0xfe80) return true;
    // IPv4-mapped ::ffff:0:0/96 (dotted or hex, e.g. ::ffff:7f00:1)
    const mapped =
      hextets.slice(0, 5).every((h) => parseInt(h, 16) === 0) &&
      parseInt(hextets[5], 16) === 0xffff;
    if (mapped) {
      const v4 = ipv4FromHextetPair(hextets[6], hextets[7]);
      return v4 ? isPrivateIp(v4) : false;
    }
    // Deprecated IPv4-compatible ::a.b.c.d (hex form in last 32 bits)
    if (hextets.slice(0, 6).every((h) => parseInt(h, 16) === 0)) {
      const v4 = ipv4FromHextetPair(hextets[6], hextets[7]);
      if (v4 && v4 !== "0.0.0.0" && v4 !== "0.0.0.1") return isPrivateIp(v4);
    }
    return false;
  }
  return false;
}

// Supplement the immutable shared check with non-public special-use ranges.
function nonPublic(address) {
  if (!net.isIP(address) || isPrivateIp(address)) return true;
  if (net.isIPv4(address)) {
    const [a,b,c,d] = address.split(".").map(Number);
    return a >= 224 || (a === 192 && (
      (b === 0 && (c === 2 || (c === 0 && d !== 9 && d !== 10))) ||
      (b === 88 && c === 99))) ||
      (a === 198 && (b === 18 || b === 19 || (b === 51 && c === 100))) ||
      (a === 203 && b === 0 && c === 113);
  }
  const [a,b] = expandIpv6Hextets(address).map(h => parseInt(h,16));
  return (a & 0xe000) !== 0x2000 || a === 0x2002 ||
    (a === 0x2001 && (b < 0x200 || b === 0xdb8)) ||
    (a === 0x3fff && b < 0x1000);
}
// ===== mC0de net-safety v1.0.1 END =====
function rejectEmbeddedCredentials(parsed) {
  if (parsed.username || parsed.password) {
    const err = new Error("URL contains embedded credentials");
    err.code = "ERR_CREDENTIALS";
    throw err;
  }
}

function sameOrigin(a, b) {
  try {
    const ua = new URL(a);
    const ub = new URL(b);
    return ua.protocol === ub.protocol && ua.host === ub.host;
  } catch {
    return false;
  }
}

function originKey(urlString) {
  const u = new URL(urlString);
  return `${u.protocol}//${u.host}`;
}

function sanitizeMessage(msg) {
  let s = String(msg || "error");
  s = s.replace(/https?:\/\/[^\s)'"<>]+/gi, "[redacted-url]");
  s = s.replace(/\b[0-9a-f]{8,}[-_a-z0-9.]*\b/gi, "[redacted]");
  s = s.replace(/\/[^\s)'"<>]+/g, "[redacted-path]");
  if (s.length > 200) s = s.slice(0, 200);
  return s;
}

function printStderr(msg) {
  process.stderr.write(String(msg) + "\n");
}

function isIntegerString(v) {
  return /^-?\d+$/.test(String(v));
}

function parsePositiveInt(raw, { min, max, name }) {
  if (!isIntegerString(raw)) {
    const e = new Error(`Invalid ${name}: integer required`);
    e.code = "ERR_ARGS";
    throw e;
  }
  const n = Number(raw);
  if (!Number.isInteger(n) || n < min || n > max) {
    const e = new Error(`Invalid ${name}: must be ${min}-${max}`);
    e.code = "ERR_ARGS";
    throw e;
  }
  return n;
}

function validateSeedUrl(raw) {
  if (raw == null || String(raw).trim() === "") {
    const e = new Error("Missing seed URL");
    e.code = "ERR_ARGS";
    throw e;
  }
  const s = String(raw).trim();
  let u;
  try {
    u = new URL(s);
  } catch {
    const e = new Error("Invalid seed URL");
    e.code = "ERR_ARGS";
    throw e;
  }
  if (u.protocol !== "http:" && u.protocol !== "https:") {
    const e = new Error("Unsupported seed URL scheme");
    e.code = "ERR_ARGS";
    throw e;
  }
  if (!u.hostname) {
    const e = new Error("Invalid seed URL host");
    e.code = "ERR_ARGS";
    throw e;
  }
  // Relative rejection: URL constructor may accept weird forms; require absolute with host
  if (!/^https?:\/\//i.test(s)) {
    const e = new Error("Seed URL must be absolute http(s)");
    e.code = "ERR_ARGS";
    throw e;
  }
  if (u.username || u.password) {
    const e = new Error("Seed URL must not contain credentials");
    e.code = "ERR_ARGS";
    throw e;
  }
  if (s.includes('?')) {
    const e = new Error("Seed URL must not contain a query string");
    e.code = "ERR_ARGS";
    throw e;
  }
  if (s.includes('#')) {
    const e = new Error("Seed URL must not contain a fragment");
    e.code = "ERR_ARGS";
    throw e;
  }
  return u.toString();
}

function parseArgs(argv) {
  const args = Array.isArray(argv) ? argv.slice() : [];
  const out = {
    help: false,
    version: false,
    url: null,
    maxAssets: DEFAULT_MAX_ASSETS,
    maxRequests: DEFAULT_MAX_REQUESTS,
    timeoutMs: DEFAULT_TIMEOUT_MS,
    output: null,
    format: null,
    json: false,
  };
  const seen = new Set();
  let positional = null;

  for (let i = 0; i < args.length; i += 1) {
    const a = args[i];
    if (a === "--help" || a === "-h") {
      if (seen.has("help")) {
        const e = new Error("Duplicate flag: --help");
        e.code = "ERR_ARGS";
        throw e;
      }
      seen.add("help");
      out.help = true;
      continue;
    }
    if (a === "--version" || a === "-V") {
      if (seen.has("version")) {
        const e = new Error("Duplicate flag: --version");
        e.code = "ERR_ARGS";
        throw e;
      }
      seen.add("version");
      out.version = true;
      continue;
    }
    if (a === "--json") {
      if (seen.has("json")) {
        const e = new Error("Duplicate flag: --json");
        e.code = "ERR_ARGS";
        throw e;
      }
      seen.add("json");
      out.json = true;
      continue;
    }
    if (a === "--max-assets") {
      if (seen.has("max-assets")) {
        const e = new Error("Duplicate flag: --max-assets");
        e.code = "ERR_ARGS";
        throw e;
      }
      seen.add("max-assets");
      const v = args[++i];
      if (v == null || String(v).startsWith("-")) {
        const e = new Error("Missing value for --max-assets");
        e.code = "ERR_ARGS";
        throw e;
      }
      out.maxAssets = parsePositiveInt(v, {
        min: MIN_MAX_ASSETS,
        max: MAX_MAX_ASSETS,
        name: "--max-assets",
      });
      continue;
    }
    if (a === "--max-requests") {
      if (seen.has("max-requests")) {
        const e = new Error("Duplicate flag: --max-requests");
        e.code = "ERR_ARGS";
        throw e;
      }
      seen.add("max-requests");
      const v = args[++i];
      if (v == null || String(v).startsWith("-")) {
        const e = new Error("Missing value for --max-requests");
        e.code = "ERR_ARGS";
        throw e;
      }
      out.maxRequests = parsePositiveInt(v, {
        min: MIN_MAX_REQUESTS,
        max: MAX_MAX_REQUESTS,
        name: "--max-requests",
      });
      continue;
    }
    if (a === "--timeout") {
      if (seen.has("timeout")) {
        const e = new Error("Duplicate flag: --timeout");
        e.code = "ERR_ARGS";
        throw e;
      }
      seen.add("timeout");
      const v = args[++i];
      if (v == null || String(v).startsWith("-")) {
        const e = new Error("Missing value for --timeout");
        e.code = "ERR_ARGS";
        throw e;
      }
      out.timeoutMs = parsePositiveInt(v, {
        min: MIN_TIMEOUT_MS,
        max: MAX_TIMEOUT_MS,
        name: "--timeout",
      });
      continue;
    }
    if (a === "--output") {
      if (seen.has("output")) {
        const e = new Error("Duplicate flag: --output");
        e.code = "ERR_ARGS";
        throw e;
      }
      seen.add("output");
      const v = args[++i];
      if (v == null || String(v).startsWith("-")) {
        const e = new Error("Missing value for --output");
        e.code = "ERR_ARGS";
        throw e;
      }
      out.output = String(v);
      continue;
    }
    if (a === "--format") {
      if (seen.has("format")) {
        const e = new Error("Duplicate flag: --format");
        e.code = "ERR_ARGS";
        throw e;
      }
      seen.add("format");
      const v = args[++i];
      if (v == null || String(v).startsWith("-")) {
        const e = new Error("Missing value for --format");
        e.code = "ERR_ARGS";
        throw e;
      }
      const fmt = String(v).toLowerCase();
      if (!["json", "csv", "txt", "html"].includes(fmt)) {
        const e = new Error("Invalid --format");
        e.code = "ERR_ARGS";
        throw e;
      }
      out.format = fmt;
      continue;
    }
    if (a.startsWith("-")) {
      const e = new Error("Unknown option");
      e.code = "ERR_ARGS";
      throw e;
    }
    if (positional != null) {
      const e = new Error("Unexpected extra argument");
      e.code = "ERR_ARGS";
      throw e;
    }
    positional = a;
  }

  if (out.help || out.version) {
    if (args.length !== 1) {
      // help/version alone
      const only =
        (out.help && !out.version && args.length === 1 && (args[0] === "--help" || args[0] === "-h")) ||
        (out.version && !out.help && args.length === 1 && (args[0] === "--version" || args[0] === "-V"));
      if (!only) {
        const e = new Error("--help and --version must be used alone");
        e.code = "ERR_ARGS";
        throw e;
      }
    }
    return out;
  }

  if ((out.output && !out.format) || (!out.output && out.format)) {
    const e = new Error("--output and --format must be used together");
    e.code = "ERR_ARGS";
    throw e;
  }

  out.url = validateSeedUrl(positional);
  return out;
}

function helpText() {
  return `${PRODUCT_NAME} v${VERSION}

Usage:
  mc0de-asset-audit <absolute-http-or-https-url> [options]

Options:
  --max-assets N     Max unique assets to fetch (default ${DEFAULT_MAX_ASSETS}, range ${MIN_MAX_ASSETS}-${MAX_MAX_ASSETS})
  --max-requests N   Global HTTP request budget (default ${DEFAULT_MAX_REQUESTS}, range ${MIN_MAX_REQUESTS}-${MAX_MAX_REQUESTS})
  --timeout N        Per-request timeout in ms (default ${DEFAULT_TIMEOUT_MS}, range ${MIN_TIMEOUT_MS}-${MAX_TIMEOUT_MS})
  --output PATH      Write report exclusively to PATH (requires --format)
  --format FMT       Report format: json|csv|txt|html (requires --output)
  --json             Emit exactly one JSON object on stdout
  --help             Show help
  --version          Print ${VERSION}

Exit codes:
  0  Clean complete run (no findings)
  1  Invalid arguments, fatal seed failure, or export failure
  2  Findings at threshold and/or incomplete run

Privacy: never prints raw URLs, paths, queries, credentials, bodies, or headers.
`;
}

// HTML named character references, generated from the HTML5 entity table.
const namedEntities = new Map(Object.entries({"Aacute":"\u00c1","aacute":"\u00e1","Abreve":"\u0102","abreve":"\u0103","ac":"\u223e","acd":"\u223f","acE":"\u223e\u0333","Acirc":"\u00c2","acirc":"\u00e2","acute":"\u00b4","Acy":"\u0410","acy":"\u0430","AElig":"\u00c6","aelig":"\u00e6","af":"\u2061","Afr":"\ud835\udd04","afr":"\ud835\udd1e","Agrave":"\u00c0","agrave":"\u00e0","alefsym":"\u2135","aleph":"\u2135","Alpha":"\u0391","alpha":"\u03b1","Amacr":"\u0100","amacr":"\u0101","amalg":"\u2a3f","AMP":"&","amp":"&","And":"\u2a53","and":"\u2227","andand":"\u2a55","andd":"\u2a5c","andslope":"\u2a58","andv":"\u2a5a","ang":"\u2220","ange":"\u29a4","angle":"\u2220","angmsd":"\u2221","angmsdaa":"\u29a8","angmsdab":"\u29a9","angmsdac":"\u29aa","angmsdad":"\u29ab","angmsdae":"\u29ac","angmsdaf":"\u29ad","angmsdag":"\u29ae","angmsdah":"\u29af","angrt":"\u221f","angrtvb":"\u22be","angrtvbd":"\u299d","angsph":"\u2222","angst":"\u00c5","angzarr":"\u237c","Aogon":"\u0104","aogon":"\u0105","Aopf":"\ud835\udd38","aopf":"\ud835\udd52","ap":"\u2248","apacir":"\u2a6f","apE":"\u2a70","ape":"\u224a","apid":"\u224b","apos":"'","ApplyFunction":"\u2061","approx":"\u2248","approxeq":"\u224a","Aring":"\u00c5","aring":"\u00e5","Ascr":"\ud835\udc9c","ascr":"\ud835\udcb6","Assign":"\u2254","ast":"*","asymp":"\u2248","asympeq":"\u224d","Atilde":"\u00c3","atilde":"\u00e3","Auml":"\u00c4","auml":"\u00e4","awconint":"\u2233","awint":"\u2a11","backcong":"\u224c","backepsilon":"\u03f6","backprime":"\u2035","backsim":"\u223d","backsimeq":"\u22cd","Backslash":"\u2216","Barv":"\u2ae7","barvee":"\u22bd","Barwed":"\u2306","barwed":"\u2305","barwedge":"\u2305","bbrk":"\u23b5","bbrktbrk":"\u23b6","bcong":"\u224c","Bcy":"\u0411","bcy":"\u0431","bdquo":"\u201e","becaus":"\u2235","Because":"\u2235","because":"\u2235","bemptyv":"\u29b0","bepsi":"\u03f6","bernou":"\u212c","Bernoullis":"\u212c","Beta":"\u0392","beta":"\u03b2","beth":"\u2136","between":"\u226c","Bfr":"\ud835\udd05","bfr":"\ud835\udd1f","bigcap":"\u22c2","bigcirc":"\u25ef","bigcup":"\u22c3","bigodot":"\u2a00","bigoplus":"\u2a01","bigotimes":"\u2a02","bigsqcup":"\u2a06","bigstar":"\u2605","bigtriangledown":"\u25bd","bigtriangleup":"\u25b3","biguplus":"\u2a04","bigvee":"\u22c1","bigwedge":"\u22c0","bkarow":"\u290d","blacklozenge":"\u29eb","blacksquare":"\u25aa","blacktriangle":"\u25b4","blacktriangledown":"\u25be","blacktriangleleft":"\u25c2","blacktriangleright":"\u25b8","blank":"\u2423","blk12":"\u2592","blk14":"\u2591","blk34":"\u2593","block":"\u2588","bne":"=\u20e5","bnequiv":"\u2261\u20e5","bNot":"\u2aed","bnot":"\u2310","Bopf":"\ud835\udd39","bopf":"\ud835\udd53","bot":"\u22a5","bottom":"\u22a5","bowtie":"\u22c8","boxbox":"\u29c9","boxDL":"\u2557","boxDl":"\u2556","boxdL":"\u2555","boxdl":"\u2510","boxDR":"\u2554","boxDr":"\u2553","boxdR":"\u2552","boxdr":"\u250c","boxH":"\u2550","boxh":"\u2500","boxHD":"\u2566","boxHd":"\u2564","boxhD":"\u2565","boxhd":"\u252c","boxHU":"\u2569","boxHu":"\u2567","boxhU":"\u2568","boxhu":"\u2534","boxminus":"\u229f","boxplus":"\u229e","boxtimes":"\u22a0","boxUL":"\u255d","boxUl":"\u255c","boxuL":"\u255b","boxul":"\u2518","boxUR":"\u255a","boxUr":"\u2559","boxuR":"\u2558","boxur":"\u2514","boxV":"\u2551","boxv":"\u2502","boxVH":"\u256c","boxVh":"\u256b","boxvH":"\u256a","boxvh":"\u253c","boxVL":"\u2563","boxVl":"\u2562","boxvL":"\u2561","boxvl":"\u2524","boxVR":"\u2560","boxVr":"\u255f","boxvR":"\u255e","boxvr":"\u251c","bprime":"\u2035","Breve":"\u02d8","breve":"\u02d8","brvbar":"\u00a6","Bscr":"\u212c","bscr":"\ud835\udcb7","bsemi":"\u204f","bsim":"\u223d","bsime":"\u22cd","bsol":"\\","bsolb":"\u29c5","bsolhsub":"\u27c8","bull":"\u2022","bullet":"\u2022","bump":"\u224e","bumpE":"\u2aae","bumpe":"\u224f","Bumpeq":"\u224e","bumpeq":"\u224f","Cacute":"\u0106","cacute":"\u0107","Cap":"\u22d2","cap":"\u2229","capand":"\u2a44","capbrcup":"\u2a49","capcap":"\u2a4b","capcup":"\u2a47","capdot":"\u2a40","CapitalDifferentialD":"\u2145","caps":"\u2229\ufe00","caret":"\u2041","caron":"\u02c7","Cayleys":"\u212d","ccaps":"\u2a4d","Ccaron":"\u010c","ccaron":"\u010d","Ccedil":"\u00c7","ccedil":"\u00e7","Ccirc":"\u0108","ccirc":"\u0109","Cconint":"\u2230","ccups":"\u2a4c","ccupssm":"\u2a50","Cdot":"\u010a","cdot":"\u010b","cedil":"\u00b8","Cedilla":"\u00b8","cemptyv":"\u29b2","cent":"\u00a2","CenterDot":"\u00b7","centerdot":"\u00b7","Cfr":"\u212d","cfr":"\ud835\udd20","CHcy":"\u0427","chcy":"\u0447","check":"\u2713","checkmark":"\u2713","Chi":"\u03a7","chi":"\u03c7","cir":"\u25cb","circ":"\u02c6","circeq":"\u2257","circlearrowleft":"\u21ba","circlearrowright":"\u21bb","circledast":"\u229b","circledcirc":"\u229a","circleddash":"\u229d","CircleDot":"\u2299","circledR":"\u00ae","circledS":"\u24c8","CircleMinus":"\u2296","CirclePlus":"\u2295","CircleTimes":"\u2297","cirE":"\u29c3","cire":"\u2257","cirfnint":"\u2a10","cirmid":"\u2aef","cirscir":"\u29c2","ClockwiseContourIntegral":"\u2232","CloseCurlyDoubleQuote":"\u201d","CloseCurlyQuote":"\u2019","clubs":"\u2663","clubsuit":"\u2663","Colon":"\u2237","colon":":","Colone":"\u2a74","colone":"\u2254","coloneq":"\u2254","comma":",","commat":"@","comp":"\u2201","compfn":"\u2218","complement":"\u2201","complexes":"\u2102","cong":"\u2245","congdot":"\u2a6d","Congruent":"\u2261","Conint":"\u222f","conint":"\u222e","ContourIntegral":"\u222e","Copf":"\u2102","copf":"\ud835\udd54","coprod":"\u2210","Coproduct":"\u2210","COPY":"\u00a9","copy":"\u00a9","copysr":"\u2117","CounterClockwiseContourIntegral":"\u2233","crarr":"\u21b5","Cross":"\u2a2f","cross":"\u2717","Cscr":"\ud835\udc9e","cscr":"\ud835\udcb8","csub":"\u2acf","csube":"\u2ad1","csup":"\u2ad0","csupe":"\u2ad2","ctdot":"\u22ef","cudarrl":"\u2938","cudarrr":"\u2935","cuepr":"\u22de","cuesc":"\u22df","cularr":"\u21b6","cularrp":"\u293d","Cup":"\u22d3","cup":"\u222a","cupbrcap":"\u2a48","CupCap":"\u224d","cupcap":"\u2a46","cupcup":"\u2a4a","cupdot":"\u228d","cupor":"\u2a45","cups":"\u222a\ufe00","curarr":"\u21b7","curarrm":"\u293c","curlyeqprec":"\u22de","curlyeqsucc":"\u22df","curlyvee":"\u22ce","curlywedge":"\u22cf","curren":"\u00a4","curvearrowleft":"\u21b6","curvearrowright":"\u21b7","cuvee":"\u22ce","cuwed":"\u22cf","cwconint":"\u2232","cwint":"\u2231","cylcty":"\u232d","Dagger":"\u2021","dagger":"\u2020","daleth":"\u2138","Darr":"\u21a1","dArr":"\u21d3","darr":"\u2193","dash":"\u2010","Dashv":"\u2ae4","dashv":"\u22a3","dbkarow":"\u290f","dblac":"\u02dd","Dcaron":"\u010e","dcaron":"\u010f","Dcy":"\u0414","dcy":"\u0434","DD":"\u2145","dd":"\u2146","ddagger":"\u2021","ddarr":"\u21ca","DDotrahd":"\u2911","ddotseq":"\u2a77","deg":"\u00b0","Del":"\u2207","Delta":"\u0394","delta":"\u03b4","demptyv":"\u29b1","dfisht":"\u297f","Dfr":"\ud835\udd07","dfr":"\ud835\udd21","dHar":"\u2965","dharl":"\u21c3","dharr":"\u21c2","DiacriticalAcute":"\u00b4","DiacriticalDot":"\u02d9","DiacriticalDoubleAcute":"\u02dd","DiacriticalGrave":"`","DiacriticalTilde":"\u02dc","diam":"\u22c4","Diamond":"\u22c4","diamond":"\u22c4","diamondsuit":"\u2666","diams":"\u2666","die":"\u00a8","DifferentialD":"\u2146","digamma":"\u03dd","disin":"\u22f2","div":"\u00f7","divide":"\u00f7","divideontimes":"\u22c7","divonx":"\u22c7","DJcy":"\u0402","djcy":"\u0452","dlcorn":"\u231e","dlcrop":"\u230d","dollar":"$","Dopf":"\ud835\udd3b","dopf":"\ud835\udd55","Dot":"\u00a8","dot":"\u02d9","DotDot":"\u20dc","doteq":"\u2250","doteqdot":"\u2251","DotEqual":"\u2250","dotminus":"\u2238","dotplus":"\u2214","dotsquare":"\u22a1","doublebarwedge":"\u2306","DoubleContourIntegral":"\u222f","DoubleDot":"\u00a8","DoubleDownArrow":"\u21d3","DoubleLeftArrow":"\u21d0","DoubleLeftRightArrow":"\u21d4","DoubleLeftTee":"\u2ae4","DoubleLongLeftArrow":"\u27f8","DoubleLongLeftRightArrow":"\u27fa","DoubleLongRightArrow":"\u27f9","DoubleRightArrow":"\u21d2","DoubleRightTee":"\u22a8","DoubleUpArrow":"\u21d1","DoubleUpDownArrow":"\u21d5","DoubleVerticalBar":"\u2225","DownArrow":"\u2193","Downarrow":"\u21d3","downarrow":"\u2193","DownArrowBar":"\u2913","DownArrowUpArrow":"\u21f5","DownBreve":"\u0311","downdownarrows":"\u21ca","downharpoonleft":"\u21c3","downharpoonright":"\u21c2","DownLeftRightVector":"\u2950","DownLeftTeeVector":"\u295e","DownLeftVector":"\u21bd","DownLeftVectorBar":"\u2956","DownRightTeeVector":"\u295f","DownRightVector":"\u21c1","DownRightVectorBar":"\u2957","DownTee":"\u22a4","DownTeeArrow":"\u21a7","drbkarow":"\u2910","drcorn":"\u231f","drcrop":"\u230c","Dscr":"\ud835\udc9f","dscr":"\ud835\udcb9","DScy":"\u0405","dscy":"\u0455","dsol":"\u29f6","Dstrok":"\u0110","dstrok":"\u0111","dtdot":"\u22f1","dtri":"\u25bf","dtrif":"\u25be","duarr":"\u21f5","duhar":"\u296f","dwangle":"\u29a6","DZcy":"\u040f","dzcy":"\u045f","dzigrarr":"\u27ff","Eacute":"\u00c9","eacute":"\u00e9","easter":"\u2a6e","Ecaron":"\u011a","ecaron":"\u011b","ecir":"\u2256","Ecirc":"\u00ca","ecirc":"\u00ea","ecolon":"\u2255","Ecy":"\u042d","ecy":"\u044d","eDDot":"\u2a77","Edot":"\u0116","eDot":"\u2251","edot":"\u0117","ee":"\u2147","efDot":"\u2252","Efr":"\ud835\udd08","efr":"\ud835\udd22","eg":"\u2a9a","Egrave":"\u00c8","egrave":"\u00e8","egs":"\u2a96","egsdot":"\u2a98","el":"\u2a99","Element":"\u2208","elinters":"\u23e7","ell":"\u2113","els":"\u2a95","elsdot":"\u2a97","Emacr":"\u0112","emacr":"\u0113","empty":"\u2205","emptyset":"\u2205","EmptySmallSquare":"\u25fb","emptyv":"\u2205","EmptyVerySmallSquare":"\u25ab","emsp13":"\u2004","emsp14":"\u2005","emsp":"\u2003","ENG":"\u014a","eng":"\u014b","ensp":"\u2002","Eogon":"\u0118","eogon":"\u0119","Eopf":"\ud835\udd3c","eopf":"\ud835\udd56","epar":"\u22d5","eparsl":"\u29e3","eplus":"\u2a71","epsi":"\u03b5","Epsilon":"\u0395","epsilon":"\u03b5","epsiv":"\u03f5","eqcirc":"\u2256","eqcolon":"\u2255","eqsim":"\u2242","eqslantgtr":"\u2a96","eqslantless":"\u2a95","Equal":"\u2a75","equals":"=","EqualTilde":"\u2242","equest":"\u225f","Equilibrium":"\u21cc","equiv":"\u2261","equivDD":"\u2a78","eqvparsl":"\u29e5","erarr":"\u2971","erDot":"\u2253","Escr":"\u2130","escr":"\u212f","esdot":"\u2250","Esim":"\u2a73","esim":"\u2242","Eta":"\u0397","eta":"\u03b7","ETH":"\u00d0","eth":"\u00f0","Euml":"\u00cb","euml":"\u00eb","euro":"\u20ac","excl":"!","exist":"\u2203","Exists":"\u2203","expectation":"\u2130","ExponentialE":"\u2147","exponentiale":"\u2147","fallingdotseq":"\u2252","Fcy":"\u0424","fcy":"\u0444","female":"\u2640","ffilig":"\ufb03","fflig":"\ufb00","ffllig":"\ufb04","Ffr":"\ud835\udd09","ffr":"\ud835\udd23","filig":"\ufb01","FilledSmallSquare":"\u25fc","FilledVerySmallSquare":"\u25aa","fjlig":"fj","flat":"\u266d","fllig":"\ufb02","fltns":"\u25b1","fnof":"\u0192","Fopf":"\ud835\udd3d","fopf":"\ud835\udd57","ForAll":"\u2200","forall":"\u2200","fork":"\u22d4","forkv":"\u2ad9","Fouriertrf":"\u2131","fpartint":"\u2a0d","frac12":"\u00bd","frac13":"\u2153","frac14":"\u00bc","frac15":"\u2155","frac16":"\u2159","frac18":"\u215b","frac23":"\u2154","frac25":"\u2156","frac34":"\u00be","frac35":"\u2157","frac38":"\u215c","frac45":"\u2158","frac56":"\u215a","frac58":"\u215d","frac78":"\u215e","frasl":"\u2044","frown":"\u2322","Fscr":"\u2131","fscr":"\ud835\udcbb","gacute":"\u01f5","Gamma":"\u0393","gamma":"\u03b3","Gammad":"\u03dc","gammad":"\u03dd","gap":"\u2a86","Gbreve":"\u011e","gbreve":"\u011f","Gcedil":"\u0122","Gcirc":"\u011c","gcirc":"\u011d","Gcy":"\u0413","gcy":"\u0433","Gdot":"\u0120","gdot":"\u0121","gE":"\u2267","ge":"\u2265","gEl":"\u2a8c","gel":"\u22db","geq":"\u2265","geqq":"\u2267","geqslant":"\u2a7e","ges":"\u2a7e","gescc":"\u2aa9","gesdot":"\u2a80","gesdoto":"\u2a82","gesdotol":"\u2a84","gesl":"\u22db\ufe00","gesles":"\u2a94","Gfr":"\ud835\udd0a","gfr":"\ud835\udd24","Gg":"\u22d9","gg":"\u226b","ggg":"\u22d9","gimel":"\u2137","GJcy":"\u0403","gjcy":"\u0453","gl":"\u2277","gla":"\u2aa5","glE":"\u2a92","glj":"\u2aa4","gnap":"\u2a8a","gnapprox":"\u2a8a","gnE":"\u2269","gne":"\u2a88","gneq":"\u2a88","gneqq":"\u2269","gnsim":"\u22e7","Gopf":"\ud835\udd3e","gopf":"\ud835\udd58","grave":"`","GreaterEqual":"\u2265","GreaterEqualLess":"\u22db","GreaterFullEqual":"\u2267","GreaterGreater":"\u2aa2","GreaterLess":"\u2277","GreaterSlantEqual":"\u2a7e","GreaterTilde":"\u2273","Gscr":"\ud835\udca2","gscr":"\u210a","gsim":"\u2273","gsime":"\u2a8e","gsiml":"\u2a90","GT":">","Gt":"\u226b","gt":">","gtcc":"\u2aa7","gtcir":"\u2a7a","gtdot":"\u22d7","gtlPar":"\u2995","gtquest":"\u2a7c","gtrapprox":"\u2a86","gtrarr":"\u2978","gtrdot":"\u22d7","gtreqless":"\u22db","gtreqqless":"\u2a8c","gtrless":"\u2277","gtrsim":"\u2273","gvertneqq":"\u2269\ufe00","gvnE":"\u2269\ufe00","Hacek":"\u02c7","hairsp":"\u200a","half":"\u00bd","hamilt":"\u210b","HARDcy":"\u042a","hardcy":"\u044a","hArr":"\u21d4","harr":"\u2194","harrcir":"\u2948","harrw":"\u21ad","Hat":"^","hbar":"\u210f","Hcirc":"\u0124","hcirc":"\u0125","hearts":"\u2665","heartsuit":"\u2665","hellip":"\u2026","hercon":"\u22b9","Hfr":"\u210c","hfr":"\ud835\udd25","HilbertSpace":"\u210b","hksearow":"\u2925","hkswarow":"\u2926","hoarr":"\u21ff","homtht":"\u223b","hookleftarrow":"\u21a9","hookrightarrow":"\u21aa","Hopf":"\u210d","hopf":"\ud835\udd59","horbar":"\u2015","HorizontalLine":"\u2500","Hscr":"\u210b","hscr":"\ud835\udcbd","hslash":"\u210f","Hstrok":"\u0126","hstrok":"\u0127","HumpDownHump":"\u224e","HumpEqual":"\u224f","hybull":"\u2043","hyphen":"\u2010","Iacute":"\u00cd","iacute":"\u00ed","ic":"\u2063","Icirc":"\u00ce","icirc":"\u00ee","Icy":"\u0418","icy":"\u0438","Idot":"\u0130","IEcy":"\u0415","iecy":"\u0435","iexcl":"\u00a1","iff":"\u21d4","Ifr":"\u2111","ifr":"\ud835\udd26","Igrave":"\u00cc","igrave":"\u00ec","ii":"\u2148","iiiint":"\u2a0c","iiint":"\u222d","iinfin":"\u29dc","iiota":"\u2129","IJlig":"\u0132","ijlig":"\u0133","Im":"\u2111","Imacr":"\u012a","imacr":"\u012b","image":"\u2111","ImaginaryI":"\u2148","imagline":"\u2110","imagpart":"\u2111","imath":"\u0131","imof":"\u22b7","imped":"\u01b5","Implies":"\u21d2","in":"\u2208","incare":"\u2105","infin":"\u221e","infintie":"\u29dd","inodot":"\u0131","Int":"\u222c","int":"\u222b","intcal":"\u22ba","integers":"\u2124","Integral":"\u222b","intercal":"\u22ba","Intersection":"\u22c2","intlarhk":"\u2a17","intprod":"\u2a3c","InvisibleComma":"\u2063","InvisibleTimes":"\u2062","IOcy":"\u0401","iocy":"\u0451","Iogon":"\u012e","iogon":"\u012f","Iopf":"\ud835\udd40","iopf":"\ud835\udd5a","Iota":"\u0399","iota":"\u03b9","iprod":"\u2a3c","iquest":"\u00bf","Iscr":"\u2110","iscr":"\ud835\udcbe","isin":"\u2208","isindot":"\u22f5","isinE":"\u22f9","isins":"\u22f4","isinsv":"\u22f3","isinv":"\u2208","it":"\u2062","Itilde":"\u0128","itilde":"\u0129","Iukcy":"\u0406","iukcy":"\u0456","Iuml":"\u00cf","iuml":"\u00ef","Jcirc":"\u0134","jcirc":"\u0135","Jcy":"\u0419","jcy":"\u0439","Jfr":"\ud835\udd0d","jfr":"\ud835\udd27","jmath":"\u0237","Jopf":"\ud835\udd41","jopf":"\ud835\udd5b","Jscr":"\ud835\udca5","jscr":"\ud835\udcbf","Jsercy":"\u0408","jsercy":"\u0458","Jukcy":"\u0404","jukcy":"\u0454","Kappa":"\u039a","kappa":"\u03ba","kappav":"\u03f0","Kcedil":"\u0136","kcedil":"\u0137","Kcy":"\u041a","kcy":"\u043a","Kfr":"\ud835\udd0e","kfr":"\ud835\udd28","kgreen":"\u0138","KHcy":"\u0425","khcy":"\u0445","KJcy":"\u040c","kjcy":"\u045c","Kopf":"\ud835\udd42","kopf":"\ud835\udd5c","Kscr":"\ud835\udca6","kscr":"\ud835\udcc0","lAarr":"\u21da","Lacute":"\u0139","lacute":"\u013a","laemptyv":"\u29b4","lagran":"\u2112","Lambda":"\u039b","lambda":"\u03bb","Lang":"\u27ea","lang":"\u27e8","langd":"\u2991","langle":"\u27e8","lap":"\u2a85","Laplacetrf":"\u2112","laquo":"\u00ab","Larr":"\u219e","lArr":"\u21d0","larr":"\u2190","larrb":"\u21e4","larrbfs":"\u291f","larrfs":"\u291d","larrhk":"\u21a9","larrlp":"\u21ab","larrpl":"\u2939","larrsim":"\u2973","larrtl":"\u21a2","lat":"\u2aab","lAtail":"\u291b","latail":"\u2919","late":"\u2aad","lates":"\u2aad\ufe00","lBarr":"\u290e","lbarr":"\u290c","lbbrk":"\u2772","lbrace":"{","lbrack":"[","lbrke":"\u298b","lbrksld":"\u298f","lbrkslu":"\u298d","Lcaron":"\u013d","lcaron":"\u013e","Lcedil":"\u013b","lcedil":"\u013c","lceil":"\u2308","lcub":"{","Lcy":"\u041b","lcy":"\u043b","ldca":"\u2936","ldquo":"\u201c","ldquor":"\u201e","ldrdhar":"\u2967","ldrushar":"\u294b","ldsh":"\u21b2","lE":"\u2266","le":"\u2264","LeftAngleBracket":"\u27e8","LeftArrow":"\u2190","Leftarrow":"\u21d0","leftarrow":"\u2190","LeftArrowBar":"\u21e4","LeftArrowRightArrow":"\u21c6","leftarrowtail":"\u21a2","LeftCeiling":"\u2308","LeftDoubleBracket":"\u27e6","LeftDownTeeVector":"\u2961","LeftDownVector":"\u21c3","LeftDownVectorBar":"\u2959","LeftFloor":"\u230a","leftharpoondown":"\u21bd","leftharpoonup":"\u21bc","leftleftarrows":"\u21c7","LeftRightArrow":"\u2194","Leftrightarrow":"\u21d4","leftrightarrow":"\u2194","leftrightarrows":"\u21c6","leftrightharpoons":"\u21cb","leftrightsquigarrow":"\u21ad","LeftRightVector":"\u294e","LeftTee":"\u22a3","LeftTeeArrow":"\u21a4","LeftTeeVector":"\u295a","leftthreetimes":"\u22cb","LeftTriangle":"\u22b2","LeftTriangleBar":"\u29cf","LeftTriangleEqual":"\u22b4","LeftUpDownVector":"\u2951","LeftUpTeeVector":"\u2960","LeftUpVector":"\u21bf","LeftUpVectorBar":"\u2958","LeftVector":"\u21bc","LeftVectorBar":"\u2952","lEg":"\u2a8b","leg":"\u22da","leq":"\u2264","leqq":"\u2266","leqslant":"\u2a7d","les":"\u2a7d","lescc":"\u2aa8","lesdot":"\u2a7f","lesdoto":"\u2a81","lesdotor":"\u2a83","lesg":"\u22da\ufe00","lesges":"\u2a93","lessapprox":"\u2a85","lessdot":"\u22d6","lesseqgtr":"\u22da","lesseqqgtr":"\u2a8b","LessEqualGreater":"\u22da","LessFullEqual":"\u2266","LessGreater":"\u2276","lessgtr":"\u2276","LessLess":"\u2aa1","lesssim":"\u2272","LessSlantEqual":"\u2a7d","LessTilde":"\u2272","lfisht":"\u297c","lfloor":"\u230a","Lfr":"\ud835\udd0f","lfr":"\ud835\udd29","lg":"\u2276","lgE":"\u2a91","lHar":"\u2962","lhard":"\u21bd","lharu":"\u21bc","lharul":"\u296a","lhblk":"\u2584","LJcy":"\u0409","ljcy":"\u0459","Ll":"\u22d8","ll":"\u226a","llarr":"\u21c7","llcorner":"\u231e","Lleftarrow":"\u21da","llhard":"\u296b","lltri":"\u25fa","Lmidot":"\u013f","lmidot":"\u0140","lmoust":"\u23b0","lmoustache":"\u23b0","lnap":"\u2a89","lnapprox":"\u2a89","lnE":"\u2268","lne":"\u2a87","lneq":"\u2a87","lneqq":"\u2268","lnsim":"\u22e6","loang":"\u27ec","loarr":"\u21fd","lobrk":"\u27e6","LongLeftArrow":"\u27f5","Longleftarrow":"\u27f8","longleftarrow":"\u27f5","LongLeftRightArrow":"\u27f7","Longleftrightarrow":"\u27fa","longleftrightarrow":"\u27f7","longmapsto":"\u27fc","LongRightArrow":"\u27f6","Longrightarrow":"\u27f9","longrightarrow":"\u27f6","looparrowleft":"\u21ab","looparrowright":"\u21ac","lopar":"\u2985","Lopf":"\ud835\udd43","lopf":"\ud835\udd5d","loplus":"\u2a2d","lotimes":"\u2a34","lowast":"\u2217","lowbar":"_","LowerLeftArrow":"\u2199","LowerRightArrow":"\u2198","loz":"\u25ca","lozenge":"\u25ca","lozf":"\u29eb","lpar":"(","lparlt":"\u2993","lrarr":"\u21c6","lrcorner":"\u231f","lrhar":"\u21cb","lrhard":"\u296d","lrm":"\u200e","lrtri":"\u22bf","lsaquo":"\u2039","Lscr":"\u2112","lscr":"\ud835\udcc1","Lsh":"\u21b0","lsh":"\u21b0","lsim":"\u2272","lsime":"\u2a8d","lsimg":"\u2a8f","lsqb":"[","lsquo":"\u2018","lsquor":"\u201a","Lstrok":"\u0141","lstrok":"\u0142","LT":"<","Lt":"\u226a","lt":"<","ltcc":"\u2aa6","ltcir":"\u2a79","ltdot":"\u22d6","lthree":"\u22cb","ltimes":"\u22c9","ltlarr":"\u2976","ltquest":"\u2a7b","ltri":"\u25c3","ltrie":"\u22b4","ltrif":"\u25c2","ltrPar":"\u2996","lurdshar":"\u294a","luruhar":"\u2966","lvertneqq":"\u2268\ufe00","lvnE":"\u2268\ufe00","macr":"\u00af","male":"\u2642","malt":"\u2720","maltese":"\u2720","Map":"\u2905","map":"\u21a6","mapsto":"\u21a6","mapstodown":"\u21a7","mapstoleft":"\u21a4","mapstoup":"\u21a5","marker":"\u25ae","mcomma":"\u2a29","Mcy":"\u041c","mcy":"\u043c","mdash":"\u2014","mDDot":"\u223a","measuredangle":"\u2221","MediumSpace":"\u205f","Mellintrf":"\u2133","Mfr":"\ud835\udd10","mfr":"\ud835\udd2a","mho":"\u2127","micro":"\u00b5","mid":"\u2223","midast":"*","midcir":"\u2af0","middot":"\u00b7","minus":"\u2212","minusb":"\u229f","minusd":"\u2238","minusdu":"\u2a2a","MinusPlus":"\u2213","mlcp":"\u2adb","mldr":"\u2026","mnplus":"\u2213","models":"\u22a7","Mopf":"\ud835\udd44","mopf":"\ud835\udd5e","mp":"\u2213","Mscr":"\u2133","mscr":"\ud835\udcc2","mstpos":"\u223e","Mu":"\u039c","mu":"\u03bc","multimap":"\u22b8","mumap":"\u22b8","nabla":"\u2207","Nacute":"\u0143","nacute":"\u0144","nang":"\u2220\u20d2","nap":"\u2249","napE":"\u2a70\u0338","napid":"\u224b\u0338","napos":"\u0149","napprox":"\u2249","natur":"\u266e","natural":"\u266e","naturals":"\u2115","nbsp":"\u00a0","nbump":"\u224e\u0338","nbumpe":"\u224f\u0338","ncap":"\u2a43","Ncaron":"\u0147","ncaron":"\u0148","Ncedil":"\u0145","ncedil":"\u0146","ncong":"\u2247","ncongdot":"\u2a6d\u0338","ncup":"\u2a42","Ncy":"\u041d","ncy":"\u043d","ndash":"\u2013","ne":"\u2260","nearhk":"\u2924","neArr":"\u21d7","nearr":"\u2197","nearrow":"\u2197","nedot":"\u2250\u0338","NegativeMediumSpace":"\u200b","NegativeThickSpace":"\u200b","NegativeThinSpace":"\u200b","NegativeVeryThinSpace":"\u200b","nequiv":"\u2262","nesear":"\u2928","nesim":"\u2242\u0338","NestedGreaterGreater":"\u226b","NestedLessLess":"\u226a","NewLine":"\n","nexist":"\u2204","nexists":"\u2204","Nfr":"\ud835\udd11","nfr":"\ud835\udd2b","ngE":"\u2267\u0338","nge":"\u2271","ngeq":"\u2271","ngeqq":"\u2267\u0338","ngeqslant":"\u2a7e\u0338","nges":"\u2a7e\u0338","nGg":"\u22d9\u0338","ngsim":"\u2275","nGt":"\u226b\u20d2","ngt":"\u226f","ngtr":"\u226f","nGtv":"\u226b\u0338","nhArr":"\u21ce","nharr":"\u21ae","nhpar":"\u2af2","ni":"\u220b","nis":"\u22fc","nisd":"\u22fa","niv":"\u220b","NJcy":"\u040a","njcy":"\u045a","nlArr":"\u21cd","nlarr":"\u219a","nldr":"\u2025","nlE":"\u2266\u0338","nle":"\u2270","nLeftarrow":"\u21cd","nleftarrow":"\u219a","nLeftrightarrow":"\u21ce","nleftrightarrow":"\u21ae","nleq":"\u2270","nleqq":"\u2266\u0338","nleqslant":"\u2a7d\u0338","nles":"\u2a7d\u0338","nless":"\u226e","nLl":"\u22d8\u0338","nlsim":"\u2274","nLt":"\u226a\u20d2","nlt":"\u226e","nltri":"\u22ea","nltrie":"\u22ec","nLtv":"\u226a\u0338","nmid":"\u2224","NoBreak":"\u2060","NonBreakingSpace":"\u00a0","Nopf":"\u2115","nopf":"\ud835\udd5f","Not":"\u2aec","not":"\u00ac","NotCongruent":"\u2262","NotCupCap":"\u226d","NotDoubleVerticalBar":"\u2226","NotElement":"\u2209","NotEqual":"\u2260","NotEqualTilde":"\u2242\u0338","NotExists":"\u2204","NotGreater":"\u226f","NotGreaterEqual":"\u2271","NotGreaterFullEqual":"\u2267\u0338","NotGreaterGreater":"\u226b\u0338","NotGreaterLess":"\u2279","NotGreaterSlantEqual":"\u2a7e\u0338","NotGreaterTilde":"\u2275","NotHumpDownHump":"\u224e\u0338","NotHumpEqual":"\u224f\u0338","notin":"\u2209","notindot":"\u22f5\u0338","notinE":"\u22f9\u0338","notinva":"\u2209","notinvb":"\u22f7","notinvc":"\u22f6","NotLeftTriangle":"\u22ea","NotLeftTriangleBar":"\u29cf\u0338","NotLeftTriangleEqual":"\u22ec","NotLess":"\u226e","NotLessEqual":"\u2270","NotLessGreater":"\u2278","NotLessLess":"\u226a\u0338","NotLessSlantEqual":"\u2a7d\u0338","NotLessTilde":"\u2274","NotNestedGreaterGreater":"\u2aa2\u0338","NotNestedLessLess":"\u2aa1\u0338","notni":"\u220c","notniva":"\u220c","notnivb":"\u22fe","notnivc":"\u22fd","NotPrecedes":"\u2280","NotPrecedesEqual":"\u2aaf\u0338","NotPrecedesSlantEqual":"\u22e0","NotReverseElement":"\u220c","NotRightTriangle":"\u22eb","NotRightTriangleBar":"\u29d0\u0338","NotRightTriangleEqual":"\u22ed","NotSquareSubset":"\u228f\u0338","NotSquareSubsetEqual":"\u22e2","NotSquareSuperset":"\u2290\u0338","NotSquareSupersetEqual":"\u22e3","NotSubset":"\u2282\u20d2","NotSubsetEqual":"\u2288","NotSucceeds":"\u2281","NotSucceedsEqual":"\u2ab0\u0338","NotSucceedsSlantEqual":"\u22e1","NotSucceedsTilde":"\u227f\u0338","NotSuperset":"\u2283\u20d2","NotSupersetEqual":"\u2289","NotTilde":"\u2241","NotTildeEqual":"\u2244","NotTildeFullEqual":"\u2247","NotTildeTilde":"\u2249","NotVerticalBar":"\u2224","npar":"\u2226","nparallel":"\u2226","nparsl":"\u2afd\u20e5","npart":"\u2202\u0338","npolint":"\u2a14","npr":"\u2280","nprcue":"\u22e0","npre":"\u2aaf\u0338","nprec":"\u2280","npreceq":"\u2aaf\u0338","nrArr":"\u21cf","nrarr":"\u219b","nrarrc":"\u2933\u0338","nrarrw":"\u219d\u0338","nRightarrow":"\u21cf","nrightarrow":"\u219b","nrtri":"\u22eb","nrtrie":"\u22ed","nsc":"\u2281","nsccue":"\u22e1","nsce":"\u2ab0\u0338","Nscr":"\ud835\udca9","nscr":"\ud835\udcc3","nshortmid":"\u2224","nshortparallel":"\u2226","nsim":"\u2241","nsime":"\u2244","nsimeq":"\u2244","nsmid":"\u2224","nspar":"\u2226","nsqsube":"\u22e2","nsqsupe":"\u22e3","nsub":"\u2284","nsubE":"\u2ac5\u0338","nsube":"\u2288","nsubset":"\u2282\u20d2","nsubseteq":"\u2288","nsubseteqq":"\u2ac5\u0338","nsucc":"\u2281","nsucceq":"\u2ab0\u0338","nsup":"\u2285","nsupE":"\u2ac6\u0338","nsupe":"\u2289","nsupset":"\u2283\u20d2","nsupseteq":"\u2289","nsupseteqq":"\u2ac6\u0338","ntgl":"\u2279","Ntilde":"\u00d1","ntilde":"\u00f1","ntlg":"\u2278","ntriangleleft":"\u22ea","ntrianglelefteq":"\u22ec","ntriangleright":"\u22eb","ntrianglerighteq":"\u22ed","Nu":"\u039d","nu":"\u03bd","num":"#","numero":"\u2116","numsp":"\u2007","nvap":"\u224d\u20d2","nVDash":"\u22af","nVdash":"\u22ae","nvDash":"\u22ad","nvdash":"\u22ac","nvge":"\u2265\u20d2","nvgt":">\u20d2","nvHarr":"\u2904","nvinfin":"\u29de","nvlArr":"\u2902","nvle":"\u2264\u20d2","nvlt":"<\u20d2","nvltrie":"\u22b4\u20d2","nvrArr":"\u2903","nvrtrie":"\u22b5\u20d2","nvsim":"\u223c\u20d2","nwarhk":"\u2923","nwArr":"\u21d6","nwarr":"\u2196","nwarrow":"\u2196","nwnear":"\u2927","Oacute":"\u00d3","oacute":"\u00f3","oast":"\u229b","ocir":"\u229a","Ocirc":"\u00d4","ocirc":"\u00f4","Ocy":"\u041e","ocy":"\u043e","odash":"\u229d","Odblac":"\u0150","odblac":"\u0151","odiv":"\u2a38","odot":"\u2299","odsold":"\u29bc","OElig":"\u0152","oelig":"\u0153","ofcir":"\u29bf","Ofr":"\ud835\udd12","ofr":"\ud835\udd2c","ogon":"\u02db","Ograve":"\u00d2","ograve":"\u00f2","ogt":"\u29c1","ohbar":"\u29b5","ohm":"\u03a9","oint":"\u222e","olarr":"\u21ba","olcir":"\u29be","olcross":"\u29bb","oline":"\u203e","olt":"\u29c0","Omacr":"\u014c","omacr":"\u014d","Omega":"\u03a9","omega":"\u03c9","Omicron":"\u039f","omicron":"\u03bf","omid":"\u29b6","ominus":"\u2296","Oopf":"\ud835\udd46","oopf":"\ud835\udd60","opar":"\u29b7","OpenCurlyDoubleQuote":"\u201c","OpenCurlyQuote":"\u2018","operp":"\u29b9","oplus":"\u2295","Or":"\u2a54","or":"\u2228","orarr":"\u21bb","ord":"\u2a5d","order":"\u2134","orderof":"\u2134","ordf":"\u00aa","ordm":"\u00ba","origof":"\u22b6","oror":"\u2a56","orslope":"\u2a57","orv":"\u2a5b","oS":"\u24c8","Oscr":"\ud835\udcaa","oscr":"\u2134","Oslash":"\u00d8","oslash":"\u00f8","osol":"\u2298","Otilde":"\u00d5","otilde":"\u00f5","Otimes":"\u2a37","otimes":"\u2297","otimesas":"\u2a36","Ouml":"\u00d6","ouml":"\u00f6","ovbar":"\u233d","OverBar":"\u203e","OverBrace":"\u23de","OverBracket":"\u23b4","OverParenthesis":"\u23dc","par":"\u2225","para":"\u00b6","parallel":"\u2225","parsim":"\u2af3","parsl":"\u2afd","part":"\u2202","PartialD":"\u2202","Pcy":"\u041f","pcy":"\u043f","percnt":"%","period":".","permil":"\u2030","perp":"\u22a5","pertenk":"\u2031","Pfr":"\ud835\udd13","pfr":"\ud835\udd2d","Phi":"\u03a6","phi":"\u03c6","phiv":"\u03d5","phmmat":"\u2133","phone":"\u260e","Pi":"\u03a0","pi":"\u03c0","pitchfork":"\u22d4","piv":"\u03d6","planck":"\u210f","planckh":"\u210e","plankv":"\u210f","plus":"+","plusacir":"\u2a23","plusb":"\u229e","pluscir":"\u2a22","plusdo":"\u2214","plusdu":"\u2a25","pluse":"\u2a72","PlusMinus":"\u00b1","plusmn":"\u00b1","plussim":"\u2a26","plustwo":"\u2a27","pm":"\u00b1","Poincareplane":"\u210c","pointint":"\u2a15","Popf":"\u2119","popf":"\ud835\udd61","pound":"\u00a3","Pr":"\u2abb","pr":"\u227a","prap":"\u2ab7","prcue":"\u227c","prE":"\u2ab3","pre":"\u2aaf","prec":"\u227a","precapprox":"\u2ab7","preccurlyeq":"\u227c","Precedes":"\u227a","PrecedesEqual":"\u2aaf","PrecedesSlantEqual":"\u227c","PrecedesTilde":"\u227e","preceq":"\u2aaf","precnapprox":"\u2ab9","precneqq":"\u2ab5","precnsim":"\u22e8","precsim":"\u227e","Prime":"\u2033","prime":"\u2032","primes":"\u2119","prnap":"\u2ab9","prnE":"\u2ab5","prnsim":"\u22e8","prod":"\u220f","Product":"\u220f","profalar":"\u232e","profline":"\u2312","profsurf":"\u2313","prop":"\u221d","Proportion":"\u2237","Proportional":"\u221d","propto":"\u221d","prsim":"\u227e","prurel":"\u22b0","Pscr":"\ud835\udcab","pscr":"\ud835\udcc5","Psi":"\u03a8","psi":"\u03c8","puncsp":"\u2008","Qfr":"\ud835\udd14","qfr":"\ud835\udd2e","qint":"\u2a0c","Qopf":"\u211a","qopf":"\ud835\udd62","qprime":"\u2057","Qscr":"\ud835\udcac","qscr":"\ud835\udcc6","quaternions":"\u210d","quatint":"\u2a16","quest":"?","questeq":"\u225f","QUOT":"\"","quot":"\"","rAarr":"\u21db","race":"\u223d\u0331","Racute":"\u0154","racute":"\u0155","radic":"\u221a","raemptyv":"\u29b3","Rang":"\u27eb","rang":"\u27e9","rangd":"\u2992","range":"\u29a5","rangle":"\u27e9","raquo":"\u00bb","Rarr":"\u21a0","rArr":"\u21d2","rarr":"\u2192","rarrap":"\u2975","rarrb":"\u21e5","rarrbfs":"\u2920","rarrc":"\u2933","rarrfs":"\u291e","rarrhk":"\u21aa","rarrlp":"\u21ac","rarrpl":"\u2945","rarrsim":"\u2974","Rarrtl":"\u2916","rarrtl":"\u21a3","rarrw":"\u219d","rAtail":"\u291c","ratail":"\u291a","ratio":"\u2236","rationals":"\u211a","RBarr":"\u2910","rBarr":"\u290f","rbarr":"\u290d","rbbrk":"\u2773","rbrace":"}","rbrack":"]","rbrke":"\u298c","rbrksld":"\u298e","rbrkslu":"\u2990","Rcaron":"\u0158","rcaron":"\u0159","Rcedil":"\u0156","rcedil":"\u0157","rceil":"\u2309","rcub":"}","Rcy":"\u0420","rcy":"\u0440","rdca":"\u2937","rdldhar":"\u2969","rdquo":"\u201d","rdquor":"\u201d","rdsh":"\u21b3","Re":"\u211c","real":"\u211c","realine":"\u211b","realpart":"\u211c","reals":"\u211d","rect":"\u25ad","REG":"\u00ae","reg":"\u00ae","ReverseElement":"\u220b","ReverseEquilibrium":"\u21cb","ReverseUpEquilibrium":"\u296f","rfisht":"\u297d","rfloor":"\u230b","Rfr":"\u211c","rfr":"\ud835\udd2f","rHar":"\u2964","rhard":"\u21c1","rharu":"\u21c0","rharul":"\u296c","Rho":"\u03a1","rho":"\u03c1","rhov":"\u03f1","RightAngleBracket":"\u27e9","RightArrow":"\u2192","Rightarrow":"\u21d2","rightarrow":"\u2192","RightArrowBar":"\u21e5","RightArrowLeftArrow":"\u21c4","rightarrowtail":"\u21a3","RightCeiling":"\u2309","RightDoubleBracket":"\u27e7","RightDownTeeVector":"\u295d","RightDownVector":"\u21c2","RightDownVectorBar":"\u2955","RightFloor":"\u230b","rightharpoondown":"\u21c1","rightharpoonup":"\u21c0","rightleftarrows":"\u21c4","rightleftharpoons":"\u21cc","rightrightarrows":"\u21c9","rightsquigarrow":"\u219d","RightTee":"\u22a2","RightTeeArrow":"\u21a6","RightTeeVector":"\u295b","rightthreetimes":"\u22cc","RightTriangle":"\u22b3","RightTriangleBar":"\u29d0","RightTriangleEqual":"\u22b5","RightUpDownVector":"\u294f","RightUpTeeVector":"\u295c","RightUpVector":"\u21be","RightUpVectorBar":"\u2954","RightVector":"\u21c0","RightVectorBar":"\u2953","ring":"\u02da","risingdotseq":"\u2253","rlarr":"\u21c4","rlhar":"\u21cc","rlm":"\u200f","rmoust":"\u23b1","rmoustache":"\u23b1","rnmid":"\u2aee","roang":"\u27ed","roarr":"\u21fe","robrk":"\u27e7","ropar":"\u2986","Ropf":"\u211d","ropf":"\ud835\udd63","roplus":"\u2a2e","rotimes":"\u2a35","RoundImplies":"\u2970","rpar":")","rpargt":"\u2994","rppolint":"\u2a12","rrarr":"\u21c9","Rrightarrow":"\u21db","rsaquo":"\u203a","Rscr":"\u211b","rscr":"\ud835\udcc7","Rsh":"\u21b1","rsh":"\u21b1","rsqb":"]","rsquo":"\u2019","rsquor":"\u2019","rthree":"\u22cc","rtimes":"\u22ca","rtri":"\u25b9","rtrie":"\u22b5","rtrif":"\u25b8","rtriltri":"\u29ce","RuleDelayed":"\u29f4","ruluhar":"\u2968","rx":"\u211e","Sacute":"\u015a","sacute":"\u015b","sbquo":"\u201a","Sc":"\u2abc","sc":"\u227b","scap":"\u2ab8","Scaron":"\u0160","scaron":"\u0161","sccue":"\u227d","scE":"\u2ab4","sce":"\u2ab0","Scedil":"\u015e","scedil":"\u015f","Scirc":"\u015c","scirc":"\u015d","scnap":"\u2aba","scnE":"\u2ab6","scnsim":"\u22e9","scpolint":"\u2a13","scsim":"\u227f","Scy":"\u0421","scy":"\u0441","sdot":"\u22c5","sdotb":"\u22a1","sdote":"\u2a66","searhk":"\u2925","seArr":"\u21d8","searr":"\u2198","searrow":"\u2198","sect":"\u00a7","semi":";","seswar":"\u2929","setminus":"\u2216","setmn":"\u2216","sext":"\u2736","Sfr":"\ud835\udd16","sfr":"\ud835\udd30","sfrown":"\u2322","sharp":"\u266f","SHCHcy":"\u0429","shchcy":"\u0449","SHcy":"\u0428","shcy":"\u0448","ShortDownArrow":"\u2193","ShortLeftArrow":"\u2190","shortmid":"\u2223","shortparallel":"\u2225","ShortRightArrow":"\u2192","ShortUpArrow":"\u2191","shy":"\u00ad","Sigma":"\u03a3","sigma":"\u03c3","sigmaf":"\u03c2","sigmav":"\u03c2","sim":"\u223c","simdot":"\u2a6a","sime":"\u2243","simeq":"\u2243","simg":"\u2a9e","simgE":"\u2aa0","siml":"\u2a9d","simlE":"\u2a9f","simne":"\u2246","simplus":"\u2a24","simrarr":"\u2972","slarr":"\u2190","SmallCircle":"\u2218","smallsetminus":"\u2216","smashp":"\u2a33","smeparsl":"\u29e4","smid":"\u2223","smile":"\u2323","smt":"\u2aaa","smte":"\u2aac","smtes":"\u2aac\ufe00","SOFTcy":"\u042c","softcy":"\u044c","sol":"/","solb":"\u29c4","solbar":"\u233f","Sopf":"\ud835\udd4a","sopf":"\ud835\udd64","spades":"\u2660","spadesuit":"\u2660","spar":"\u2225","sqcap":"\u2293","sqcaps":"\u2293\ufe00","sqcup":"\u2294","sqcups":"\u2294\ufe00","Sqrt":"\u221a","sqsub":"\u228f","sqsube":"\u2291","sqsubset":"\u228f","sqsubseteq":"\u2291","sqsup":"\u2290","sqsupe":"\u2292","sqsupset":"\u2290","sqsupseteq":"\u2292","squ":"\u25a1","Square":"\u25a1","square":"\u25a1","SquareIntersection":"\u2293","SquareSubset":"\u228f","SquareSubsetEqual":"\u2291","SquareSuperset":"\u2290","SquareSupersetEqual":"\u2292","SquareUnion":"\u2294","squarf":"\u25aa","squf":"\u25aa","srarr":"\u2192","Sscr":"\ud835\udcae","sscr":"\ud835\udcc8","ssetmn":"\u2216","ssmile":"\u2323","sstarf":"\u22c6","Star":"\u22c6","star":"\u2606","starf":"\u2605","straightepsilon":"\u03f5","straightphi":"\u03d5","strns":"\u00af","Sub":"\u22d0","sub":"\u2282","subdot":"\u2abd","subE":"\u2ac5","sube":"\u2286","subedot":"\u2ac3","submult":"\u2ac1","subnE":"\u2acb","subne":"\u228a","subplus":"\u2abf","subrarr":"\u2979","Subset":"\u22d0","subset":"\u2282","subseteq":"\u2286","subseteqq":"\u2ac5","SubsetEqual":"\u2286","subsetneq":"\u228a","subsetneqq":"\u2acb","subsim":"\u2ac7","subsub":"\u2ad5","subsup":"\u2ad3","succ":"\u227b","succapprox":"\u2ab8","succcurlyeq":"\u227d","Succeeds":"\u227b","SucceedsEqual":"\u2ab0","SucceedsSlantEqual":"\u227d","SucceedsTilde":"\u227f","succeq":"\u2ab0","succnapprox":"\u2aba","succneqq":"\u2ab6","succnsim":"\u22e9","succsim":"\u227f","SuchThat":"\u220b","Sum":"\u2211","sum":"\u2211","sung":"\u266a","sup1":"\u00b9","sup2":"\u00b2","sup3":"\u00b3","Sup":"\u22d1","sup":"\u2283","supdot":"\u2abe","supdsub":"\u2ad8","supE":"\u2ac6","supe":"\u2287","supedot":"\u2ac4","Superset":"\u2283","SupersetEqual":"\u2287","suphsol":"\u27c9","suphsub":"\u2ad7","suplarr":"\u297b","supmult":"\u2ac2","supnE":"\u2acc","supne":"\u228b","supplus":"\u2ac0","Supset":"\u22d1","supset":"\u2283","supseteq":"\u2287","supseteqq":"\u2ac6","supsetneq":"\u228b","supsetneqq":"\u2acc","supsim":"\u2ac8","supsub":"\u2ad4","supsup":"\u2ad6","swarhk":"\u2926","swArr":"\u21d9","swarr":"\u2199","swarrow":"\u2199","swnwar":"\u292a","szlig":"\u00df","Tab":"\t","target":"\u2316","Tau":"\u03a4","tau":"\u03c4","tbrk":"\u23b4","Tcaron":"\u0164","tcaron":"\u0165","Tcedil":"\u0162","tcedil":"\u0163","Tcy":"\u0422","tcy":"\u0442","tdot":"\u20db","telrec":"\u2315","Tfr":"\ud835\udd17","tfr":"\ud835\udd31","there4":"\u2234","Therefore":"\u2234","therefore":"\u2234","Theta":"\u0398","theta":"\u03b8","thetasym":"\u03d1","thetav":"\u03d1","thickapprox":"\u2248","thicksim":"\u223c","ThickSpace":"\u205f\u200a","thinsp":"\u2009","ThinSpace":"\u2009","thkap":"\u2248","thksim":"\u223c","THORN":"\u00de","thorn":"\u00fe","Tilde":"\u223c","tilde":"\u02dc","TildeEqual":"\u2243","TildeFullEqual":"\u2245","TildeTilde":"\u2248","times":"\u00d7","timesb":"\u22a0","timesbar":"\u2a31","timesd":"\u2a30","tint":"\u222d","toea":"\u2928","top":"\u22a4","topbot":"\u2336","topcir":"\u2af1","Topf":"\ud835\udd4b","topf":"\ud835\udd65","topfork":"\u2ada","tosa":"\u2929","tprime":"\u2034","TRADE":"\u2122","trade":"\u2122","triangle":"\u25b5","triangledown":"\u25bf","triangleleft":"\u25c3","trianglelefteq":"\u22b4","triangleq":"\u225c","triangleright":"\u25b9","trianglerighteq":"\u22b5","tridot":"\u25ec","trie":"\u225c","triminus":"\u2a3a","TripleDot":"\u20db","triplus":"\u2a39","trisb":"\u29cd","tritime":"\u2a3b","trpezium":"\u23e2","Tscr":"\ud835\udcaf","tscr":"\ud835\udcc9","TScy":"\u0426","tscy":"\u0446","TSHcy":"\u040b","tshcy":"\u045b","Tstrok":"\u0166","tstrok":"\u0167","twixt":"\u226c","twoheadleftarrow":"\u219e","twoheadrightarrow":"\u21a0","Uacute":"\u00da","uacute":"\u00fa","Uarr":"\u219f","uArr":"\u21d1","uarr":"\u2191","Uarrocir":"\u2949","Ubrcy":"\u040e","ubrcy":"\u045e","Ubreve":"\u016c","ubreve":"\u016d","Ucirc":"\u00db","ucirc":"\u00fb","Ucy":"\u0423","ucy":"\u0443","udarr":"\u21c5","Udblac":"\u0170","udblac":"\u0171","udhar":"\u296e","ufisht":"\u297e","Ufr":"\ud835\udd18","ufr":"\ud835\udd32","Ugrave":"\u00d9","ugrave":"\u00f9","uHar":"\u2963","uharl":"\u21bf","uharr":"\u21be","uhblk":"\u2580","ulcorn":"\u231c","ulcorner":"\u231c","ulcrop":"\u230f","ultri":"\u25f8","Umacr":"\u016a","umacr":"\u016b","uml":"\u00a8","UnderBar":"_","UnderBrace":"\u23df","UnderBracket":"\u23b5","UnderParenthesis":"\u23dd","Union":"\u22c3","UnionPlus":"\u228e","Uogon":"\u0172","uogon":"\u0173","Uopf":"\ud835\udd4c","uopf":"\ud835\udd66","UpArrow":"\u2191","Uparrow":"\u21d1","uparrow":"\u2191","UpArrowBar":"\u2912","UpArrowDownArrow":"\u21c5","UpDownArrow":"\u2195","Updownarrow":"\u21d5","updownarrow":"\u2195","UpEquilibrium":"\u296e","upharpoonleft":"\u21bf","upharpoonright":"\u21be","uplus":"\u228e","UpperLeftArrow":"\u2196","UpperRightArrow":"\u2197","Upsi":"\u03d2","upsi":"\u03c5","upsih":"\u03d2","Upsilon":"\u03a5","upsilon":"\u03c5","UpTee":"\u22a5","UpTeeArrow":"\u21a5","upuparrows":"\u21c8","urcorn":"\u231d","urcorner":"\u231d","urcrop":"\u230e","Uring":"\u016e","uring":"\u016f","urtri":"\u25f9","Uscr":"\ud835\udcb0","uscr":"\ud835\udcca","utdot":"\u22f0","Utilde":"\u0168","utilde":"\u0169","utri":"\u25b5","utrif":"\u25b4","uuarr":"\u21c8","Uuml":"\u00dc","uuml":"\u00fc","uwangle":"\u29a7","vangrt":"\u299c","varepsilon":"\u03f5","varkappa":"\u03f0","varnothing":"\u2205","varphi":"\u03d5","varpi":"\u03d6","varpropto":"\u221d","vArr":"\u21d5","varr":"\u2195","varrho":"\u03f1","varsigma":"\u03c2","varsubsetneq":"\u228a\ufe00","varsubsetneqq":"\u2acb\ufe00","varsupsetneq":"\u228b\ufe00","varsupsetneqq":"\u2acc\ufe00","vartheta":"\u03d1","vartriangleleft":"\u22b2","vartriangleright":"\u22b3","Vbar":"\u2aeb","vBar":"\u2ae8","vBarv":"\u2ae9","Vcy":"\u0412","vcy":"\u0432","VDash":"\u22ab","Vdash":"\u22a9","vDash":"\u22a8","vdash":"\u22a2","Vdashl":"\u2ae6","Vee":"\u22c1","vee":"\u2228","veebar":"\u22bb","veeeq":"\u225a","vellip":"\u22ee","Verbar":"\u2016","verbar":"|","Vert":"\u2016","vert":"|","VerticalBar":"\u2223","VerticalLine":"|","VerticalSeparator":"\u2758","VerticalTilde":"\u2240","VeryThinSpace":"\u200a","Vfr":"\ud835\udd19","vfr":"\ud835\udd33","vltri":"\u22b2","vnsub":"\u2282\u20d2","vnsup":"\u2283\u20d2","Vopf":"\ud835\udd4d","vopf":"\ud835\udd67","vprop":"\u221d","vrtri":"\u22b3","Vscr":"\ud835\udcb1","vscr":"\ud835\udccb","vsubnE":"\u2acb\ufe00","vsubne":"\u228a\ufe00","vsupnE":"\u2acc\ufe00","vsupne":"\u228b\ufe00","Vvdash":"\u22aa","vzigzag":"\u299a","Wcirc":"\u0174","wcirc":"\u0175","wedbar":"\u2a5f","Wedge":"\u22c0","wedge":"\u2227","wedgeq":"\u2259","weierp":"\u2118","Wfr":"\ud835\udd1a","wfr":"\ud835\udd34","Wopf":"\ud835\udd4e","wopf":"\ud835\udd68","wp":"\u2118","wr":"\u2240","wreath":"\u2240","Wscr":"\ud835\udcb2","wscr":"\ud835\udccc","xcap":"\u22c2","xcirc":"\u25ef","xcup":"\u22c3","xdtri":"\u25bd","Xfr":"\ud835\udd1b","xfr":"\ud835\udd35","xhArr":"\u27fa","xharr":"\u27f7","Xi":"\u039e","xi":"\u03be","xlArr":"\u27f8","xlarr":"\u27f5","xmap":"\u27fc","xnis":"\u22fb","xodot":"\u2a00","Xopf":"\ud835\udd4f","xopf":"\ud835\udd69","xoplus":"\u2a01","xotime":"\u2a02","xrArr":"\u27f9","xrarr":"\u27f6","Xscr":"\ud835\udcb3","xscr":"\ud835\udccd","xsqcup":"\u2a06","xuplus":"\u2a04","xutri":"\u25b3","xvee":"\u22c1","xwedge":"\u22c0","Yacute":"\u00dd","yacute":"\u00fd","YAcy":"\u042f","yacy":"\u044f","Ycirc":"\u0176","ycirc":"\u0177","Ycy":"\u042b","ycy":"\u044b","yen":"\u00a5","Yfr":"\ud835\udd1c","yfr":"\ud835\udd36","YIcy":"\u0407","yicy":"\u0457","Yopf":"\ud835\udd50","yopf":"\ud835\udd6a","Yscr":"\ud835\udcb4","yscr":"\ud835\udcce","YUcy":"\u042e","yucy":"\u044e","Yuml":"\u0178","yuml":"\u00ff","Zacute":"\u0179","zacute":"\u017a","Zcaron":"\u017d","zcaron":"\u017e","Zcy":"\u0417","zcy":"\u0437","Zdot":"\u017b","zdot":"\u017c","zeetrf":"\u2128","ZeroWidthSpace":"\u200b","Zeta":"\u0396","zeta":"\u03b6","Zfr":"\u2128","zfr":"\ud835\udd37","ZHcy":"\u0416","zhcy":"\u0436","zigrarr":"\u21dd","Zopf":"\u2124","zopf":"\ud835\udd6b","Zscr":"\ud835\udcb5","zscr":"\ud835\udccf","zwj":"\u200d","zwnj":"\u200c"}));
function decodeHtmlEntities(input) {
  return String(input ?? "").replace(/&(#x[\da-fA-F]+|#X[\da-fA-F]+|#\d+|[a-zA-Z][a-zA-Z0-9]*);/g,
    (original, name) => {
      if (!name.startsWith("#")) return namedEntities.get(name) ?? original;
      const n = Number(name.slice(1).replace(/^x/i, "0x"));
      return n && n <= 0x10ffff && !(n >= 0xd800 && n <= 0xdfff) ? String.fromCodePoint(n) : "\ufffd";
    });
}

function findTagEnd(html, start) {
  let i = start + 1;
  let quote = null;
  while (i < html.length) {
    const ch = html[i];
    if (quote) {
      if (ch === quote) quote = null;
      i += 1;
      continue;
    }
    if (ch === '"' || ch === "'") {
      quote = ch;
      i += 1;
      continue;
    }
    if (ch === ">") return { end: i, parseError: false };
    i += 1;
  }
  // A start tag without a closing delimiter is incomplete.
  return { end: -1, parseError: true };
}

function parseAttrs(attrText) {
  const attrs = {};
  const s = String(attrText || "");
  let i = 0;
  while (i < s.length) {
    while (i < s.length && /[\s/]/.test(s[i])) i += 1;
    if (i >= s.length) break;
    const nameStart = i;
    while (i < s.length && /[^\s=/>]/.test(s[i])) i += 1;
    const name = s.slice(nameStart, i).toLowerCase();
    if (!name) {
      i += 1;
      continue;
    }
    while (i < s.length && /\s/.test(s[i])) i += 1;
    let value = "";
    if (s[i] === "=") {
      i += 1;
      while (i < s.length && /\s/.test(s[i])) i += 1;
      if (s[i] === '"' || s[i] === "'") {
        const q = s[i];
        i += 1;
        const vStart = i;
        while (i < s.length && s[i] !== q) i += 1;
        value = s.slice(vStart, i);
        if (i < s.length) i += 1;
      } else {
        const vStart = i;
        while (i < s.length && !/[\s>]/.test(s[i])) i += 1;
        value = s.slice(vStart, i);
      }
    }
    if (!(name in attrs)) attrs[name] = value;
  }
  return attrs;
}

function parseStartTag(tagText) {
  const m = String(tagText).match(/^<\s*([a-zA-Z][\w:-]*)\s*([\s\S]*)>$/);
  if (!m) return null;
  return { name: m[1].toLowerCase(), attrs: parseAttrs(m[2] || "") };
}

function extractStartTags(html) {
  const tags = [];
  const s = String(html || "");
  let i = 0;
  let parseError = false;
  let pictureDepth = 0;
  while (i < s.length) {
    if (s.startsWith("<!--", i)) {
      const end = s.indexOf("-->", i + 4);
      i = end === -1 ? s.length : end + 3;
      continue;
    }
    if (s.startsWith("</", i)) {
      const close = /^<\/picture\s*>/i.exec(s.slice(i));
      if (close) {
        pictureDepth = Math.max(0, pictureDepth - 1);
        i += close[0].length;
        continue;
      }
    }
    const openScriptStyle = s.slice(i).match(/^<(script|style)\b/i);
    if (openScriptStyle) {
      const name = openScriptStyle[1];
      const te = findTagEnd(s, i);
      if (te.parseError) parseError = true;
      if (te.end === -1) break;
      const tag = parseStartTag(s.slice(i, te.end + 1));
      if (tag) {
        if (tag.name === "picture") pictureDepth++;
        if (tag.name !== "source" || pictureDepth) tags.push(tag);
      }
      i = te.end + 1;
      const closeRe = new RegExp(`</${name}\\s*>`, "i");
      const rest = s.slice(i);
      const cm = closeRe.exec(rest);
      i = cm ? i + cm.index + cm[0].length : s.length;
      continue;
    }
    const closeScriptStyle = s.slice(i).match(/^<\/(script|style)\s*>/i);
    if (closeScriptStyle) {
      i += closeScriptStyle[0].length;
      continue;
    }
    if (s[i] === "<" && /[a-zA-Z]/.test(s[i + 1] || "")) {
      const te = findTagEnd(s, i);
      if (te.parseError) parseError = true;
      if (te.end === -1) break;
      const tag = parseStartTag(s.slice(i, te.end + 1));
      if (tag) {
        if (tag.name === "picture") pictureDepth++;
        if (tag.name !== "source" || pictureDepth) tags.push(tag);
      }
      i = te.end + 1;
      continue;
    }
    i += 1;
  }
  return { tags, parseError };
}

function parseSrcset(value) {
  const input = String(value || "");
  const urls = [];
  let i = 0;
  while (i < input.length) {
    while (i < input.length && /[\s,]/.test(input[i])) i++;
    const start = i;
    while (i < input.length && !/\s/.test(input[i])) i++;
    const token = input.slice(start, i);
    if (!token) break;
    const url = token.replace(/,+$/, "");
    if (url) urls.push(url);
    if (token !== url) continue;
    // Commas inside the URL token are data. Skip the descriptor list.
    let depth = 0;
    while (i < input.length) {
      const ch = input[i++];
      if (ch === "(") depth++;
      if (ch === ")" && depth) depth--;
      if (ch === "," && !depth) break;
    }
  }
  return urls;
}

function hasCredentialQuery(u) {
  for (const [key] of u.searchParams) {
    const k = String(key).toLowerCase();
    if (CREDENTIAL_QUERY_KEYS.has(k) || k.startsWith("x-amz-")) return true;
  }
  return false;
}

function normalizeAssetUrl(raw, baseUrl, decoded = false) {
  const trimmed = (decoded ? raw : decodeHtmlEntities(String(raw || ""))).trim();
  if (!trimmed) return { kind: "empty" };
  const lower = trimmed.toLowerCase();
  if (lower.startsWith("data:")) return { kind: "skip", reason: "data" };
  if (lower.startsWith("blob:")) return { kind: "skip", reason: "blob" };
  if (lower.startsWith("javascript:")) return { kind: "skip", reason: "javascript" };
  if (lower.startsWith("mailto:") || lower.startsWith("tel:") || trimmed.startsWith("#")) {
    return { kind: "skip", reason: "unsupported_scheme" };
  }
  let resolved;
  try {
    resolved = new URL(trimmed, baseUrl);
  } catch {
    return { kind: "skip", reason: "invalid" };
  }
  if (resolved.protocol !== "http:" && resolved.protocol !== "https:") {
    return { kind: "skip", reason: "unsupported_scheme" };
  }
  if (resolved.username || resolved.password) {
    return { kind: "credential", url: resolved.toString() };
  }
  if (hasCredentialQuery(resolved)) {
    return { kind: "credential", url: resolved.toString() };
  }
  resolved.hash = "";
  return { kind: "ok", url: resolved.toString() };
}

function relTokens(rel) {
  return String(rel || "")
    .toLowerCase()
    .split(/\s+/)
    .filter(Boolean);
}

function discoverAssets(html, documentUrl) {
  const extracted = extractStartTags(html);
  const tags = extracted.tags;
  const parseError = !!extracted.parseError;
  let baseHref = documentUrl;
  for (const tag of tags) {
    if (tag.name === "base" && tag.attrs.href != null) {
      const raw = decodeHtmlEntities(tag.attrs.href).trim();
      if (!raw) continue;
      try {
        const u = new URL(raw, documentUrl);
        if (u.protocol === "http:" || u.protocol === "https:") {
          baseHref = u.toString();
          break;
        }
      } catch {
        /* ignore */
      }
    }
  }

  const references = []; // {url|null, category, skipReason?}
  const pushRef = (raw, category, decoded = false) => {
    const n = normalizeAssetUrl(raw, baseHref, decoded);
    if (n.kind === "empty") return;
    if (n.kind === "skip") {
      references.push({ url: null, category, skipReason: n.reason });
      return;
    }
    if (n.kind === "credential") {
      references.push({ url: n.url, category, skipReason: "credential", credential: true });
      return;
    }
    references.push({ url: n.url, category, skipReason: null });
  };

  for (const tag of tags) {
    if (tag.name === "img") {
      if (tag.attrs.src != null) pushRef(tag.attrs.src, "image");
      if (tag.attrs.srcset != null) {
        for (const c of parseSrcset(decodeHtmlEntities(tag.attrs.srcset))) pushRef(c, "image", true);
      }
    } else if (tag.name === "source") {

      if (tag.attrs.srcset != null) {
        for (const c of parseSrcset(decodeHtmlEntities(tag.attrs.srcset))) pushRef(c, "image", true);
      }
    } else if (tag.name === "script") {
      if (tag.attrs.src != null) pushRef(tag.attrs.src, "script");
    } else if (tag.name === "link") {
      const rels = relTokens(tag.attrs.rel);
      const href = tag.attrs.href;
      if (href == null) continue;
      if (rels.includes("stylesheet")) pushRef(href, "stylesheet");
      if (rels.includes("icon")) pushRef(href, "image");
      if (rels.includes("preload")) {
        const as = String(tag.attrs.as || "").toLowerCase();
        if (as === "image") pushRef(href, "image");
        else if (as === "script") pushRef(href, "script");
        else if (as === "style") pushRef(href, "stylesheet");
        else if (as === "font") pushRef(href, "font");
      }
    } else if (tag.name === "video") {
      if (tag.attrs.poster != null) pushRef(tag.attrs.poster, "image");
    }
  }

  return { baseHref, references, parseError };
}

/* ---------------- robots ---------------- */

function parseRobotsTxt(text, productToken = PRODUCT_UA_TOKEN) {
  const lines = String(text || "")
    .split(/\r?\n/)
    .map((l) => l.replace(/#.*/, "").trim())
    .filter(Boolean);

  const groups = [];
  let current = null;

  for (const line of lines) {
    const idx = line.indexOf(":");
    if (idx === -1) continue;
    const key = line.slice(0, idx).trim().toLowerCase();
    const value = line.slice(idx + 1).trim();

    if (key === "user-agent") {
      const agent = value.toLowerCase();
      if (current && current.allows.length === 0 && current.disallows.length === 0 && current.open) {
        current.agents.push(agent);
      } else {
        current = { agents: [agent], allows: [], disallows: [], open: true };
        groups.push(current);
      }
    } else if (!current) {
      continue;
    } else if (key === "allow") {
      current.allows.push(value);
      current.open = false;
    } else if (key === "disallow") {
      current.disallows.push(value);
      current.open = false;
    }
  }

  const token = String(productToken || PRODUCT_UA_TOKEN).toLowerCase();
  const specific = groups.filter((g) => g.agents.some((a) => a === token));
  const wildcard = groups.filter((g) => g.agents.includes("*"));
  const matched = specific.length > 0 ? specific : wildcard;

  const allows = [];
  const disallows = [];
  for (const g of matched) {
    allows.push(...g.allows);
    disallows.push(...g.disallows);
  }
  return { allows, disallows, matchedSpecific: specific.length > 0, groups };
}

function pathAndQueryForRobots(urlString) {
  const u = new URL(urlString);
  return `${u.pathname || "/"}${u.search || ""}`;
}

function robotsRuleToRegExp(rule) {
  let pattern = "";
  for (let i = 0; i < rule.length; i += 1) {
    const ch = rule[i];
    if (ch === "*") pattern += ".*";
    else if (ch === "$" && i === rule.length - 1) pattern += "$";
    else pattern += ch.replace(/[.+?^{}()|[\]\\]/g, "\\$&");
  }
  return new RegExp("^" + pattern);
}

function pathMatchesRule(pathAndQuery, rule) {
  if (rule === "") return false;
  try {
    return robotsRuleToRegExp(rule).test(pathAndQuery);
  } catch {
    return pathAndQuery.startsWith(rule);
  }
}

function isAllowedByRobots(urlString, robotsRules) {
  if (!robotsRules || robotsRules.unavailableMode === "allow_all") return true;
  if (robotsRules.unavailableMode === "disallow_all") return false;
  if (robotsRules.skipOrigin) return false;

  let pathAndQuery;
  try {
    pathAndQuery = pathAndQueryForRobots(urlString);
  } catch {
    return true;
  }

  let bestAllow = -1;
  let bestDisallow = -1;
  for (const rule of robotsRules.allows || []) {
    if (pathMatchesRule(pathAndQuery, rule)) bestAllow = Math.max(bestAllow, rule.length);
  }
  for (const rule of robotsRules.disallows || []) {
    if (pathMatchesRule(pathAndQuery, rule)) bestDisallow = Math.max(bestDisallow, rule.length);
  }
  if (bestDisallow < 0 && bestAllow < 0) return true;
  return bestAllow >= bestDisallow;
}

/* ---------------- networking ---------------- */

async function resolveHost(hostname, { dnsLookupFn, timeoutMs, nowFn, startedAt, deadlineAt } = {}) {
  const clean = hostname.replace(/^\[|\]$/g, "");
  const lookup = dnsLookupFn || defaultDnsLookup;
  if (net.isIP(clean)) {
    if (nonPublic(clean)) {
      const err = new Error("Refusing private/link-local address");
      err.code = "ERR_PRIVATE_ADDRESS";
      throw err;
    }
    return { address: clean, family: net.isIPv6(clean) ? 6 : 4 };
  }

  const clock = nowFn || defaultNow;
  const started = startedAt != null ? startedAt : clock();
  let remainingMs = Infinity;
  if (timeoutMs != null && Number.isFinite(timeoutMs)) {
    remainingMs = Math.min(remainingMs, timeoutMs - (clock() - started));
  }
  if (deadlineAt != null && Number.isFinite(deadlineAt)) {
    remainingMs = Math.min(remainingMs, deadlineAt - clock());
  }
  if (!(remainingMs > 0)) {
    const err = new Error("timeout");
    err.code = "ERR_MC0DE_TIMEOUT";
    throw err;
  }

  let result;
  try {
    const lookupPromise = Promise.resolve(lookup(clean, { all: false, verbatim: true }));
    if (Number.isFinite(remainingMs)) {
      let timer = null;
      const timeoutPromise = new Promise((_, reject) => {
        timer = setTimeout(() => {
          const err = new Error("timeout");
          err.code = "ERR_MC0DE_TIMEOUT";
          reject(err);
        }, Math.max(1, Math.floor(remainingMs)));
        if (timer && typeof timer.unref === "function") timer.unref();
      });
      try {
        result = await Promise.race([lookupPromise, timeoutPromise]);
      } finally {
        if (timer) clearTimeout(timer);
      }
    } else {
      result = await lookupPromise;
    }
  } catch (err) {
    if (err && err.code === "ERR_MC0DE_TIMEOUT") throw err;
    err.code = err.code || "ENOTFOUND";
    throw err;
  }
  if (nonPublic(result.address)) {
    const err = new Error("Refusing private/link-local address");
    err.code = "ERR_PRIVATE_ADDRESS";
    throw err;
  }
  return result;
}

function classifyNetworkError(err) {
  const code = err && err.code;
  if (code === "ERR_MC0DE_TIMEOUT" || (err && err.message === "timeout")) {
    return { category: "timeout", error: "Request timed out" };
  }
  if (code === "ERR_PRIVATE_ADDRESS") {
    return { category: "private_address", error: "Refusing private/link-local address" };
  }
  if (code === "ENOTFOUND" || code === "EAI_AGAIN" || code === "ERR_INVALID_URL") {
    return { category: "dns_error", error: "DNS lookup failed" };
  }
  if (
    code === "CERT_HAS_EXPIRED" ||
    code === "UNABLE_TO_VERIFY_LEAF_SIGNATURE" ||
    code === "ERR_TLS_CERT_ALTNAME_INVALID" ||
    code === "DEPTH_ZERO_SELF_SIGNED_CERT"
  ) {
    return { category: "tls_error", error: "TLS error" };
  }
  if (
    code === "ECONNREFUSED" ||
    code === "ECONNRESET" ||
    code === "EPIPE" ||
    code === "ENETUNREACH" ||
    code === "EHOSTUNREACH" ||
    code === "ECONNABORTED"
  ) {
    return { category: "connection_error", error: "Connection error" };
  }
  return { category: "error", error: "Request failed" };
}

function normalizeMediaType(contentType) {
  if (!contentType) return "unknown";
  const raw = String(contentType).split(";")[0].trim().toLowerCase();
  if (!raw) return "unknown";
  if (KNOWN_MEDIA_TYPES.has(raw)) return raw;
  return "unknown";
}

function normalizeEncoding(contentEncoding) {
  if (!contentEncoding) return "identity";
  const parts = String(contentEncoding)
    .split(",")
    .map((s) => s.trim().toLowerCase())
    .filter(Boolean);
  if (parts.length === 0) return "identity";
  // Stacked / multiple encodings are unsupported
  if (parts.length > 1) return "unknown";
  const first = parts[0];
  if (first === "identity") return "identity";
  if (first === "gzip" || first === "x-gzip") return "gzip";
  if (first === "deflate") return "deflate";
  if (first === "br") return "br";
  return "unknown";
}

function decompressBody(encodedBuf, encoding, maxDecoded) {
  const limit =
    maxDecoded != null && Number.isFinite(maxDecoded) && maxDecoded >= 0 ? maxDecoded : undefined;
  if (encoding === "identity") {
    if (limit != null && encodedBuf.length > limit) {
      return { ok: false, reason: "TRUNCATED", truncated: true };
    }
    return { ok: true, decoded: encodedBuf };
  }
  if (encoding === "unknown" || encoding == null) {
    return { ok: false, reason: "ENCODING_UNSUPPORTED" };
  }
  const zopts = limit != null ? { maxOutputLength: limit } : undefined;
  try {
    if (encoding === "gzip") {
      return { ok: true, decoded: zlib.gunzipSync(encodedBuf, zopts) };
    }
    if (encoding === "deflate") {
      try {
        return { ok: true, decoded: zlib.inflateSync(encodedBuf, zopts) };
      } catch (err) {
        if (err && (err.code === "ERR_BUFFER_TOO_LARGE" || /too large|maxOutputLength/i.test(String(err.message || "")))) {
          return { ok: false, reason: "TRUNCATED", truncated: true };
        }
        return { ok: true, decoded: zlib.inflateRawSync(encodedBuf, zopts) };
      }
    }
    if (encoding === "br") {
      return { ok: true, decoded: zlib.brotliDecompressSync(encodedBuf, zopts) };
    }
    return { ok: false, reason: "ENCODING_UNSUPPORTED" };
  } catch (err) {
    if (err && (err.code === "ERR_BUFFER_TOO_LARGE" || /too large|maxOutputLength/i.test(String(err.message || "")))) {
      return { ok: false, reason: "TRUNCATED", truncated: true };
    }
    return { ok: false, reason: "DECOMPRESS_FAILED" };
  }
}

function createBudgetState(options) {
  return {
    maxRequests: options.maxRequests,
    maxAssets: options.maxAssets,
    count: 0,
    totalEncoded: 0,
    totalDecoded: 0,
    incompleteReasons: new Set(),
    deadlineAt: (options.now || defaultNow)() + (options.overallDeadlineMs || OVERALL_DEADLINE_MS),
  };
}

function markIncomplete(budget, code) {
  if (code) budget.incompleteReasons.add(code);
}

function checkDeadline(budget, nowFn) {
  if ((nowFn || defaultNow)() >= budget.deadlineAt) {
    markIncomplete(budget, "BUDGET_TIME");
    return false;
  }
  return true;
}

async function waitOriginGap(ctx, urlString) {
  const key = originKey(urlString);
  const nowFn = ctx.now || defaultNow;
  const sleepFn = ctx.sleep || defaultSleep;
  const last = ctx.originLastStart.get(key);
  if (last != null) {
    const elapsed = nowFn() - last;
    if (elapsed < SAME_ORIGIN_GAP_MS) {
      await sleepFn(Math.ceil(SAME_ORIGIN_GAP_MS - elapsed));
      if (sleepFn === defaultSleep) {
        while (nowFn() - last < SAME_ORIGIN_GAP_MS) await defaultSleep(1);
      }
    }
  }
  ctx.originLastStart.set(key, nowFn());
}

function requestOnce(targetUrl, options = {}) {
  const timeoutMs = options.timeoutMs ?? DEFAULT_TIMEOUT_MS;
  const method = options.method || "GET";
  const maxRedirects = options.maxRedirects ?? MAX_REDIRECTS;
  const maxEncoded = options.maxEncoded ?? MAX_HTML_DECODED;
  const maxDecoded = options.maxDecoded ?? MAX_HTML_DECODED;
  const budget = options.budget;
  const dnsLookupFn = options.dnsLookup;
  const requestImpl = options.requestImpl;
  const nowFn = options.now || defaultNow;
  const sleepFn = options.sleep || defaultSleep;
  const originLastStart = options.originLastStart || new Map();
  const acceptEncoding = options.acceptEncoding || "gzip, deflate, br, identity";
  const accept = options.accept || "*/*";
  const followRedirects = options.followRedirects !== false;

  if (typeof requestImpl === "function") {
    if (budget) {
      if (!checkDeadline(budget, nowFn)) {
        markIncomplete(budget, "BUDGET_TIME");
        return Promise.resolve({
          url: targetUrl,
          finalUrl: targetUrl,
          statusCode: 0,
          ok: false,
          category: "timeout",
          error: "Overall deadline exceeded",
          redirects: [],
          headers: {},
          encodedBytes: null,
          decodedBytes: null,
          encoding: null,
          mediaType: null,
          truncated: false,
        });
      }
      if (budget.count >= budget.maxRequests) {
        markIncomplete(budget, "BUDGET_REQUESTS");
        return Promise.resolve({
          url: targetUrl,
          finalUrl: targetUrl,
          statusCode: 0,
          ok: false,
          category: "budget",
          error: "Request budget exhausted",
          redirects: [],
          headers: {},
          encodedBytes: null,
          decodedBytes: null,
          encoding: null,
          mediaType: null,
          truncated: false,
        });
      }
      budget.count += 1;
    }
    return Promise.resolve(requestImpl(targetUrl, {
      ...options,
      timeoutMs,
      method,
      maxRedirects,
      maxEncoded,
      maxDecoded,
      acceptEncoding,
      accept,
    })).then(async (res) => {
      // Normalize injected transport results
      const bodyBuf = res.encodedBody || res.bodyBuf || (res.body != null ? Buffer.from(res.body) : Buffer.alloc(0));
      const decodedBuf = res.decodedBody || bodyBuf;
      const statusCode = res.statusCode || 0;
      let encodedBytes =
        res.encodedBytes != null
          ? res.encodedBytes
          : res.truncated || res.decompressFailed || res.encodingUnsupported
            ? null
            : bodyBuf.length;
      let decodedBytes =
        res.decodedBytes != null
          ? res.decodedBytes
          : res.truncated || res.decompressFailed || res.encodingUnsupported
            ? null
            : decodedBuf.length;
      let category = res.category || (statusCode >= 200 && statusCode < 300 ? "ok" : "http_error");
      let truncated = !!res.truncated;

      if (budget) {
        const encCount =
          encodedBytes != null
            ? encodedBytes
            : truncated || bodyBuf.length
              ? bodyBuf.length
              : null;
        if (encCount != null && encCount > 0) {
          budget.totalEncoded += encCount;
          if (budget.totalEncoded > MAX_TOTAL_ENCODED) {
            markIncomplete(budget, "BUDGET_BYTES_ENCODED");
            category = "budget";
            truncated = true;
            encodedBytes = null;
            decodedBytes = null;
          }
        }
        if (category !== "budget") {
          const decCount = decodedBytes != null ? decodedBytes : null;
          if (decCount != null && decCount > 0) {
            budget.totalDecoded += decCount;
            if (budget.totalDecoded > MAX_TOTAL_DECODED) {
              markIncomplete(budget, "BUDGET_BYTES_DECODED");
              category = "budget";
              truncated = true;
              encodedBytes = null;
              decodedBytes = null;
            }
          }
        }
        if (truncated && category !== "budget") {
          markIncomplete(budget, "ASSET_TRUNCATED");
        }
      }

      const rawMedia =
        res.mediaType ||
        (res.headers && (res.headers["content-type"] || res.headers["Content-Type"])) ||
        null;
      const rawEncoding =
        res.encoding ||
        (res.headers && (res.headers["content-encoding"] || res.headers["Content-Encoding"])) ||
        "identity";
      const normalizedEncoding =
        res.encoding != null && !String(res.encoding).includes(",")
          ? res.encoding
          : normalizeEncoding(rawEncoding);
      let encodingUnsupported = !!res.encodingUnsupported;
      let outCategory = category;
      let outEncoded = encodedBytes;
      let outDecoded = decodedBytes;
      if (normalizedEncoding === "unknown") {
        encodingUnsupported = true;
        if (budget) markIncomplete(budget, "ENCODING_UNSUPPORTED");
        outEncoded = null;
        outDecoded = null;
        outCategory = "error";
      }

      return {
        url: targetUrl,
        finalUrl: res.finalUrl || targetUrl,
        statusCode,
        ok: res.ok != null ? res.ok : statusCode >= 200 && statusCode < 300,
        category: outCategory,
        error: res.error || (encodingUnsupported ? "Unsupported encoding" : null),
        redirects: res.redirects || [],
        headers: res.headers || {},
        encodedBody: bodyBuf,
        decodedBody: decodedBuf,
        encodedBytes: outEncoded,
        decodedBytes: outDecoded,
        encoding: normalizedEncoding === "unknown" ? "unknown" : normalizedEncoding || "identity",
        mediaType: normalizeMediaType(rawMedia),
        truncated,
        decompressFailed: !!res.decompressFailed,
        encodingUnsupported,
        requestCount: 1,
      };
    });
  }

  const run = async () => {
    let started = nowFn();
    const redirectTrail = [];
    const visitedRedirects = new Set();

    const finish = (partial) => ({
      url: targetUrl,
      finalUrl: partial.finalUrl || targetUrl,
      statusCode: partial.statusCode || 0,
      ok: partial.ok === true,
      category: partial.category || "error",
      error: partial.error || null,
      redirects: redirectTrail.slice(),
      headers: partial.headers || {},
      encodedBody: partial.encodedBody || Buffer.alloc(0),
      decodedBody: partial.decodedBody || Buffer.alloc(0),
      encodedBytes: partial.encodedBytes != null ? partial.encodedBytes : null,
      decodedBytes: partial.decodedBytes != null ? partial.decodedBytes : null,
      encoding: partial.encoding || "identity",
      mediaType: partial.mediaType || "unknown",
      truncated: !!partial.truncated,
      decompressFailed: !!partial.decompressFailed,
      encodingUnsupported: !!partial.encodingUnsupported,
      requestCount: partial.requestCount || redirectTrail.length + (partial.counted ? 1 : 0),
    });

    const visit = async (urlString, redirectsLeft, httpMethod) => {
      if (budget && !checkDeadline(budget, nowFn)) {
        return finish({ category: "timeout", error: "Overall deadline exceeded", finalUrl: urlString });
      }
      if (budget && budget.count >= budget.maxRequests) {
        markIncomplete(budget, "BUDGET_REQUESTS");
        return finish({ category: "budget", error: "Request budget exhausted", finalUrl: urlString });
      }
      if (
        budget &&
        (budget.incompleteReasons.has("BUDGET_BYTES_ENCODED") ||
          budget.incompleteReasons.has("BUDGET_BYTES_DECODED"))
      ) {
        return finish({ category: "budget", error: "Byte budget exceeded", finalUrl: urlString });
      }

      let parsed;
      try {
        parsed = new URL(urlString);
        rejectEmbeddedCredentials(parsed);
        if (hasCredentialQuery(parsed)) {
          const err = new Error("URL contains credentials");
          err.code = "ERR_CREDENTIALS";
          throw err;
        }
      } catch (err) {
        if (err && err.code === "ERR_CREDENTIALS") {
          if (budget) markIncomplete(budget, "CREDENTIAL_URL_SKIPPED");
          return finish({ category: "credential", error: "URL contains credentials", finalUrl: urlString });
        }
        return finish({ category: "error", error: "Invalid URL", finalUrl: urlString });
      }

      if (!["http:", "https:"].includes(parsed.protocol)) {
        return finish({ category: "error", error: "Unsupported protocol", finalUrl: urlString });
      }

      if (nowFn() - started >= timeoutMs) {
        return finish({ category: "timeout", error: "Request timed out", finalUrl: urlString });
      }

      let resolved;
      try {
        resolved = await resolveHost(parsed.hostname, {
          dnsLookupFn,
          timeoutMs,
          nowFn,
          startedAt: started,
          deadlineAt: budget ? budget.deadlineAt : undefined,
        });
      } catch (err) {
        const c = classifyNetworkError(err);
        if (budget && c.category === "timeout") markIncomplete(budget, "BUDGET_TIME");
        return finish({ category: c.category, error: c.error, finalUrl: urlString });
      }

      if (nowFn() - started >= timeoutMs) {
        return finish({ category: "timeout", error: "Request timed out", finalUrl: urlString });
      }
      if (budget && !checkDeadline(budget, nowFn)) {
        return finish({ category: "timeout", error: "Overall deadline exceeded", finalUrl: urlString });
      }

      // Pace socket starts after DNS. Queueing time counts toward the overall
      // deadline but is not time spent waiting for a server response.
      if (originLastStart) {
        const before = nowFn();
        await waitOriginGap({originLastStart, now: nowFn, sleep: sleepFn}, urlString);
        started += nowFn() - before;
        if (budget && !checkDeadline(budget, nowFn)) {
          return finish({ category: "timeout", error: "Overall deadline exceeded", finalUrl: urlString });
        }
      }
      const remainingMs = Math.min(timeoutMs - (nowFn() - started),
        budget ? budget.deadlineAt - nowFn() : Infinity);
      if (remainingMs <= 0) {
        return finish({ category: "timeout", error: "Request timed out", finalUrl: urlString });
      }

      // Count this HTTP request
      if (budget) budget.count += 1;

      return new Promise((resolve) => {
        let finished = false;
        const done = (partial) => {
          if (finished) return;
          finished = true;
          resolve(finish(partial));
        };

        const client = parsed.protocol === "https:" ? https : http;
        const headers = {
          "User-Agent": USER_AGENT,
          Accept: accept,
          "Accept-Encoding": acceptEncoding,
          Host: parsed.host,
          Connection: "close",
        };

        const req = client.request(
          {
            protocol: parsed.protocol,
            hostname: resolved.address,
            port: parsed.port || (parsed.protocol === "https:" ? 443 : 80),
            path: parsed.pathname + parsed.search,
            method: httpMethod,
            headers,
            servername: parsed.hostname.replace(/^\[|\]$/g, ""),
            timeout: Math.max(1, Math.floor(remainingMs)),
            lookup: (_hostname, _opts, cb) => {
              cb(null, resolved.address, resolved.family);
            },
          },
          (res) => {
            if (finished) {
              res.resume();
              return;
            }
            if (nowFn() - started >= timeoutMs) {
              res.resume();
              if (budget) markIncomplete(budget, "BUDGET_TIME");
              return done({
                category: "timeout",
                error: "Request timed out",
                finalUrl: urlString,
                counted: true,
              });
            }
            if (budget && !checkDeadline(budget, nowFn)) {
              res.resume();
              return done({
                category: "timeout",
                error: "Overall deadline exceeded",
                finalUrl: urlString,
                counted: true,
              });
            }

            const statusCode = res.statusCode || 0;
            const location = res.headers.location;

            const encodedRemaining =
              budget != null ? Math.max(0, MAX_TOTAL_ENCODED - budget.totalEncoded) : maxEncoded;
            const decodedRemaining =
              budget != null ? Math.max(0, MAX_TOTAL_DECODED - budget.totalDecoded) : maxDecoded;
            const effectiveMaxEncoded = Math.min(maxEncoded, encodedRemaining);
            const effectiveMaxDecoded = Math.min(maxDecoded, decodedRemaining);

            // Redirects and final responses share one bounded body reader.
            const afterRedirectBody = (wire, decodedBytes, encoding, mediaType) => {
                if (!followRedirects) {
                  return done({
                    ok: false,
                    category: "redirect",
                    finalUrl: urlString,
                    statusCode,
                    headers: res.headers,
                    encoding: encoding === "unknown" ? "identity" : encoding,
                    mediaType,
                    encodedBytes: wire,
                    decodedBytes,
                    counted: true,
                  });
                }
                if (!location) {
                  if (budget) markIncomplete(budget, "REDIRECT_FAILURE");
                  return done({
                    category: "redirect_failure",
                    error: "Redirect missing Location",
                    finalUrl: urlString,
                    statusCode,
                    headers: res.headers,
                    counted: true,
                  });
                }
                let nextUrl;
                try {
                  const loc = String(location).trim();
                  if (!loc) throw new Error("empty");
                  const nextParsed = new URL(loc, parsed);
                  if (!["http:", "https:"].includes(nextParsed.protocol)) {
                    throw new Error("bad protocol");
                  }
                  rejectEmbeddedCredentials(nextParsed);
                  if (hasCredentialQuery(nextParsed)) {
                    const err = new Error("URL contains credentials");
                    err.code = "ERR_CREDENTIALS";
                    throw err;
                  }
                  nextUrl = nextParsed.toString();
                } catch (err) {
                  if (err && err.code === "ERR_CREDENTIALS") {
                    if (budget) markIncomplete(budget, "CREDENTIAL_URL_SKIPPED");
                    return done({
                      category: "credential",
                      error: "URL contains credentials",
                      finalUrl: urlString,
                      statusCode,
                      headers: res.headers,
                      counted: true,
                    });
                  }
                  if (budget) markIncomplete(budget, "REDIRECT_FAILURE");
                  return done({
                    category: "redirect_failure",
                    error: "Invalid redirect location",
                    finalUrl: urlString,
                    statusCode,
                    headers: res.headers,
                    counted: true,
                  });
                }

                redirectTrail.push({ from: urlString, to: nextUrl, statusCode });
                if (visitedRedirects.has(nextUrl)) {
                  if (budget) markIncomplete(budget, "REDIRECT_FAILURE");
                  return done({
                    category: "redirect_loop",
                    error: "Redirect loop detected",
                    finalUrl: urlString,
                    statusCode,
                    headers: res.headers,
                    counted: true,
                  });
                }
                visitedRedirects.add(urlString);

                if (redirectsLeft <= 0) {
                  if (budget) markIncomplete(budget, "REDIRECT_FAILURE");
                  return done({
                    category: "redirect_limit",
                    error: "Redirect limit exhausted",
                    finalUrl: urlString,
                    statusCode,
                    headers: res.headers,
                    counted: true,
                  });
                }

                const nextMethod = statusCode === 303 ? "GET" : httpMethod;
                return visit(nextUrl, redirectsLeft - 1, nextMethod)
                  .then((result) => {
                    if (!finished) {
                      finished = true;
                      resolve(result);
                    }
                  })
                  .catch(() => {
                    if (!finished) {
                      finished = true;
                      resolve(
                        finish({
                          category: "error",
                          error: "Redirect follow failed",
                          finalUrl: urlString,
                          counted: true,
                        })
                      );
                    }
                  });
            };

            const chunks = [];
            let total = 0;
            let truncated = false;
            let truncatedByEncodedBudget = false;
            let settled = false;

            const settleEncoded = (encodedBuf, receivedEncoded) => {
              if (settled || finished) return;
              settled = true;
              clearTimeout(wallTimer);

              if (nowFn() - started >= timeoutMs) {
                if (budget) markIncomplete(budget, "BUDGET_TIME");
                return done({
                  category: "timeout",
                  error: "Request timed out",
                  finalUrl: urlString,
                  counted: true,
                });
              }
              if (budget && !checkDeadline(budget, nowFn)) {
                return done({
                  category: "timeout",
                  error: "Overall deadline exceeded",
                  finalUrl: urlString,
                  counted: true,
                });
              }

              const encoding = normalizeEncoding(res.headers["content-encoding"]);
              const mediaType = normalizeMediaType(res.headers["content-type"]);
              const wireBytes =
                receivedEncoded != null ? receivedEncoded : Math.max(encodedBuf.length, total);

              if (budget) {
                budget.totalEncoded += wireBytes;
                if (budget.totalEncoded > MAX_TOTAL_ENCODED || truncatedByEncodedBudget) {
                  markIncomplete(budget, "BUDGET_BYTES_ENCODED");
                  return done({
                    category: "budget",
                    error: "Encoded byte budget exceeded",
                    finalUrl: urlString,
                    statusCode,
                    headers: res.headers,
                    encoding,
                    mediaType,
                    truncated: true,
                    encodedBytes: null,
                    decodedBytes: null,
                    counted: true,
                  });
                }
              }

              if (truncated || encodedBuf.length > effectiveMaxEncoded || wireBytes > effectiveMaxEncoded) {
                const byBudget =
                  budget &&
                  (truncatedByEncodedBudget || wireBytes > encodedRemaining || encodedBuf.length > encodedRemaining);
                if (budget) markIncomplete(budget, byBudget ? "BUDGET_BYTES_ENCODED" : "ASSET_TRUNCATED");
                return done({
                  category: byBudget
                    ? "budget"
                    : statusCode >= 200 && statusCode < 300
                      ? "truncated"
                      : "error",
                  error: byBudget ? "Encoded byte budget exceeded" : "Body truncated",
                  finalUrl: urlString,
                  statusCode,
                  headers: res.headers,
                  encoding,
                  mediaType,
                  truncated: true,
                  encodedBytes: null,
                  decodedBytes: null,
                  counted: true,
                });
              }

              if (encoding === "unknown") {
                if (budget) markIncomplete(budget, "ENCODING_UNSUPPORTED");
                return done({
                  category: "error",
                  error: "Unsupported encoding",
                  finalUrl: urlString,
                  statusCode,
                  headers: res.headers,
                  encoding,
                  mediaType,
                  encodedBytes: null,
                  decodedBytes: null,
                  encodingUnsupported: true,
                  counted: true,
                });
              }

              const dec = decompressBody(encodedBuf, encoding, effectiveMaxDecoded);
              if (!dec.ok) {
                if (dec.truncated || dec.reason === "TRUNCATED") {
                  const byBudget = budget && decodedRemaining <= maxDecoded;
                  if (budget) {
                    markIncomplete(budget, byBudget ? "BUDGET_BYTES_DECODED" : "ASSET_TRUNCATED");
                  }
                  return done({
                    category: byBudget ? "budget" : "truncated",
                    error: byBudget ? "Decoded byte budget exceeded" : "Decoded body too large",
                    finalUrl: urlString,
                    statusCode,
                    headers: res.headers,
                    encoding,
                    mediaType,
                    truncated: true,
                    encodedBytes: null,
                    decodedBytes: null,
                    counted: true,
                  });
                }
                if (budget) markIncomplete(budget, dec.reason);
                return done({
                  category: "error",
                  error: dec.reason === "ENCODING_UNSUPPORTED" ? "Unsupported encoding" : "Decompress failed",
                  finalUrl: urlString,
                  statusCode,
                  headers: res.headers,
                  encoding,
                  mediaType,
                  encodedBytes: null,
                  decodedBytes: null,
                  decompressFailed: dec.reason === "DECOMPRESS_FAILED",
                  encodingUnsupported: dec.reason === "ENCODING_UNSUPPORTED",
                  counted: true,
                });
              }

              const decodedBuf = dec.decoded;
              const decodedBytes = decodedBuf.length;

              if (budget) {
                budget.totalDecoded += decodedBytes;
                if (budget.totalDecoded > MAX_TOTAL_DECODED) {
                  markIncomplete(budget, "BUDGET_BYTES_DECODED");
                  return done({
                    category: "budget",
                    error: "Decoded byte budget exceeded",
                    finalUrl: urlString,
                    statusCode,
                    headers: res.headers,
                    encoding,
                    mediaType,
                    truncated: true,
                    encodedBytes: null,
                    decodedBytes: null,
                    counted: true,
                  });
                }
              }

              if (decodedBytes > effectiveMaxDecoded) {
                const byBudget = budget && decodedRemaining <= maxDecoded;
                if (budget) markIncomplete(budget, byBudget ? "BUDGET_BYTES_DECODED" : "ASSET_TRUNCATED");
                return done({
                  category: byBudget ? "budget" : "truncated",
                  error: byBudget ? "Decoded byte budget exceeded" : "Decoded body too large",
                  finalUrl: urlString,
                  statusCode,
                  headers: res.headers,
                  encoding,
                  mediaType,
                  truncated: true,
                  encodedBytes: null,
                  decodedBytes: null,
                  counted: true,
                });
              }

              if ([301,302,303,307,308].includes(statusCode)) {
                return afterRedirectBody(wireBytes, decodedBytes, encoding, mediaType);
              }
              const ok = statusCode >= 200 && statusCode < 300;
              done({
                ok,
                category: ok ? "ok" : "http_error",
                finalUrl: urlString,
                statusCode,
                headers: res.headers,
                encoding,
                mediaType,
                encodedBody: encodedBuf,
                decodedBody: decodedBuf,
                encodedBytes: encodedBuf.length,
                decodedBytes,
                truncated: false,
                counted: true,
              });
            };

            const wallTimer = setTimeout(() => {
              req.destroy(Object.assign(new Error("timeout"), { code: "ERR_MC0DE_TIMEOUT" }));
            }, Math.max(1, Math.floor(Math.min(timeoutMs - (nowFn() - started), budget ? budget.deadlineAt - nowFn() : Infinity))));

            res.on("data", (chunk) => {
              if (settled || finished) return;
              if (nowFn() - started >= timeoutMs) {
                truncated = true;
                res.destroy();
                settleEncoded(Buffer.concat(chunks), total);
                return;
              }
              if (budget && !checkDeadline(budget, nowFn)) {
                truncated = true;
                res.destroy();
                settleEncoded(Buffer.concat(chunks), total);
                return;
              }
              total += chunk.length;
              if (budget && total > decodedRemaining && total <= encodedRemaining &&
                  normalizeEncoding(res.headers["content-encoding"]) === "identity") {
                clearTimeout(wallTimer);
                settled = true;
                markIncomplete(budget, "BUDGET_BYTES_DECODED");
                res.destroy();
                return done({category:"budget", truncated:true, statusCode, finalUrl:urlString, counted:true});
              }
              if (!truncated && total <= effectiveMaxEncoded) {
                chunks.push(chunk);
              } else if (!truncated) {
                truncated = true;
                if (budget && total > encodedRemaining) truncatedByEncodedBudget = true;
                res.destroy();
                settleEncoded(Buffer.concat(chunks), total);
              }
            });
            res.on("end", () => {
              if (!settled && !finished) settleEncoded(Buffer.concat(chunks), total);
            });
            res.on("error", (err) => {
              clearTimeout(wallTimer);
              if (settled || finished) return;
              if (truncated) return settleEncoded(Buffer.concat(chunks), total);
              const c = classifyNetworkError(err);
              if (budget) markIncomplete(budget, c.category === "timeout" ? "BUDGET_TIME" : "NETWORK_ERROR");
              done({
                category: c.category,
                error: c.error,
                finalUrl: urlString,
                counted: true,
              });
            });
          }
        );

        req.on("timeout", () => {
          req.destroy(Object.assign(new Error("timeout"), { code: "ERR_MC0DE_TIMEOUT" }));
        });

        req.on("error", (err) => {
          if (finished) return;
          const c = classifyNetworkError(err);
          if (budget) {
            if (c.category === "timeout") markIncomplete(budget, "BUDGET_TIME");
            else if (c.category !== "private_address") markIncomplete(budget, "NETWORK_ERROR");
          }
          done({
            category: c.category,
            error: c.error,
            finalUrl: urlString,
            counted: true,
          });
        });

        req.end();
      });
    };

    return visit(targetUrl, maxRedirects, method);
  };

  return run();
}

async function fetchRobotsForOrigin(originUrl, ctx) {
  const origin = new URL(originUrl);
  const robotsUrl = `${origin.protocol}//${origin.host}/robots.txt`;
  if (ctx.requestImpl) await waitOriginGap(ctx, robotsUrl);
  const res = await requestOnce(robotsUrl, {
    timeoutMs: ctx.timeoutMs,
    maxRedirects: MAX_REDIRECTS,
    maxEncoded: MAX_ROBOTS_BYTES,
    maxDecoded: MAX_ROBOTS_BYTES,
    budget: ctx.budget,
    dnsLookup: ctx.dnsLookup,
    requestImpl: ctx.requestImpl,
    now: ctx.now,
    sleep: ctx.sleep,
    originLastStart: ctx.originLastStart,
    accept: "text/plain,*/*;q=0.8",
    acceptEncoding: "identity",
  });

  const status = res.statusCode || 0;

  if (res.category === "timeout" || res.category === "budget") {
    return { mode: "skip", rules: { skipOrigin: true }, reason: res.category === "timeout" ? "ROBOTS_UNAVAILABLE" : "BUDGET_REQUESTS", status };
  }
  if (res.category === "private_address") {
    return { mode: "skip", rules: { skipOrigin: true }, reason: "ORIGIN_SKIPPED", status };
  }
  if (
    res.category === "dns_error" ||
    res.category === "tls_error" ||
    res.category === "connection_error" ||
    res.category === "error" ||
    res.category === "redirect_failure" ||
    res.category === "redirect_loop" ||
    res.category === "redirect_limit"
  ) {
    return { mode: "skip", rules: { skipOrigin: true }, reason: "ROBOTS_UNAVAILABLE", status };
  }
  if (res.truncated || res.encodingUnsupported || res.decompressFailed) {
    return { mode: "skip", rules: { skipOrigin: true }, reason: "ROBOTS_UNAVAILABLE", status };
  }

  if (status === 429) {
    return { mode: "stop", rules: { skipOrigin: true }, reason: "ROBOTS_RATE_LIMITED", status };
  }
  if (status >= 500 && status <= 599) {
    return { mode: "skip", rules: { skipOrigin: true }, reason: "ROBOTS_UNAVAILABLE", status };
  }
  if (status === 404 || status === 410 || (status >= 400 && status <= 499)) {
    // ALL ALLOWED — not incomplete
    return {
      mode: "allow_all",
      rules: { allows: [], disallows: [], unavailableMode: "allow_all" },
      reason: null,
      status,
    };
  }
  if (status >= 200 && status < 300) {
    const text = (res.decodedBody || Buffer.alloc(0)).toString("utf8");
    const parsed = parseRobotsTxt(text, PRODUCT_UA_TOKEN);
    return {
      mode: "obey",
      rules: { ...parsed, unavailableMode: null },
      reason: null,
      status,
    };
  }
  // Other unexpected
  return { mode: "skip", rules: { skipOrigin: true }, reason: "ROBOTS_UNAVAILABLE", status };
}

function evaluateFindings(asset) {
  const findings = [];
  const cats = new Set(asset.categories || []);
  const enc = asset.encodedBytes;
  const dec = asset.decodedBytes;
  const encoding = asset.encoding;
  const status = asset.status;
  const mediaType = asset.mediaType;
  const outcome = asset.outcome;

  if (outcome === "measured" && enc != null) {
    if (cats.has("image") && enc > 512000) findings.push("AA-SIZE-001");
    if (cats.has("script") && enc > 256000) findings.push("AA-SIZE-002");
    if (cats.has("stylesheet") && enc > 102400) findings.push("AA-SIZE-003");
    if (cats.has("font") && enc > 153600) findings.push("AA-SIZE-004");
    if (
      (cats.has("script") || cats.has("stylesheet")) &&
      encoding === "identity" &&
      dec != null &&
      dec >= 10240
    ) {
      findings.push("AA-COMP-001");
    }
    if (
      status >= 200 &&
      status < 300 &&
      mediaType === "text/html" &&
      (cats.has("image") || cats.has("script") || cats.has("stylesheet") || cats.has("font"))
    ) {
      findings.push("AA-TYPE-001");
    }
  }

  if (status === 404 || status === 410) {
    findings.push("AA-FETCH-001");
  } else if (status && !(status >= 200 && status < 300)) {
    if (status === 401 || status === 403 || status === 429 || (status >= 500 && status <= 599)) {
      // inconclusive — incomplete, no fetch finding
    } else if (outcome === "measured" || outcome === "failed") {
      // definitive other non-2xx
      findings.push("AA-FETCH-002");
    }
  }

  return [...new Set(findings)];
}

function assetIdForIndex(i) {
  return `A${String(i + 1).padStart(4, "0")}`;
}

const FINDING_DESCRIPTIONS = {
  "AA-SIZE-001": "oversized image",
  "AA-SIZE-002": "oversized script",
  "AA-SIZE-003": "oversized stylesheet",
  "AA-SIZE-004": "oversized font",
  "AA-COMP-001": "uncompressed script/stylesheet",
  "AA-TYPE-001": "unexpected HTML media type",
  "AA-FETCH-001": "missing asset (404/410)",
  "AA-FETCH-002": "asset fetch failed",
};

function findingDescription(ruleId) {
  return FINDING_DESCRIPTIONS[ruleId] || "";
}

function countFailedAssets(report) {
  return (report.assets || []).filter((a) => a.outcome === "failed").length;
}

function buildReport({
  complete,
  references,
  uniqueAssets,
  measuredAssets,
  skippedAssets,
  requests,
  encodedBytesMeasured,
  decodedBytesMeasured,
  assets,
  findings,
  incompleteReasons,
}) {
  return {
    version: VERSION,
    complete: !!complete,
    summary: {
      references,
      uniqueAssets,
      measuredAssets,
      skippedAssets,
      requests,
      encodedBytesMeasured,
      decodedBytesMeasured,
      findings: findings.length,
    },
    assets,
    findings,
    incompleteReasons: [...incompleteReasons],
  };
}

function escapeHtml(s) {
  return String(s)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;")
    .replace(/'/g, "&#39;");
}

function escapeCsv(s) {
  const t = String(s ?? "");
  if (/[",\n\r]/.test(t)) return `"${t.replace(/"/g, '""')}"`;
  return t;
}

function formatJsonReport(report) {
  return JSON.stringify(report, null, 2) + "\n";
}

function formatCsvReport(report) {
  const header = [
    "complete",
    "references",
    "uniqueAssets",
    "measuredAssets",
    "skippedAssets",
    "requests",
    "encodedBytesMeasured",
    "decodedBytesMeasured",
    "findingsCount",
    "incompleteReasons",
    "assetId",
    "categories",
    "party",
    "status",
    "mediaType",
    "encoding",
    "encodedBytes",
    "decodedBytes",
    "outcome",
    "ruleIds",
  ].join(",");

  const findingsByAsset = new Map();
  for (const f of report.findings) {
    if (!findingsByAsset.has(f.assetId)) findingsByAsset.set(f.assetId, []);
    findingsByAsset.get(f.assetId).push(f.ruleId);
  }

  const base = [
    report.complete ? "true" : "false",
    report.summary.references,
    report.summary.uniqueAssets,
    report.summary.measuredAssets,
    report.summary.skippedAssets,
    report.summary.requests,
    report.summary.encodedBytesMeasured,
    report.summary.decodedBytesMeasured,
    report.summary.findings,
    escapeCsv(report.incompleteReasons.join(";")),
  ];

  const rows = [header];
  if (report.assets.length === 0) {
    rows.push(
      [
        ...base,
        "",
        "",
        "",
        "",
        "",
        "",
        "",
        "",
        "",
        "",
      ].join(",")
    );
  } else {
    for (const a of report.assets) {
      const rules = (findingsByAsset.get(a.id) || []).join(";");
      rows.push(
        [
          ...base,
          escapeCsv(a.id),
          escapeCsv((a.categories || []).join(";")),
          escapeCsv(a.party || ""),
          a.status == null ? "" : a.status,
          escapeCsv(a.mediaType || ""),
          escapeCsv(a.encoding || ""),
          a.encodedBytes == null ? "" : a.encodedBytes,
          a.decodedBytes == null ? "" : a.decodedBytes,
          escapeCsv(a.outcome || ""),
          escapeCsv(rules),
        ].join(",")
      );
    }
  }
  return rows.join("\n") + "\n";
}

function formatTxtReport(report) {
  const lines = [];
  lines.push(`mC0de Asset Audit v${report.version}`);
  lines.push(report.complete ? "COMPLETE" : "INCOMPLETE");
  const failedCount = countFailedAssets(report);
  lines.push(
    `Summary: references=${report.summary.references} unique=${report.summary.uniqueAssets} measured=${report.summary.measuredAssets} skipped=${report.summary.skippedAssets} failed=${failedCount} requests=${report.summary.requests} encodedBytesMeasured=${report.summary.encodedBytesMeasured} decodedBytesMeasured=${report.summary.decodedBytesMeasured} findings=${report.summary.findings}`
  );
  if (report.incompleteReasons.length) {
    lines.push(`IncompleteReasons: ${report.incompleteReasons.join(", ")}`);
  }
  lines.push("Assets:");
  for (const a of report.assets) {
    lines.push(
      `  ${a.id} categories=${(a.categories || []).join("|")} party=${a.party} status=${a.status} mediaType=${a.mediaType} encoding=${a.encoding} encodedBytes=${a.encodedBytes} decodedBytes=${a.decodedBytes} outcome=${a.outcome}`
    );
  }
  lines.push("Findings:");
  if (!report.findings.length) lines.push("  (none)");
  for (const f of report.findings) {
    const desc = findingDescription(f.ruleId);
    lines.push(desc ? `  ${f.assetId} ${f.ruleId}: ${desc}` : `  ${f.assetId} ${f.ruleId}`);
  }
  return lines.join("\n") + "\n";
}

function formatHtmlReport(report) {
  const rows = report.assets
    .map((a) => {
      const rules = report.findings
        .filter((f) => f.assetId === a.id)
        .map((f) => f.ruleId)
        .join("; ");
      return `<tr><td>${escapeHtml(a.id)}</td><td>${escapeHtml((a.categories || []).join(", "))}</td><td>${escapeHtml(a.party || "")}</td><td>${escapeHtml(String(a.status ?? ""))}</td><td>${escapeHtml(a.mediaType || "")}</td><td>${escapeHtml(a.encoding || "")}</td><td>${escapeHtml(String(a.encodedBytes ?? ""))}</td><td>${escapeHtml(String(a.decodedBytes ?? ""))}</td><td>${escapeHtml(a.outcome || "")}</td><td>${escapeHtml(rules)}</td></tr>`;
    })
    .join("\n");
  return `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<title>mC0de Asset Audit Report</title>
<style>
body{font-family:ui-sans-serif,system-ui,sans-serif;margin:1.5rem;color:#111;background:#f7f7f5}
h1{font-size:1.25rem;margin:0 0 .5rem}
.meta{margin-bottom:1rem}
table{border-collapse:collapse;width:100%;background:#fff}
th,td{border:1px solid #ccc;padding:.4rem .5rem;text-align:left;font-size:.875rem}
th{background:#eee}
.badge{display:inline-block;padding:.15rem .5rem;border:1px solid #999}
</style>
</head>
<body>
<h1>mC0de Asset Audit v${escapeHtml(report.version)}</h1>
<div class="meta">
<span class="badge">${report.complete ? "COMPLETE" : "INCOMPLETE"}</span>
<p>references=${report.summary.references}
 unique=${report.summary.uniqueAssets}
 measured=${report.summary.measuredAssets}
 skipped=${report.summary.skippedAssets}
 failed=${countFailedAssets(report)}
 requests=${report.summary.requests}
 encodedBytesMeasured=${report.summary.encodedBytesMeasured}
 decodedBytesMeasured=${report.summary.decodedBytesMeasured}
 findings=${report.summary.findings}</p>
<p>IncompleteReasons: ${escapeHtml(report.incompleteReasons.join(", ") || "(none)")}</p>
</div>
<table>
<thead><tr><th>ID</th><th>Categories</th><th>Party</th><th>Status</th><th>Media Type</th><th>Encoding</th><th>Encoded</th><th>Decoded</th><th>Outcome</th><th>Rules</th></tr></thead>
<tbody>
${rows || '<tr><td colspan="10">(no assets)</td></tr>'}
</tbody>
</table>
<h2>Findings</h2>
<ul>
${report.findings.length
  ? report.findings
      .map((f) => {
        const desc = findingDescription(f.ruleId);
        return `<li>${escapeHtml(f.assetId)} ${escapeHtml(f.ruleId)}${desc ? ": " + escapeHtml(desc) : ""}</li>`;
      })
      .join("\n")
  : "<li>(none)</li>"}
</ul>
</body>
</html>
`;
}

function formatReport(report, format) {
  if (format === "json") return formatJsonReport(report);
  if (format === "csv") return formatCsvReport(report);
  if (format === "html") return formatHtmlReport(report);
  return formatTxtReport(report);
}

function writeFileAtomicExclusive(fullPath, content, hooks = {}) {
  if (typeof hooks.writeFile === "function") {
    return hooks.writeFile(fullPath, content);
  }
  const resolved = path.resolve(fullPath);
  const parent = path.dirname(resolved);
  if (!fs.existsSync(parent)) {
    const e = new Error("Output directory does not exist");
    e.code = "ERR_OUT_DIR";
    throw e;
  }
  if (fs.existsSync(resolved)) {
    const e = new Error(FILE_EXISTS_MSG);
    e.code = "ERR_EXISTS";
    throw e;
  }
  let fd;
  try {
    fd = fs.openSync(resolved, fs.constants.O_WRONLY | fs.constants.O_CREAT | fs.constants.O_EXCL, 0o600);
    fs.writeFileSync(fd, content, "utf8");
  } catch (err) {
    if (err && err.code === "EEXIST") {
      const e = new Error(FILE_EXISTS_MSG);
      e.code = "ERR_EXISTS";
      throw e;
    }
    const e = new Error("Failed to write output file");
    e.code = "ERR_WRITE";
    e.cause = err;
    e.partialPossible = true;
    throw e;
  } finally {
    if (fd != null) {
      try {
        fs.closeSync(fd);
      } catch {
        /* ignore */
      }
    }
  }
}

async function ensureRobots(ctx, urlString) {
  const key = originKey(urlString);
  if (ctx.robotsCache.has(key)) return ctx.robotsCache.get(key);
  if (ctx.skippedOrigins.has(key)) {
    return { mode: "skip", rules: { skipOrigin: true }, reason: "ORIGIN_SKIPPED" };
  }
  const info = await fetchRobotsForOrigin(urlString, ctx);
  ctx.robotsCache.set(key, info);
  if (info.mode === "skip" || info.mode === "stop") {
    ctx.skippedOrigins.add(key);
    if (info.reason) markIncomplete(ctx.budget, info.reason);
    if (info.reason === "ROBOTS_RATE_LIMITED") markIncomplete(ctx.budget, "ROBOTS_RATE_LIMITED");
    else if (info.mode === "skip") markIncomplete(ctx.budget, info.reason || "ORIGIN_SKIPPED");
  }
  return info;
}

function looksLikeHtml(mediaType, decodedBody) {
  if (mediaType === "text/html" || /html/i.test(mediaType || "")) return true;
  const sample = (decodedBody || Buffer.alloc(0)).toString("utf8", 0, 512).trim();
  return /^<!DOCTYPE\s+html/i.test(sample) || /^<html[\s>]/i.test(sample);
}

/**
 * Programmatic API. options may include injectable:
 * dnsLookup, requestImpl, now, sleep, writeFile, clock
 */
async function runAudit(url, options = {}) {
  const maxAssets = options.maxAssets ?? DEFAULT_MAX_ASSETS;
  const maxRequests = options.maxRequests ?? DEFAULT_MAX_REQUESTS;
  const timeoutMs = options.timeoutMs ?? DEFAULT_TIMEOUT_MS;
  const now = options.now || options.clock || defaultNow;
  const sleep = options.sleep || defaultSleep;
  const budget = createBudgetState({
    maxRequests,
    maxAssets,
    now,
    overallDeadlineMs: options.overallDeadlineMs || OVERALL_DEADLINE_MS,
  });

  const ctx = {
    timeoutMs,
    budget,
    dnsLookup: options.dnsLookup,
    requestImpl: options.requestImpl,
    now,
    sleep,
    originLastStart: new Map(),
    robotsCache: new Map(),
    skippedOrigins: new Set(),
  };

  const incompleteReasons = budget.incompleteReasons;
  let exitCode = 0;
  let fatal = false;
  let fatalMessage = null;

  const emptyReport = (extra = {}) =>
    buildReport({
      complete: false,
      references: 0,
      uniqueAssets: 0,
      measuredAssets: 0,
      skippedAssets: 0,
      requests: budget.count,
      encodedBytesMeasured: 0,
      decodedBytesMeasured: 0,
      assets: [],
      findings: [],
      incompleteReasons,
      ...extra,
    });

  // Validate URL early if passed as string (CLI already validates)
  let seedUrl;
  try {
    seedUrl = options.skipSeedValidation ? String(url) : validateSeedUrl(url);
  } catch (err) {
    return {
      exitCode: 1,
      report: null,
      error: sanitizeMessage(err.message || "Invalid URL"),
      requests: 0,
      filesWritten: 0,
    };
  }

  // Robots for seed origin
  if (!checkDeadline(budget, now)) {
    const report = emptyReport();
    return { exitCode: 2, report, error: null, requests: budget.count, filesWritten: 0 };
  }

  const seedRobots = await ensureRobots(ctx, seedUrl);
  if (seedRobots.mode === "skip" || seedRobots.mode === "stop") {
    markIncomplete(budget, "SEED_INCONCLUSIVE");
    const report = buildReport({
      complete: false,
      references: 0,
      uniqueAssets: 0,
      measuredAssets: 0,
      skippedAssets: 0,
      requests: budget.count,
      encodedBytesMeasured: 0,
      decodedBytesMeasured: 0,
      assets: [],
      findings: [],
      incompleteReasons,
    });
    return { exitCode: 2, report, error: null, requests: budget.count, filesWritten: 0 };
  }

  if (!isAllowedByRobots(seedUrl, seedRobots.rules)) {
    markIncomplete(budget, "SEED_ROBOTS_BLOCKED");
    const report = buildReport({
      complete: false,
      references: 0,
      uniqueAssets: 0,
      measuredAssets: 0,
      skippedAssets: 0,
      requests: budget.count,
      encodedBytesMeasured: 0,
      decodedBytesMeasured: 0,
      assets: [],
      findings: [],
      incompleteReasons,
    });
    return { exitCode: 2, report, error: null, requests: budget.count, filesWritten: 0 };
  }

  // Fetch seed HTML (robots-aware redirects unless custom transport)
  let seedRes;
  if (ctx.requestImpl) {
    await waitOriginGap(ctx, seedUrl);
    seedRes = await requestOnce(seedUrl, {
      timeoutMs,
      maxRedirects: MAX_REDIRECTS,
      maxEncoded: MAX_HTML_DECODED,
      maxDecoded: MAX_HTML_DECODED,
      budget,
      dnsLookup: ctx.dnsLookup,
      requestImpl: ctx.requestImpl,
      now,
      sleep,
      originLastStart: ctx.originLastStart,
      accept: "text/html,application/xhtml+xml;q=0.9,*/*;q=0.8",
    });
  } else {
    seedRes = await fetchWithRobotsRedirects(seedUrl, ctx, {
      maxEncoded: MAX_HTML_DECODED,
      maxDecoded: MAX_HTML_DECODED,
      accept: "text/html,application/xhtml+xml;q=0.9,*/*;q=0.8",
      acceptEncoding: "gzip, deflate, br, identity",
    });
  }

  const seedStatus = seedRes.statusCode || 0;

  if (seedRes.category === "private_address") {
    return {
      exitCode: 1,
      report: null,
      error: "Refusing private/link-local address",
      requests: budget.count,
      filesWritten: 0,
    };
  }

  if (
    seedStatus === 401 ||
    seedStatus === 403 ||
    seedStatus === 429 ||
    (seedStatus >= 500 && seedStatus <= 599)
  ) {
    markIncomplete(budget, "SEED_INCONCLUSIVE");
    const report = buildReport({
      complete: false,
      references: 0,
      uniqueAssets: 0,
      measuredAssets: 0,
      skippedAssets: 0,
      requests: budget.count,
      encodedBytesMeasured: 0,
      decodedBytesMeasured: 0,
      assets: [],
      findings: [],
      incompleteReasons,
    });
    return { exitCode: 2, report, error: null, requests: budget.count, filesWritten: 0 };
  }

  // Successful 2xx rejected solely for size → incomplete, never NETWORK_ERROR
  if (seedRes.truncated || seedRes.category === "truncated") {
    if (!incompleteReasons.has("ASSET_TRUNCATED") && !incompleteReasons.has("BUDGET_BYTES_ENCODED") && !incompleteReasons.has("BUDGET_BYTES_DECODED")) {
      markIncomplete(budget, "ASSET_TRUNCATED");
    }
    const report = buildReport({
      complete: false,
      references: 0,
      uniqueAssets: 0,
      measuredAssets: 0,
      skippedAssets: 0,
      requests: budget.count,
      encodedBytesMeasured: 0,
      decodedBytesMeasured: 0,
      assets: [],
      findings: [],
      incompleteReasons,
    });
    return { exitCode: 2, report, error: null, requests: budget.count, filesWritten: 0 };
  }

  if (
    seedRes.encodingUnsupported ||
    seedRes.decompressFailed ||
    seedRes.category === "timeout" ||
    seedRes.category === "dns_error" ||
    seedRes.category === "tls_error" ||
    seedRes.category === "connection_error" ||
    seedRes.category === "redirect_failure" ||
    seedRes.category === "redirect_loop" ||
    seedRes.category === "redirect_limit" ||
    seedRes.category === "budget" ||
    seedRes.category === "error" ||
    !(seedStatus >= 200 && seedStatus < 300)
  ) {
    // Fatal for invalid seed network / non-HTML / non-2xx definitive
    if (seedStatus === 404 || seedStatus === 410 || (seedStatus >= 400 && seedStatus < 500 && seedStatus !== 401 && seedStatus !== 403 && seedStatus !== 429)) {
      // definitive failure fetching seed page
      fatal = true;
      fatalMessage = "Seed document fetch failed";
      return {
        exitCode: 1,
        report: null,
        error: fatalMessage,
        requests: budget.count,
        filesWritten: 0,
      };
    }
    if (!seedRes.ok) {
      // network etc. — do not reclassify size/budget truncations as NETWORK_ERROR
      if (seedRes.category === "timeout") {
        markIncomplete(budget, "BUDGET_TIME");
        const report = buildReport({
          complete: false,
          references: 0,
          uniqueAssets: 0,
          measuredAssets: 0,
          skippedAssets: 0,
          requests: budget.count,
          encodedBytesMeasured: 0,
          decodedBytesMeasured: 0,
          assets: [],
          findings: [],
          incompleteReasons,
        });
        return { exitCode: 2, report, error: null, requests: budget.count, filesWritten: 0 };
      }
      if (seedRes.category === "budget" || incompleteReasons.has("BUDGET_BYTES_ENCODED") || incompleteReasons.has("BUDGET_BYTES_DECODED")) {
        const report = buildReport({
          complete: false,
          references: 0,
          uniqueAssets: 0,
          measuredAssets: 0,
          skippedAssets: 0,
          requests: budget.count,
          encodedBytesMeasured: 0,
          decodedBytesMeasured: 0,
          assets: [],
          findings: [],
          incompleteReasons,
        });
        return { exitCode: 2, report, error: null, requests: budget.count, filesWritten: 0 };
      }
      if (incompleteReasons.size) {
        markIncomplete(budget, "NETWORK_ERROR");
        const report = buildReport({
          complete: false,
          references: 0,
          uniqueAssets: 0,
          measuredAssets: 0,
          skippedAssets: 0,
          requests: budget.count,
          encodedBytesMeasured: 0,
          decodedBytesMeasured: 0,
          assets: [],
          findings: [],
          incompleteReasons,
        });
        return { exitCode: 2, report, error: null, requests: budget.count, filesWritten: 0 };
      }
      return {
        exitCode: 1,
        report: null,
        error: "Seed document fetch failed",
        requests: budget.count,
        filesWritten: 0,
      };
    }
  }

  const finalHtmlUrl = seedRes.finalUrl || seedUrl;
  // Robots for final origin if redirected
  if (!sameOrigin(seedUrl, finalHtmlUrl)) {
    const finalRobots = await ensureRobots(ctx, finalHtmlUrl);
    if (finalRobots.mode === "skip" || finalRobots.mode === "stop") {
      markIncomplete(budget, "SEED_INCONCLUSIVE");
      const report = buildReport({
        complete: false,
        references: 0,
        uniqueAssets: 0,
        measuredAssets: 0,
        skippedAssets: 0,
        requests: budget.count,
        encodedBytesMeasured: 0,
        decodedBytesMeasured: 0,
        assets: [],
        findings: [],
        incompleteReasons,
      });
      return { exitCode: 2, report, error: null, requests: budget.count, filesWritten: 0 };
    }
    if (!isAllowedByRobots(finalHtmlUrl, finalRobots.rules)) {
      markIncomplete(budget, "SEED_ROBOTS_BLOCKED");
      const report = buildReport({
        complete: false,
        references: 0,
        uniqueAssets: 0,
        measuredAssets: 0,
        skippedAssets: 0,
        requests: budget.count,
        encodedBytesMeasured: 0,
        decodedBytesMeasured: 0,
        assets: [],
        findings: [],
        incompleteReasons,
      });
      return { exitCode: 2, report, error: null, requests: budget.count, filesWritten: 0 };
    }
  }

  if (!looksLikeHtml(seedRes.mediaType, seedRes.decodedBody)) {
    return {
      exitCode: 1,
      report: null,
      error: "Seed document is not HTML",
      requests: budget.count,
      filesWritten: 0,
    };
  }

  const htmlText = (seedRes.decodedBody || Buffer.alloc(0)).toString("utf8");
  let discovery;
  try {
    discovery = discoverAssets(htmlText, finalHtmlUrl);
  } catch {
    markIncomplete(budget, "PARSE_INCOMPLETE");
    discovery = { baseHref: finalHtmlUrl, references: [], parseError: true };
  }
  if (discovery.parseError) {
    markIncomplete(budget, "PARSE_INCOMPLETE");
  }

  const refCount = discovery.references.length;
  const skipReasonCounts = {};
  const byUrl = new Map(); // url -> {categories:Set, credential?, skip?}

  for (const ref of discovery.references) {
    if (ref.skipReason && ref.skipReason !== "credential") {
      skipReasonCounts[ref.skipReason] = (skipReasonCounts[ref.skipReason] || 0) + 1;
      continue;
    }
    if (ref.credential || ref.skipReason === "credential") {
      skipReasonCounts.credential = (skipReasonCounts.credential || 0) + 1;
      markIncomplete(budget, "CREDENTIAL_URL_SKIPPED");
      continue;
    }
    if (!ref.url) continue;
    if (!byUrl.has(ref.url)) {
      byUrl.set(ref.url, { categories: new Set(), url: ref.url });
    }
    byUrl.get(ref.url).categories.add(ref.category);
  }

  const uniqueList = [...byUrl.values()];
  let truncatedByMaxAssets = false;
  if (uniqueList.length > maxAssets) {
    truncatedByMaxAssets = true;
    markIncomplete(budget, "BUDGET_ASSETS");
    uniqueList.length = maxAssets;
  }

  const skippedAssets =
    Object.values(skipReasonCounts).reduce((a, b) => a + b, 0) +
    (truncatedByMaxAssets ? byUrl.size - maxAssets : 0);

  // Note: skippedAssets should count skipped references/assets; unique truncated ones beyond max
  // Recalculate skippedAssets properly
  const totalUniqueBeforeTruncate = byUrl.size;
  const skippedUniqueBeyond = truncatedByMaxAssets ? totalUniqueBeforeTruncate - maxAssets : 0;

  const assetsOut = [];
  const findingsOut = [];
  let measuredCount = 0;
  let encodedMeasured = 0;
  let decodedMeasured = 0;
  let assetIndex = 0;
  let itemsStarted = 0;

  for (const item of uniqueList) {
    if (!checkDeadline(budget, now)) {
      markIncomplete(budget, "BUDGET_TIME");
      break;
    }
    if (budget.count >= budget.maxRequests) {
      markIncomplete(budget, "BUDGET_REQUESTS");
      break;
    }
    if (
      budget.incompleteReasons.has("BUDGET_BYTES_ENCODED") ||
      budget.incompleteReasons.has("BUDGET_BYTES_DECODED")
    ) {
      break;
    }

    itemsStarted += 1;
    const assetUrl = item.url;
    const categories = [...item.categories].sort();
    const id = assetIdForIndex(assetIndex);
    assetIndex += 1;

    // Ensure robots for asset origin
    const robotsInfo = await ensureRobots(ctx, assetUrl);
    if (robotsInfo.mode === "skip" || robotsInfo.mode === "stop") {
      assetsOut.push({
        id,
        categories,
        party: sameOrigin(finalHtmlUrl, assetUrl) ? "first-party" : "third-party",
        status: null,
        mediaType: null,
        encoding: null,
        encodedBytes: null,
        decodedBytes: null,
        outcome: "skipped",
      });
      continue;
    }
    if (!isAllowedByRobots(assetUrl, robotsInfo.rules)) {
      assetsOut.push({
        id,
        categories,
        party: sameOrigin(finalHtmlUrl, assetUrl) ? "first-party" : "third-party",
        status: null,
        mediaType: null,
        encoding: null,
        encodedBytes: null,
        decodedBytes: null,
        outcome: "skipped",
      });
      continue;
    }

    // Check redirect target origins' robots inside requestOnce? Spec: Check robots.txt for each origin before requesting its resources, including redirect targets.
    // We'll handle redirect targets by wrapping - for injected transport tests, requestImpl handles it.
    // For real requests, enhance via onRedirect — keep simple: requestOnce follows redirects with DNS pin; robots for other origins checked if we add hook.
    // Implement fetchAsset that pre-checks robots on each redirect via custom loop when no requestImpl.

    let res;
    if (ctx.requestImpl) {
      await waitOriginGap(ctx, assetUrl);
      res = await requestOnce(assetUrl, {
        timeoutMs,
        maxRedirects: MAX_REDIRECTS,
        maxEncoded: MAX_ASSET_ENCODED,
        maxDecoded: MAX_ASSET_DECODED,
        budget,
        dnsLookup: ctx.dnsLookup,
        requestImpl: ctx.requestImpl,
        now,
        sleep,
        originLastStart: ctx.originLastStart,
        accept: "*/*",
        acceptEncoding: "gzip, deflate, br, identity",
      });
    } else {
      res = await fetchWithRobotsRedirects(assetUrl, ctx, {
        maxEncoded: MAX_ASSET_ENCODED,
        maxDecoded: MAX_ASSET_DECODED,
      });
    }

    const party = sameOrigin(finalHtmlUrl, res.finalUrl || assetUrl) ? "first-party" : "third-party";
    const status = res.statusCode || 0;
    const isRedirectFailure =
      res.category === "redirect_failure" ||
      res.category === "redirect_loop" ||
      res.category === "redirect_limit";

    let outcome = "failed";
    let encodedBytes = null;
    let decodedBytes = null;
    let encoding = res.encoding || null;
    let mediaType = res.mediaType || null;

    if (res.truncated || res.encodingUnsupported || res.decompressFailed) {
      outcome = "failed";
      if (res.encodingUnsupported) markIncomplete(budget, "ENCODING_UNSUPPORTED");
      if (res.decompressFailed) markIncomplete(budget, "DECOMPRESS_FAILED");
      if (res.truncated && !budget.incompleteReasons.has("BUDGET_BYTES_ENCODED") && !budget.incompleteReasons.has("BUDGET_BYTES_DECODED")) {
        markIncomplete(budget, "ASSET_TRUNCATED");
      }
    } else if (
      res.category === "timeout" ||
      res.category === "dns_error" ||
      res.category === "tls_error" ||
      res.category === "connection_error" ||
      isRedirectFailure ||
      res.category === "budget" ||
      res.category === "private_address" ||
      res.category === "credential" ||
      res.category === "error"
    ) {
      outcome = "failed";
      if (res.category === "timeout") markIncomplete(budget, "BUDGET_TIME");
      else if (res.category === "private_address") markIncomplete(budget, "ORIGIN_SKIPPED");
      else if (isRedirectFailure) markIncomplete(budget, "REDIRECT_FAILURE");
      else if (res.category === "credential") {
        /* CREDENTIAL_URL_SKIPPED already marked at hop */
      } else if (res.category !== "budget") markIncomplete(budget, "NETWORK_ERROR");
    } else if (status === 401 || status === 403 || status === 429 || (status >= 500 && status <= 599)) {
      outcome = "failed";
      markIncomplete(budget, "FETCH_INCONCLUSIVE");
      encodedBytes = null;
      decodedBytes = null;
    } else if (status >= 200 && status < 300) {
      outcome = "measured";
      encodedBytes = res.encodedBytes;
      decodedBytes = res.decodedBytes;
      // 204 / empty
      if (encodedBytes == null) encodedBytes = 0;
      if (decodedBytes == null) decodedBytes = 0;
      measuredCount += 1;
      encodedMeasured += encodedBytes;
      decodedMeasured += decodedBytes;
    } else {
      // definitive non-2xx (404/410/other)
      outcome = "failed";
      encodedBytes = null;
      decodedBytes = null;
    }

    const skipFetchFindings = isRedirectFailure || res.category === "credential";
    const asset = {
      id,
      categories,
      party,
      // Unresolved redirects / credential blocks must not surface fetch findings
      status: skipFetchFindings ? null : status || null,
      mediaType: outcome === "measured" || status ? mediaType : mediaType,
      encoding: outcome === "measured" ? encoding : encoding,
      encodedBytes,
      decodedBytes,
      outcome,
    };

    // Normalize nulls for failed
    if (outcome !== "measured") {
      asset.encodedBytes = null;
      asset.decodedBytes = null;
    }

    const ruleIds = skipFetchFindings ? [] : evaluateFindings(asset);
    for (const ruleId of ruleIds) {
      findingsOut.push({ assetId: id, ruleId });
    }
    assetsOut.push(asset);
  }

  // Budget-exhausted discovered assets count as skipped (unique + skipped), not omitted.
  for (let i = itemsStarted; i < uniqueList.length; i += 1) {
    const item = uniqueList[i];
    const categories = [...item.categories].sort();
    const id = assetIdForIndex(assetIndex);
    assetIndex += 1;
    assetsOut.push({
      id,
      categories,
      party: sameOrigin(finalHtmlUrl, item.url) ? "first-party" : "third-party",
      status: null,
      mediaType: null,
      encoding: null,
      encodedBytes: null,
      decodedBytes: null,
      outcome: "skipped",
    });
  }

  const skippedAssetsTotal =
    Object.values(skipReasonCounts).reduce((a, b) => a + b, 0) +
    skippedUniqueBeyond +
    assetsOut.filter((a) => a.outcome === "skipped").length;

  const complete = incompleteReasons.size === 0;
  const report = buildReport({
    complete,
    references: refCount,
    uniqueAssets: totalUniqueBeforeTruncate,
    measuredAssets: measuredCount,
    skippedAssets: skippedAssetsTotal,
    requests: budget.count,
    encodedBytesMeasured: encodedMeasured,
    decodedBytesMeasured: decodedMeasured,
    assets: assetsOut,
    findings: findingsOut,
    incompleteReasons,
  });

  if (!complete || findingsOut.length > 0) exitCode = 2;
  else exitCode = 0;

  return {
    exitCode,
    report,
    error: null,
    requests: budget.count,
    filesWritten: 0,
    requestedUrls: uniqueList.map((u) => u.url),
    skipReasonCounts,
  };
}

async function fetchWithRobotsRedirects(targetUrl, ctx, lim = {}) {
  const maxEncoded = lim.maxEncoded ?? MAX_ASSET_ENCODED;
  const maxDecoded = lim.maxDecoded ?? MAX_ASSET_DECODED;
  const accept = lim.accept || "*/*";
  const acceptEncoding = lim.acceptEncoding || "gzip, deflate, br, identity";
  let urlString = targetUrl;
  const trail = [];
  for (let hops = 0; hops <= MAX_REDIRECTS; hops += 1) {
    const robotsInfo = await ensureRobots(ctx, urlString);
    if (robotsInfo.mode === "skip" || robotsInfo.mode === "stop") {
      return {
        url: targetUrl,
        finalUrl: urlString,
        statusCode: 0,
        ok: false,
        category: "error",
        error: "Origin skipped",
        redirects: trail,
        headers: {},
        encodedBytes: null,
        decodedBytes: null,
        encoding: null,
        mediaType: null,
        truncated: false,
      };
    }
    if (!isAllowedByRobots(urlString, robotsInfo.rules)) {
      return {
        url: targetUrl,
        finalUrl: urlString,
        statusCode: 0,
        ok: false,
        category: "error",
        error: "Blocked by robots.txt",
        redirects: trail,
        headers: {},
        encodedBytes: null,
        decodedBytes: null,
        encoding: null,
        mediaType: null,
        truncated: false,
      };
    }

    const res = await requestOnce(urlString, {
      timeoutMs: ctx.timeoutMs,
      maxRedirects: 0,
      followRedirects: false,
      maxEncoded,
      maxDecoded,
      budget: ctx.budget,
      dnsLookup: ctx.dnsLookup,
      requestImpl: undefined,
      now: ctx.now,
      sleep: ctx.sleep,
      originLastStart: ctx.originLastStart,
      accept,
      acceptEncoding,
    });

    const status = res.statusCode || 0;
    if (res.category !== "redirect" || ![301, 302, 303, 307, 308].includes(status)) {
      res.redirects = trail.concat(res.redirects || []);
      return res;
    }

    if (
      res.category === "budget" ||
      ctx.budget.incompleteReasons.has("BUDGET_BYTES_ENCODED") ||
      ctx.budget.incompleteReasons.has("BUDGET_BYTES_DECODED")
    ) {
      res.redirects = trail.concat(res.redirects || []);
      return res;
    }

    const location = res.headers && res.headers.location;
    if (!location || hops === MAX_REDIRECTS) {
      markIncomplete(ctx.budget, "REDIRECT_FAILURE");
      res.category = hops === MAX_REDIRECTS ? "redirect_limit" : "redirect_failure";
      res.redirects = trail.concat(res.redirects || []);
      return res;
    }
    let nextUrl;
    try {
      const nextParsed = new URL(String(location).trim(), urlString);
      rejectEmbeddedCredentials(nextParsed);
      if (hasCredentialQuery(nextParsed)) {
        const err = new Error("URL contains credentials");
        err.code = "ERR_CREDENTIALS";
        throw err;
      }
      if (!["http:", "https:"].includes(nextParsed.protocol)) throw new Error("bad");
      nextUrl = nextParsed.toString();
    } catch (err) {
      if (err && err.code === "ERR_CREDENTIALS") {
        markIncomplete(ctx.budget, "CREDENTIAL_URL_SKIPPED");
        return {
          url: targetUrl,
          finalUrl: urlString,
          statusCode: status,
          ok: false,
          category: "credential",
          error: "URL contains credentials",
          redirects: trail,
          headers: res.headers || {},
          encodedBytes: null,
          decodedBytes: null,
          encoding: null,
          mediaType: null,
          truncated: false,
        };
      }
      markIncomplete(ctx.budget, "REDIRECT_FAILURE");
      res.category = "redirect_failure";
      res.redirects = trail.concat(res.redirects || []);
      return res;
    }
    if (trail.some((t) => t.to === nextUrl) || nextUrl === urlString) {
      markIncomplete(ctx.budget, "REDIRECT_FAILURE");
      return {
        url: targetUrl,
        finalUrl: urlString,
        statusCode: status,
        ok: false,
        category: "redirect_loop",
        error: "Redirect loop detected",
        redirects: trail.concat([{ from: urlString, to: nextUrl, statusCode: status }]),
        headers: res.headers || {},
        encodedBytes: null,
        decodedBytes: null,
      };
    }
    trail.push({ from: urlString, to: nextUrl, statusCode: status });
    urlString = nextUrl;
  }
  markIncomplete(ctx.budget, "REDIRECT_FAILURE");
  return {
    url: targetUrl,
    finalUrl: urlString,
    statusCode: 0,
    ok: false,
    category: "redirect_limit",
    error: "Redirect limit exhausted",
    redirects: trail,
    headers: {},
    encodedBytes: null,
    decodedBytes: null,
  };
}


function humanSummary(report) {
  const lines = [];
  const failedCount = countFailedAssets(report);
  lines.push(`${PRODUCT_NAME} v${report.version}`);
  lines.push(report.complete ? "Status: COMPLETE" : "Status: INCOMPLETE");
  lines.push(
    `references=${report.summary.references} uniqueAssets=${report.summary.uniqueAssets} measuredAssets=${report.summary.measuredAssets} skippedAssets=${report.summary.skippedAssets} failedAssets=${failedCount} requests=${report.summary.requests}`
  );
  lines.push(
    `encodedBytesMeasured=${report.summary.encodedBytesMeasured} decodedBytesMeasured=${report.summary.decodedBytesMeasured} findings=${report.summary.findings}`
  );
  if (report.incompleteReasons.length) {
    lines.push(`incompleteReasons=${report.incompleteReasons.join(",")}`);
  }
  if (report.findings.length) {
    lines.push("Findings:");
    for (const f of report.findings) {
      const desc = findingDescription(f.ruleId);
      lines.push(desc ? `- ${f.assetId} ${f.ruleId}: ${desc}` : `- ${f.assetId} ${f.ruleId}`);
    }
  }
  return lines.join("\n");
}

async function runCli(argv, runtime = {}) {
  let parsed;
  try {
    parsed = parseArgs(argv);
  } catch (err) {
    printStderr(sanitizeMessage(err.message || "Invalid arguments"));
    return { exitCode: 1, requests: 0, filesWritten: 0 };
  }

  if (parsed.help) {
    process.stdout.write(helpText());
    return { exitCode: 0, requests: 0, filesWritten: 0 };
  }
  if (parsed.version) {
    process.stdout.write(`${VERSION}\n`);
    return { exitCode: 0, requests: 0, filesWritten: 0 };
  }

  const result = await runAudit(parsed.url, {
    maxAssets: parsed.maxAssets,
    maxRequests: parsed.maxRequests,
    timeoutMs: parsed.timeoutMs,
    dnsLookup: runtime.dnsLookup,
    requestImpl: runtime.requestImpl,
    now: runtime.now,
    sleep: runtime.sleep,
    writeFile: runtime.writeFile,
  });

  if (result.error && !result.report) {
    printStderr(sanitizeMessage(result.error));
    return { exitCode: result.exitCode || 1, requests: result.requests || 0, filesWritten: 0 };
  }

  const report = result.report;
  let filesWritten = 0;

  if (parsed.output && parsed.format) {
    try {
      const body = formatReport(report, parsed.format);
      writeFileAtomicExclusive(parsed.output, body, { writeFile: runtime.writeFile });
      filesWritten = 1;
    } catch (err) {
      if (err && err.code === "ERR_EXISTS") {
        printStderr(FILE_EXISTS_MSG);
        return { exitCode: 1, requests: result.requests, filesWritten: 0 };
      }
      if (err && err.code === "ERR_OUT_DIR") {
        printStderr("Output directory does not exist");
        return { exitCode: 1, requests: result.requests, filesWritten: 0 };
      }
      if (err && err.partialPossible) {
        printStderr("Write failed; a partial output file may exist");
        return { exitCode: 1, requests: result.requests, filesWritten: 0 };
      }
      printStderr("Failed to write output file");
      return { exitCode: 1, requests: result.requests, filesWritten: 0 };
    }
  }

  if (parsed.json) {
    process.stdout.write(JSON.stringify(report) + "\n");
  } else if (!parsed.output) {
    process.stdout.write(humanSummary(report) + "\n");
  } else if (!parsed.json) {
    // exported only — short status to stderr is ok? Spec: diagnostics sanitized stderr.
    // Keep stdout quiet when exporting unless --json
    process.stdout.write(
      (report.complete ? "COMPLETE" : "INCOMPLETE") +
        ` findings=${report.summary.findings} measured=${report.summary.measuredAssets}\n`
    );
  }

  return {
    exitCode: result.exitCode,
    requests: result.requests,
    filesWritten,
    report,
  };
}

async function main() {
  const result = await runCli(process.argv.slice(2));
  process.exitCode = result.exitCode;
}

if (require.main === module) {
  main().catch(() => {
    printStderr("Fatal error");
    process.exitCode = 1;
  });
}

module.exports = {
  VERSION,
  USER_AGENT,
  PRODUCT_UA_TOKEN,
  FILE_EXISTS_MSG,
  DEFAULT_MAX_ASSETS,
  DEFAULT_MAX_REQUESTS,
  DEFAULT_TIMEOUT_MS,
  MIN_MAX_ASSETS,
  MAX_MAX_ASSETS,
  MIN_MAX_REQUESTS,
  MAX_MAX_REQUESTS,
  MIN_TIMEOUT_MS,
  MAX_TIMEOUT_MS,
  SAME_ORIGIN_GAP_MS,
  OVERALL_DEADLINE_MS,
  MAX_TOTAL_ENCODED,
  MAX_TOTAL_DECODED,
  MAX_HTML_DECODED,
  MAX_ASSET_ENCODED,
  MAX_ASSET_DECODED,
  FINDING_DESCRIPTIONS,
  parseArgs,
  validateSeedUrl,
  helpText,
  isPrivateIp,
  expandIpv6Hextets,
  ipv4FromHextetPair,
  requestOnce,
  resolveHost,
  parseRobotsTxt,
  isAllowedByRobots,
  discoverAssets,
  parseSrcset,
  decodeHtmlEntities,
  extractStartTags,
  evaluateFindings,
  findingDescription,
  formatReport,
  formatJsonReport,
  formatCsvReport,
  formatTxtReport,
  formatHtmlReport,
  humanSummary,
  countFailedAssets,
  writeFileAtomicExclusive,
  runAudit,
  runCli,
  sanitizeMessage,
  normalizeMediaType,
  normalizeEncoding,
  decompressBody,
  waitOriginGap,
  CREDENTIAL_QUERY_KEYS,
};
