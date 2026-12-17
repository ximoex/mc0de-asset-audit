# mC0de Asset Audit v1.0.4

Inventory and measure assets referenced by **one** public HTML page.

## Usage

```bash
npx mc0de-asset-audit https://example.com
npx mc0de-asset-audit https://example.com --json
npx mc0de-asset-audit https://example.com --output report.json --format json
```

Requires Node.js >= 18. Zero runtime dependencies.

## Options

| Option | Default | Range | Description |
|--------|---------|-------|-------------|
| `--max-assets N` | 100 | 1–500 | Max unique assets to fetch |
| `--max-requests N` | 150 | 1–1000 | Global HTTP request budget (includes robots + redirects) |
| `--timeout N` | 10000 | 100–30000 | Per-request timeout in milliseconds |
| `--output PATH` | — | — | Write report exclusively to PATH (requires `--format`) |
| `--format FMT` | — | json\|csv\|txt\|html | Report format (requires `--output`) |
| `--json` | — | — | Emit exactly one JSON object on stdout |
| `--help` | — | — | Show help (alone) |
| `--version` | — | — | Print `1.0.4` (alone) |

There is **no** `--overwrite` flag. If the destination exists, the tool exits 1 with:
`File exists: choose another filename or delete it yourself.`

## Limits (v1.0.4)

- One HTML page + directly referenced assets only (no crawl)
- Sequential requests; minimum 250 ms between starts to the same origin
- Max 5 redirects per fetch; 120 s overall deadline
- 2 MiB decoded HTML; 512 KiB robots.txt; 10 MiB encoded and decoded per asset
- 50 MiB total encoded and 50 MiB total decoded response bodies (measured separately)
- robots.txt checked per origin (including redirect targets)
- User-Agent: `mC0deAssetAudit/1.0.4`

## Exit codes

| Code | Meaning |
|------|---------|
| 0 | Clean complete run (no findings) |
| 1 | Invalid arguments, fatal seed failure, or export failure |
| 2 | Findings at threshold and/or incomplete run |

An incomplete run is never reported as clean.

## Privacy

Asset Audit never prints raw URLs, paths, query strings, fragments, credentials, response bodies, headers, exception messages, user filenames, or discovered attribute text. Assets are identified as `A0001`, `A0002`, … with category and first/third-party only.

## Manual interpretation

- Byte totals are **measured-only** (actual encoded wire bytes and decoded bodies). `Content-Length` is never used as the measurement.
- Findings are actionable rule IDs (`AA-SIZE-*`, `AA-COMP-001`, `AA-TYPE-001`, `AA-FETCH-*`). There is no overall score and no “Healthy” label.
- Incomplete reasons use fixed codes (for example `ROBOTS_UNAVAILABLE`, `BUDGET_REQUESTS`, `SEED_INCONCLUSIVE`). Review them before treating counts as final.
- Export formats share one schema. Incomplete scans may still export a diagnostic report marked INCOMPLETE when `--output` is given.

## Product boundaries

Asset Audit reports only asset-related measurements and the minimal fetch status needed to interpret them. Other mC0de products own adjacent work:

- **Link Patrol** — navigation link validation and broken page discovery
- **Site Map** — multi-page crawl and sitemap generation
- **X-Ray** — general HTTP security / header analysis
- **Redirect Trace** — redirect-chain diagnostics
- **Accessibility Audit** — accessibility checks
- **Privacy Audit** — tracking / privacy analysis
- **Project Audit** — local codebase inspection
- **Secret Guard** — credential detection

## Later (not v1.0.4)

- Multi-page inventories
- CSS `url()` / `@import` discovery
- Browser rendering
- Image dimensions
- Responsive-image recommendations
- Cache policy analysis
- Optimization suggestions

## License

MIT — see LICENSE.txt

Version 1.0.3 uses bounded body measurements for redirect hops. Reserved addresses are rejected for literal hosts and DNS results. Tests use local sockets with a test-only transport adapter. Discovery is static HTML parsing, with no rendering or JavaScript execution.

## Links

- Website: [mc0de.com](https://mc0de.com/)
- Source code: [github.com/ximoex/mc0de-asset-audit](https://github.com/ximoex/mc0de-asset-audit)
- npm: [npmjs.com/package/mc0de-asset-audit](https://www.npmjs.com/package/mc0de-asset-audit)

© 2026 mC0de. Released under the MIT License.
