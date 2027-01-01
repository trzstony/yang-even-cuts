# Verification evidence (v3)

Pinned manuscript: `7be675b06143cc85b78b6fe3c7e8639c76059c31`. Lean 4.36.0 / Mathlib v4.36.0.

- Independent clean rebuild: **9,232 jobs passed**; no project build cache reused.
- **13,739** project declarations (11,360 theorem declarations) passed the axiom audit; only `propext`, `Quot.sound`, `Classical.choice`.
- **74,815** transitive declarations checked without a restricted v2 endpoint in the unrestricted proof.
- [Exact public signatures and axiom results](public-endpoints.log); [dependency audit](restricted-endpoint-independence.log).
- Complete [clean build](clean-build.log.gz), [final integrated build](final-incremental-build.log.gz) and [axiom audit](axiom-audit.log.gz) logs are stored as gzip-compressed text. The [earlier stale import graph build trace](initial-build-stale-import-graph.log.gz) is retained with local build paths redacted; the subsequent integrated and clean builds succeeded.

The checks use the Lean kernel, not a separate kernel implementation. See [VERIFY.md](../VERIFY.md) for reproduction and scope.
