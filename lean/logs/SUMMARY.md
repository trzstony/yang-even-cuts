# Verification evidence (v2)

Pinned manuscript: `f514d0846b9cd2a45988037b82f3c733e3a9b8cc`. Lean 4.36.0 / Mathlib v4.36.0.

- Clean final build: **9,092 jobs passed**.
- **13,151** project declarations (10,889 theorem declarations) passed the axiom audit; only `propext`, `Quot.sound`, `Classical.choice`.
- [Exact public signatures and axiom results](public-endpoints.log).
- Complete [clean base build](clean-base-build.log.gz), [final build](clean-final-build.log.gz) and [axiom audit](axiom-audit.log.gz) logs are stored as gzip-compressed text.

The checks use the Lean kernel, not a separate kernel implementation. See [VERIFY.md](../VERIFY.md) for reproduction and scope.
