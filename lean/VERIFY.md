# Reproducible verification report — v3

Original manuscript v3 commit: `7be675b06143cc85b78b6fe3c7e8639c76059c31`. Original unmodified TeX in `paper/Yang-B26.tex`; SHA-256 `87e9cc80c627cd3896952ef5f4dd7e8bbb9b3b1d8ee0117085459bc635e15893`. The paper diff relative to v2 is included. No manuscript edits.

Lean 4.36.0, Mathlib v4.36.0 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`); exact dependency revisions in the Lake manifest.

**All verification stages completed successfully.** The separately kernel-checked v2 sources were copied unchanged. The first build compiled the original import graph, but root loading detected six modules appended after that build began. The final integrated build refreshed the graph and incorporated every v3 module. A second independent fresh workspace with an empty local project build directory and the pinned Mathlib/toolchain cache then rebuilt all final source modules; the complete axiom, public-endpoint and restricted-endpoint dependency audits ran on that clean project root. Full logs and status are included. No user-specific local files or compiler/cache artifacts are included.

- 1,264 physical source modules (1,194 unchanged v2 modules + 70 added v3 modules). Every module explicitly imported by root.
- 5,204 textually counted named theorem/lemma declarations (137 new v3 entries). Count excludes generated/private theorem names not explicitly named in the source.
- 13,739 project declarations audited by Lean, including 11,360 theorem declarations (generated/private declarations included).
- No sorry, admit, native_decide, sorryAx, or custom axiom declaration in the source scan.
- Every audited project declaration depends on a subset of only `propext`, `Quot.sound`, `Classical.choice`.
- Independent transitive dependency traversal: 74,815 declarations; no restricted v2 endpoint used by the unrestricted v3 main or B26 proof.
- Main theorem, all permutation wedge bounds/equality, physical B26, additional estimates and public signatures checked. See `logs/public-endpoints.log`.
- Build warnings (mostly linter and deprecation notices) retained in the build logs. The initial stale-graph root loading trace is also retained for transparency; no errors in the final integrated or independent clean build.

The source-to-Lean mathematical correspondence is in `PAPER-CROSSWALK.md`, `DOT-COVERAGE.md`, `V3-CORRECTIONS.md`, and the unchanged-result v2 ledger under `baseline-v2/`. Kernel acceptance pertains to the Lean statements; manuscript correspondence is documented separately.

To reproduce the pinned check run `lake exe cache get`, then `scripts/verify.sh` in a fresh extraction. No original manuscript, dependency source or protected material was modified or published.
