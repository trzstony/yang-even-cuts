# Reproducible verification report

Original manuscript v2 commit: f514d0846b9cd2a45988037b82f3c733e3a9b8cc. The original TeX is in paper/; its SHA-256 hash matches paper/SHA256SUMS. The original PDF is available at the pinned manuscript commit above; the PDF checksum was also verified at the time of the clean build. No manuscript edits.

Lean 4.36.0; Mathlib v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Lake manifest pins the rest of the dependency graph. Source-only release; dependencies must be downloaded or restored through the Mathlib cache.

The project was recopied to a separate workspace with an initially empty local build directory and pinned Mathlib cache. The clean base build, base audit, fresh final Hodge-module/root build, final axiom audit and complete public print/check all returned exit code 0. Complete output logs are included. The final Hodge module was independently checked and freshly built in that clean workspace after the earlier base build. No proof artifacts from the old project were reused.

- 1194 physical source modules; every module explicitly imported by the root.
- 5067 source declarations headed by theorem/lemma, counted textually.
- 13151 total project declarations audited by Lean, including 10889 theorem declarations (also includes generated/private declarations).
- Forbidden proof placeholder/axiom scan found no sorry, admit, native_decide, sorryAx or custom axiom declaration in the proof source.
- Each project declaration passed the transitive allowed-axiom audit: only propext, Classical.choice, Quot.sound.
- Public signatures and #print axioms are recorded directly in logs/public-endpoints.log.
- Compiler warnings are preserved verbatim in logs (mostly style/deprecations); there are no compilation errors.

The numerical and mathematical statements covered are in PAPER-CROSSWALK.md, DOT-COVERAGE.md and CORRECTIONS.md; the formalized actual theorem is exactly the Lean statement, and mathematical correspondence to the manuscript is established by the explicit statement definitions, bridges and crosswalk. Alternative proofs of the same claims are documented. No extra project-level mathematical premises are assumed by public results.

Reproduce with scripts/verify.sh after installing the pinned Lean toolchain and Mathlib dependencies.
