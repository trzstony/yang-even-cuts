# Sharp Yang bounds for growing even fermionic cuts — Lean 4 formalization (v3)

This project formalizes Zhao–Yu's v3 manuscript, **Sharp Yang bounds for growing even fermionic cuts**, pinned to commit `7be675b06143cc85b78b6fe3c7e8639c76059c31` at [trzstony/yang-even-cuts](https://github.com/trzstony/yang-even-cuts). The original TeX is supplied without edits in `paper/Yang-B26.tex`; `paper/SHA256SUMS` identifies the exact source.

## Main declarations

Namespace `YangEvenCuts`.

| Declaration | Result |
|---|---|
| `v3Sharp_yang_triple : TripleYangV3Claim` | Absolute sufficiently-large minimum half-degree threshold, exact triple maximum, both directions of common-frame equality. No restriction on growth of either larger degree. |
| `sharp_yang_v3_all_permutations` | All six orders, including repeated degrees. |
| `sharp_yang_v3_wedge_ordered`, `sharp_yang_v3_wedge_all_permutations` | Sharp exterior-product maximum and exact common-frame equality. |
| `sharp_yang_v3_B26` | Physical B26 corollary for every PSD trace-one density operator, exact binomial-rescaled partial trace, upper bound on all eigenvalues and pure-attainment eigenvalue. |
| `sharp_yang_v3_range_iff`, `sharp_yang_v3_B26_proportional` | Absolute minimum threshold and proportional even cuts. |
| `sharp_yang_physical_support`, `physicalCut_trace_exact` | Antisymmetric left-particle support and exact complex trace. |
| `physicalCut_bridge`, `physicalCut_rankOne_bridge`, `physicalCut_nonzero_eigenvalue_iff` | Exact physical/determinant reduction and normalization. |
| `flat_hodge_complement`, `yang_eq_B26Value`, `B26Value_literal` | Hodge complement, exact formula and binomial specialization. |

The checked model is the finite complex graded exterior-coordinate space, unitary frame action, normalized powers and actual tensor partial trace. The former v2 endpoints remain as separately verified historical results; the unrestricted v3 proof does not invoke the v2 theorem as a premise.

## Reproduce

Lean **4.36.0**, Mathlib **v4.36.0** (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). Use the supplied Lake manifest to pin all dependencies.

```sh
lean --version
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/V3PublicEndpoints.lean
lake env lean scripts/V3DependencyAudit.lean
```

The first build takes time even with Mathlib's cache. The source archive excludes compiled artifacts and toolchains. The axiom audit checks every project declaration, including intermediate proofs; only `propext`, `Classical.choice`, `Quot.sound` are permitted. See the final verification log/report.

## Correspondence and scope

`PAPER-CROSSWALK.md` maps v3 changes and the unchanged sections. `baseline-v2/` retains the detailed independently verified v2 ledger, crosswalk and attribution context. `DOT-COVERAGE.md`, `V3-COVERAGE.md`, `V3-DEPENDENCIES.md`, and `V3-CORRECTIONS.md` record the v3 changes, proof dependency graph, and alternate derivations. The manuscript remains unchanged. Kernel acceptance concerns the Lean statements; correspondence to the manuscript is documented by the definitions and the crosswalk.

**Final verification:** 1264 modules built, all 13,739 project declarations audited with only the three standard axioms. See VERIFY.md.

For readable build and audit results, see [verification evidence](logs/SUMMARY.md). Full lengthy build logs are gzip-compressed; extract with `gzip -dk <file>.gz`. Source proof files and the pinned Lake configuration are unchanged.
