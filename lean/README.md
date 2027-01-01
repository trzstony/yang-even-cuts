# Sharp Yang bounds for growing even fermionic cuts — Lean 4 formalization

This Lean 4 project formalizes Zhao–Yu v2, **Sharp Yang bounds for growing even fermionic cuts**. It is pinned to the original manuscript commit `f514d0846b9cd2a45988037b82f3c733e3a9b8cc` at [trzstony/yang-even-cuts](https://github.com/trzstony/yang-even-cuts). The exact manuscript TeX is supplied in `paper/`, unmodified; the PDF is at the [pinned v2 repository commit](https://github.com/trzstony/yang-even-cuts/blob/f514d0846b9cd2a45988037b82f3c733e3a9b8cc/Yang-B26.pdf).

## Main declarations

All names are in namespace `YangEvenCuts`.

| Declaration | Result |
|---|---|
| `sharp_yang_triple : TripleYangClaim` | Theorem 1.1: uniform sufficiently-large threshold, exact maximum and both common-frame equality directions. |
| `sharp_yang_all_permutations` | All six orderings of the three half-degrees, including repeated degrees. |
| `sharp_yang_wedge_ordered`, `sharp_yang_wedge_all_permutations` | Sharp exterior multiplication bounds and the exact two-input equality condition. |
| `sharp_yang_B26` | Corollary 1.2: actual binomial-rescaled physical partial trace of every PSD trace-one density operator; all eigenvalues bounded and a paired pure state attains the bound. |
| `sharp_yang_B26_proportional` | Sufficiently large proportional even cuts. |
| `sharp_yang_physical_support`, `physicalCut_trace_exact` | Antisymmetric left-particle support and literal complex trace equal to the binomial coefficient. |
| `physicalCut_bridge`, `physicalCut_rankOne_bridge`, `physicalCut_nonzero_eigenvalue_iff` | Exact physical/determinant normalization, reduction and eigenvalue bridges. |
| `flat_hodge_complement` | Hodge complement of a normalized flat power in any orthonormal frame, up to a unit phase. |
| `yang_eq_B26Value`, `B26Value_literal` | Exact factorial/binomial conversion. |

The statements use the actual finite complex graded exterior coordinate model, the actual unitary orthonormal-frame action, normalized powers and mixed-state density matrices. No main assertion is conditional on an unproved project-specific mathematical premise.

## Reproduce

Lean **4.36.0**, Mathlib **v4.36.0** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). The Lake manifest pins all dependency revisions. With elan installed, from this directory:

```sh
lean --version
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/PublicEndpoints.lean
```

The first build is substantial, even after fetching Mathlib's compiled cache. The source archive intentionally excludes the local compiler, Mathlib cache and compiled artifacts. Do not use `lake update` if reproducing the pinned build. `scripts/verify.sh` runs the same checks after dependency setup. The audit traverses the transitive axioms of every project declaration, including intermediate and private ones, and rejects every axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

## Correspondence and verification

- `PAPER-CROSSWALK.md`: manuscript-line ranges, labeled results, checked declaration/module mapping and alternate derivations.
- `DOT-COVERAGE.md`: current section-level coverage checklist, followed by the chronological proof-development ledger (earlier session "next" boxes are historical).
- `DEPENDENCIES.md`: module development and proof dependency map.
- `CORRECTIONS.md`: finite constants, repaired details and equivalent proof routes; manuscript unchanged.
- `THIRD_PARTY/`: attribution and licensing of reused setup.
- `logs/`: fresh-build, full project-axiom and public-signature logs, included with the verified final archive.

Kernel acceptance pertains to the Lean statements; correspondence to the prose manuscript is documented separately, including alternative rigorous derivations.

**Verification result:** clean build passed for every one of the 1194 source modules, with 5067 named source theorems/lemmas and 13151 audited declarations (10889 theorem declarations). All use only the three standard axioms. See VERIFY.md and the complete logs.

For readable build and audit results, see [verification evidence](logs/SUMMARY.md). Full lengthy build logs are gzip-compressed; extract with `gzip -dk <file>.gz`. Source proof files and the pinned Lake configuration are unchanged.
