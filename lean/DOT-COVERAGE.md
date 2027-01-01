# Master proof coverage: Zhao–Yu v3

Source: `paper/Yang-B26.tex`, commit `7be675b06143cc85b78b6fe3c7e8639c76059c31`, exact SHA-256 in `paper/SHA256SUMS`.

**Mathematical status:** All Section 1–12 obligations, including the v3 changes, have been individually kernel-checked. The final integrated build and comprehensive project audit have passed. No user manuscript changes. V2's 1194 checked source modules are byte-for-byte preserved; 70 new v3 modules provide the unrestricted proof and supplemental estimates.

| Section | Mathematical coverage | Status |
|---|---|---|
| 1 | Exact unrestricted volume theorem and common-frame equality, all orders, wedge maximum/iff, exact pure/mixed density and physical B26, trace and attainment, proportional consequence | Individually checked |
| 2 | CAR, weighted exterior estimate and entropy/one-body moment bound, finite/complex and inhomogeneous extensions | Checked v2; unchanged |
| 3 | Two- and many-copy rotation; primitive quotient, binomial tail and both intermediate-order localization estimates; new uniform (p,q) tail-window inequalities | Checked; new V3SupplementalScales |
| 4 | All intermediate operator bounds, separated inverses, ordered comparison, Hessian, analytic transfer, physical concentration and Gram spectral gap | Checked v2; unchanged |
| 5 | Wick coefficient identities, weighted Euler, arbitrary inputs, normalized q-independent crude bound, commutator iteration, both exponential tests, p-level class, continuation, quadratic estimates, positive families, peak vector and full primitive induction including exact initial scale | Checked v3 individually |
| 6 | Actual leading eigenform, simultaneous common pair, every frame plane coefficient squared ≤4/s, sharp affine bounds, central cut | Checked v3 individually |
| 7 | Physical polar transport, spectral and Gaussian finite-difference estimates, summable lattice density errors, absolute neighbor comparison and fixed 1100-step iteration, selected near-optimal volume | Checked v3 individually |
| 8 | Weighted inverse estimate including even-parity orbit, attenuation, history, compactness, graph-to-frame recovery, two-form exponential | Checked v2; unchanged |
| 9 | Quantitative variance and diffuse bounds, return to a single grade for arbitrary actual maximizer | Checked v3 individually |
| 10 | Best normalized power and tangent equations in the actual frame, unit/nonvanishing conditions | Checked v3 individually |
| 11 | Sector/single occupancy and paired equality; sharp affine normalized forward/reverse string losses including newly explicit κ ratio; deflation bounds | Checked v2 and V3KappaRatio |
| 12 | Both degree-ratio regimes and separated deflation contradiction; bad sequence from denial of absolute threshold, exact final equality directions | Checked v3 individually |

Main public declarations and their precise manuscript correspondence appear in `PAPER-CROSSWALK.md`. Detailed unchanged v2 mathematics appears in `baseline-v2/PAPER-CROSSWALK.md` and its original complete `baseline-v2/DOT-COVERAGE.md`. Dependency graph: `module-dependencies.json`; proof of statement independence: `scripts/V3DependencyAudit.lean`. Changes/alternate proofs: `V3-CORRECTIONS.md`, `baseline-v2/CORRECTIONS.md`.

## Final checklist
- [x] Exact original source, verified checksum.
- [x] Unrestricted main theorem and physical B26 individually compiled using only standard axioms.
- [x] All new intermediate mathematical claims individually checked.
- [x] All root source modules included (1264 source modules, 70 v3).
- [x] Exact v2-to-v3 diff crosswalk.
- [x] Dependency audit of 74,815 transitive declarations, no restricted v2 endpoint used.
- [x] Integrated build with all final root imports.
- [x] Full allowed-axiom audit of every final project declaration.
- [x] Public signatures and final archive checks.
