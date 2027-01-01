# Sharp Yang bounds for growing even fermionic cuts

Preprint v3 · 31 December 2026

[Read the paper (PDF)](Yang-B26.pdf) · [LaTeX source](Yang-B26.tex) · [File checksums](SHA256SUMS) · [Open Quantum Problems B26](https://openquantumproblems.com/p/B26)

[Lean 4 formalization](#lean-4-formalization) · [Explore the research archive](#research-materials-for-exploring-yangs-conjecture)

## Result

The manuscript gives a proof of the exact Yang bound for a family of growing even cuts. In a complex one-particle space of dimension $M=2m$, put $N=2n$ and $K=2k$ with $2\le k<n<m$. Sort $(k,n-k,m-n)$ as $r\le s\le t$. There is an absolute threshold $r_0$ such that whenever $r\ge r_0$, for every density operator on the $N$-fermion space,

$$
\lambda_{\max}(\gamma_\rho^{(K)})
\le \frac{\binom nk\binom{m-n+k}{k}}{\binom mk},
\qquad \mathrm{Tr}(\gamma_\rho^{(K)})=\binom NK.
$$

Yang’s paired state attains the bound. Theorem 1.1 gives the sharp complex exterior-product inequality and its common-frame equality condition. Corollary 1.2 gives the density-matrix statement, using $h$ for the half-particle number denoted by $n$ here.

**Version 3 removes the restriction $s\le Cr^2$ from versions 1 and 2.** Both larger half-degrees can grow arbitrarily fast. For example, the theorem now covers $(r,s,t)=(d,d^3,d^3)$ for all sufficiently large $d$. Section 5.2 normalizes the Wick operators before multiplying them, so the error estimates remain uniform in the larger degrees.

This is partial progress on B26. The argument gives no numerical cutoff. It leaves odd cuts and the general bounded-minimum case outside its scope and does not classify mixed maximizers.

## Lean 4 formalization

The v3 theorem and its physical density-matrix corollary have been formalized in **Lean 4.36.0 / Mathlib v4.36.0**. The [Lean project](lean/) contains the checked source, pinned dependencies and reproducible verification evidence. This is the unrestricted result with an absolute minimum half-degree threshold; it does not assume the earlier quadratic growth restriction.

| Paper result | Lean declaration |
|---|---|
| Theorem 1.1, sharp volume bound and common-frame equality | [`v3Sharp_yang_triple`](lean/YangEvenCuts/V3TripleYangTheorem.lean) ([precise statement](lean/YangEvenCuts/V3Statements.lean)) |
| Exterior-product inequalities and equality in every ordering | [`sharp_yang_v3_wedge_all_permutations`](lean/YangEvenCuts/V3SharpYangPermutation.lean) |
| Corollary 1.2, physical mixed-state density-matrix bound, normalization and paired attainment | [`sharp_yang_v3_B26`](lean/YangEvenCuts/V3SharpYangB26.lean) |

**Verification:** the independent clean project rebuild completed all 9,232 jobs. The audit checked 13,739 project declarations in 1,264 source modules, including intermediate proofs, with only `propext`, `Quot.sound` and `Classical.choice`. There are no unproved proof placeholders or custom axioms. The unrestricted endpoint's 74,815-declaration transitive dependency audit also confirms it does not depend on the restricted v2 result.

- [Verification report and pinned versions](lean/VERIFY.md)
- [Exact public signatures, build and axiom evidence](lean/logs/SUMMARY.md)
- [Paper-to-Lean crosswalk](lean/PAPER-CROSSWALK.md) and [section-by-section coverage](lean/DOT-COVERAGE.md)
- [Third-party provenance](lean/THIRD_PARTY/PROVENANCE.md) and [AI-use disclosure for the Lean work](lean/AI-USE.md)
- [Historical v2 Lean project (immutable commit)](https://github.com/trzstony/yang-even-cuts/tree/a2a22e3bcf1953aed75835143b14ef9d09b7f282/lean)

To reproduce the Lean build, install elan, clone this repository, and run:

```sh
cd lean
lake exe cache get
./scripts/verify.sh
```

The kernel checks the formal declarations; their correspondence with the prose manuscript is documented in the crosswalk. This is not a separate kernel implementation check or an independent human referee report. The theorem remains partial progress on B26, as explained above.

## Revision history

- **[v3](https://github.com/trzstony/yang-even-cuts/releases/tag/v3) · 31 December 2026.** Theorem 1.1 and Corollary 1.2 now require only a sufficiently large minimum half-degree. The main proof changes are in §§5–6.
- **[v2](https://github.com/trzstony/yang-even-cuts/releases/tag/v2) · 31 December 2026.** Section 1 now explains which estimates adapt [Zirun Nie’s version 6.0](https://github.com/GhoulRabbit/yang-pairing-fixed-order/blob/1ab353b8d39fc35e27b6a8d73d2d4aae59e5e1ca/paper.tex). It describes the one-body exponential moment, the rotation of multiple copies, the choice of a critical pair and the estimates for singly occupied planes. It also cites [Bero Roos’s subset convolution inequality](https://arxiv.org/abs/1906.06176v2). The theorem statements and proofs are unchanged.
- **[v1](https://github.com/trzstony/yang-even-cuts/releases/tag/v1) · 30 December 2026.** Original preprint submitted as [partial progress on B26](https://github.com/jpbruneton/open_quantum_problems/issues/244).

## Research materials for exploring Yang’s conjecture

We’ve made our [research archive](https://github.com/trzstony/yang-even-cuts/releases/tag/data-v1) publicly available to anyone who wants to continue exploring Yang’s conjecture. It contains 5,593 files across eight ZIP archives, including proof notes, supporting lemmas, scripts, certificates, numerical data and unsuccessful approaches.

**[Download the proof notes and scripts](https://github.com/trzstony/yang-even-cuts/releases/download/data-v1/research-01.zip)** (144 MB). You can open this ZIP on its own. To explore the balanced cases over the **real** numbers, start in `workflow/pharos/research/`.

| Half-degrees | Start with |
|---|---|
| (13, 13, 13) | `balanced_thirteen.md` |
| (14, 14, 14) | `balanced_fourteen_complete.md` |
| (15, 15, 15) | `balanced_fifteen_complete.md` |
| (16, 16, 16) | `balanced_sixteen_complete.md` |

These finite cases are separate from the preprint’s asymptotic theorem over the complex numbers. The archive also preserves exploratory drafts and failed proof attempts. Some internal references are unavailable in the public snapshot.

For the numerical arrays and compressed JSON data, see the [full release and extraction instructions](https://github.com/trzstony/yang-even-cuts/releases/tag/data-v1). You can also [browse the file manifest](https://github.com/trzstony/yang-even-cuts/releases/download/data-v1/MANIFEST.sha256) before downloading. We welcome questions, corrections and extensions through [GitHub Issues](https://github.com/trzstony/yang-even-cuts/issues).

## Review and AI use

OpenAI models were used extensively for literature searches, mathematical discovery, proof development, drafting and error analysis. The broader project used ChatGPT Pro and Codex, including the Danus and Pharos research workflows. Separate Codex sessions running gpt-6-astra through Pharos proposed and checked intermediate arguments. Codex reconstructed the complex proof, checked the translation to B26 and prepared the LaTeX. AI reviewers examined the earlier manuscript and the revised estimates. These reviews can share errors. The Lean formalization was subsequently developed and checked with OpenAI ChatGPT/Codex assistance. Its source and kernel-checking evidence are linked above; there is no independent human referee report.

The proof is self-contained and uses no computational certificates. Section 1 gives the normalizations and related work. The main estimates are Proposition 5.1, the neighboring-degree comparison in §7, the inverse estimate in §8 and the two rigidity arguments in §12. Corrections are welcome through repository issues. Please cite the version and the relevant section or equation.

## Reproduction

With a standard TeX Live installation, run the following commands from the repository root. The first checks the distributed files. The second builds the paper in a separate directory. PDF metadata can vary between builds.

```sh
shasum -a 256 -c SHA256SUMS
mkdir -p build
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build Yang-B26.tex
```

The output is a 35-page PDF. The bibliography is embedded in the standalone LaTeX source.

## Citation

Tianrun Zhao and Nengkun Yu. *Sharp Yang bounds for growing even fermionic cuts*. Preprint, version 3, 31 December 2026. [Versioned release](https://github.com/trzstony/yang-even-cuts/releases/tag/v3).
