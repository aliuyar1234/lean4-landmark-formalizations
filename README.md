# Lean 4 Landmark Mathematical Formalizations

A curated, machine-checked archive of **33 thematic clusters** spanning **47 mathematical theorems** formalized in **Lean 4 + Mathlib** by **Ali Uyar** ([aliuyar.dev](https://aliuyar.dev) · [github.com/aliuyar1234](https://github.com/aliuyar1234)), originally contributed as verified Pull Requests to [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents) against the [`FormalConjectures`](https://github.com/google-deepmind/formal-conjectures) (`9097e2f9`) and Open Problem Garden benchmarks.

Every Lean file in this archive compiles under `leanprover/lean4:v4.33.1` with **zero `sorry`**, **zero `native_decide`**, and **standard Lean 4 axioms only** (`[propext, Classical.choice, Quot.sound]`). Each cluster includes its exact Lean 4 source files (`lean/`), machine-readable provenance ledger (`manifest.json`), and a standalone **Formalization Companion Paper** (`PAPER.tex` + `PAPER.pdf`) documenting mathematical background, original attribution, proof-engineering architecture, and verification audit.

---

## Archive Summary

Pinned upstream commits, exact PR head SHAs, and live merge statuses (as of `2026-11-29`) are recorded in [`MANIFEST.json`](MANIFEST.json) alongside the cluster-level index in [`master_manifest.json`](master_manifest.json).

| Metric | Exact Value |
| --- | ---: |
| Pinned Lean 4 toolchain | `leanprover/lean4:v4.33.1` |
| Pinned `FormalConjectures` commit | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Thematic clusters | **33** |
| Distinct root theorems (`root_ids`) | **47** |
| Total Lean 4 Pull Requests (files) | **210** |
| Merged upstream (`merged`, as of `2026-11-29`) | **152** |
| Open upstream, awaiting the merger (`pending`, as of `2026-11-29`) | **58** |
| Direct end-to-end root proof clusters | **16** (23 direct root PRs: 23 merged, 0 open) |
| Modular proof suites / reduction clusters | **15** modular suites + **2** reduction clusters (60 reductions, 127 leaf proofs) |
| Total Lean 4 lines | **698,868** |
| Total Lean 4 declarations | **53,175** |

> **Attribution & Scope Policy:** All mathematical theorems formalized here are credited to their original authors in each cluster's companion paper and `manifest.json`. This repository records **machine-checked Lean 4 formalizations**, distinguishing explicitly between **Direct Root** proofs (complete end-to-end proofs matching the top-level target theorem statement), **Modular Suite** clusters (multi-PR proof suites and leaf closures within proof trees), and **Reduction** modules (certified kernel reductions and conditional top-level reductions).

---

## Highlights: Direct End-to-End Root Proofs (16 Clusters / 23 Root Theorems)

The following 16 clusters contain direct, end-to-end Lean 4 proofs of their root theorem statement(s):

- **Algebra, Logic & Set Theory:** Auslander-Reiten conjecture for Noetherian normal domains (Kimura 2023, [`32-auslander-reiten-normal`](32-auslander-reiten-normal/)); Ordinal Ramsey theorems for Erdős Problems 118 and 591 (Larson 2000, [`04-ordinal-ramsey-erdos-118-591`](04-ordinal-ramsey-erdos-118-591/)).
- **Geometry & Group Theory:** Gromov's Polynomial Growth Theorem ([`25-gromov-polynomial-growth`](25-gromov-polynomial-growth/)); Guth-Katz distinct distances theorem & Erdős Problems 89, 95, 100 ([`07-guth-katz-distinct-distances`](07-guth-katz-distinct-distances/)).
- **Combinatorics & Graph Theory:** Aharoni-Berger Infinite Menger Theorem / Erdős Problem 599 ([`06-aharoni-berger-infinite-menger`](06-aharoni-berger-infinite-menger/)); Erdős Problem 643 exact hypergraph Turán ([`10-erdos-643-hypergraph-turan`](10-erdos-643-hypergraph-turan/)); Erdős Problem 88 Kwan-Sah-Sauermann-Sawhney Ramsey ([`11-erdos-88-ksss-ramsey`](11-erdos-88-ksss-ramsey/)); Thomassen edge-disjoint Hamilton cycles in tournaments ([`22-thomassen-hamilton-cycles`](22-thomassen-hamilton-cycles/)); Erdős Problem 570 cycle Ramsey ([`23-erdos-570-cycle-ramsey`](23-erdos-570-cycle-ramsey/)).
- **Number Theory, Probability & Analysis:** Erdős Problem 787 Beker ([`09-erdos-787-beker`](09-erdos-787-beker/)); Erdős Problem 143 dilated sets ([`13-erdos-143-dilated-sets`](13-erdos-143-dilated-sets/)); Pham-Zakharov non-averaging sets / Erdős Problems 131 & 186 ([`14-pham-zakharov-non-averaging`](14-pham-zakharov-non-averaging/)); Hall-Tenenbaum divisor density / Erdős Problem 448 ([`15-hall-tenenbaum-erdos-448`](15-hall-tenenbaum-erdos-448/)); Knapowski-Turán Chebyshev's bias ([`16-chebyshev-bias-knapowski-turan`](16-chebyshev-bias-knapowski-turan/)); Erdős Problem 1081 sums of two squares ([`24-erdos-1081-two-squares`](24-erdos-1081-two-squares/)); Konyagin-Schlag minimum modulus of Littlewood polynomials / Erdős Problem 525 ([`29-erdos-525-konyagin-schlag`](29-erdos-525-konyagin-schlag/)).

---

## Complete 33-Cluster Archive Index

| # | Cluster | Mathematical Subject | Roots | PRs (M / P) | Scope | Lean Lines | Decls | Companion Paper |
| :-: | --- | --- | :-: | :-: | --- | ---: | ---: | :-: |
| 01 | [`01-alspach-conjecture`](01-alspach-conjecture/) | Alspach's Conjecture (odd, even, long cycles) | 3 | 152 (98 / 54) | Modular Suite | 354,659 | 34,113 | [PDF](01-alspach-conjecture/PAPER.pdf) |
| 02 | [`02-artin-primitive-roots`](02-artin-primitive-roots/) | Artin's Conjecture on Primitive Roots (conditional) | 3 | 6 (6 / 0) | Modular Suite | 63,163 | 2,985 | [PDF](02-artin-primitive-roots/PAPER.pdf) |
| 03 | [`03-dean-conjecture`](03-dean-conjecture/) | Dean's Conjecture on Cycles of Length Divisible by $k$ | 1 | 7 (7 / 0) | Modular Suite | 31,636 | 1,004 | [PDF](03-dean-conjecture/PAPER.pdf) |
| 04 | [`04-ordinal-ramsey-erdos-118-591`](04-ordinal-ramsey-erdos-118-591/) | Ordinal Ramsey Theory (Erdős 118, Larson, Erdős 591) | 3 | 3 (3 / 0) | **Direct Root** | 27,628 | 2,175 | [PDF](04-ordinal-ramsey-erdos-118-591/PAPER.pdf) |
| 05 | [`05-mills-constant-irrationality`](05-mills-constant-irrationality/) | Irrationality of Mills' Constant | 1 | 2 (2 / 0) | Modular Suite | 19,823 | 734 | [PDF](05-mills-constant-irrationality/PAPER.pdf) |
| 06 | [`06-aharoni-berger-infinite-menger`](06-aharoni-berger-infinite-menger/) | Infinite Menger's Theorem (Aharoni-Berger / Erdős 599) | 2 | 2 (2 / 0) | **Direct Root** | 19,512 | 1,606 | [PDF](06-aharoni-berger-infinite-menger/PAPER.pdf) |
| 07 | [`07-guth-katz-distinct-distances`](07-guth-katz-distinct-distances/) | Guth-Katz Distinct Distances (Erdős 89, 95, 100) | 3 | 3 (3 / 0) | **Direct Root** | 15,461 | 788 | [PDF](07-guth-katz-distinct-distances/PAPER.pdf) |
| 08 | [`08-shelah-spencer-zero-one-law`](08-shelah-spencer-zero-one-law/) | Shelah-Spencer Zero-One Law for Random Graphs | 1 | 1 (1 / 0) | Modular Suite | 12,282 | 484 | [PDF](08-shelah-spencer-zero-one-law/PAPER.pdf) |
| 09 | [`09-erdos-787-beker`](09-erdos-787-beker/) | Erdős Problem 787 (Beker's Theorem) | 1 | 1 (1 / 0) | **Direct Root** | 11,626 | 420 | [PDF](09-erdos-787-beker/PAPER.pdf) |
| 10 | [`10-erdos-643-hypergraph-turan`](10-erdos-643-hypergraph-turan/) | Erdős Problem 643 (Exact Hypergraph Turán, $t \ge 4$) | 1 | 1 (1 / 0) | **Direct Root** | 10,911 | 418 | [PDF](10-erdos-643-hypergraph-turan/PAPER.pdf) |
| 11 | [`11-erdos-88-ksss-ramsey`](11-erdos-88-ksss-ramsey/) | Erdős Problem 88 (Kwan-Sah-Sauermann-Sawhney) | 1 | 1 (1 / 0) | **Direct Root** | 10,386 | 340 | [PDF](11-erdos-88-ksss-ramsey/PAPER.pdf) |
| 12 | [`12-erdos-114-lemniscate-length`](12-erdos-114-lemniscate-length/) | Erdős Problem 114 (Lemniscate Length, Large $n$) | 1 | 1 (1 / 0) | Modular Suite | 10,249 | 315 | [PDF](12-erdos-114-lemniscate-length/PAPER.pdf) |
| 13 | [`13-erdos-143-dilated-sets`](13-erdos-143-dilated-sets/) | Erdős Problem 143(i) (Dilated Primitive Sets) | 1 | 1 (1 / 0) | **Direct Root** | 9,989 | 489 | [PDF](13-erdos-143-dilated-sets/PAPER.pdf) |
| 14 | [`14-pham-zakharov-non-averaging`](14-pham-zakharov-non-averaging/) | Pham-Zakharov Non-Averaging Sets (Erdős 131 & 186) | 2 | 2 (2 / 0) | **Direct Root** | 8,738 | 1,382 | [PDF](14-pham-zakharov-non-averaging/PAPER.pdf) |
| 15 | [`15-hall-tenenbaum-erdos-448`](15-hall-tenenbaum-erdos-448/) | Hall-Tenenbaum Divisor Distribution (Erdős 448) | 3 | 3 (3 / 0) | **Direct Root** | 8,573 | 380 | [PDF](15-hall-tenenbaum-erdos-448/PAPER.pdf) |
| 16 | [`16-chebyshev-bias-knapowski-turan`](16-chebyshev-bias-knapowski-turan/) | Chebyshev's Bias (Knapowski-Turán Natural Density) | 1 | 1 (1 / 0) | **Direct Root** | 8,519 | 262 | [PDF](16-chebyshev-bias-knapowski-turan/PAPER.pdf) |
| 17 | [`17-erdos-980-elliott-nonresidues`](17-erdos-980-elliott-nonresidues/) | Erdős Problem 980 (Elliott $k$-th Power Nonresidues) | 1 | 1 (1 / 0) | Modular Suite | 7,893 | 366 | [PDF](17-erdos-980-elliott-nonresidues/PAPER.pdf) |
| 18 | [`18-maxwell-conjecture-three-charges`](18-maxwell-conjecture-three-charges/) | Maxwell's Conjecture for Three Point Charges | 1 | 1 (1 / 0) | Modular Suite | 7,662 | 450 | [PDF](18-maxwell-conjecture-three-charges/PAPER.pdf) |
| 19 | [`19-erdos-387-binomial-divisors`](19-erdos-387-binomial-divisors/) | Erdős Problem 387 (Divisors of Binomial Coefficients) | 1 | 1 (1 / 0) | Modular Suite | 7,410 | 816 | [PDF](19-erdos-387-binomial-divisors/PAPER.pdf) |
| 20 | [`20-erdos-933-mahler-smooth`](20-erdos-933-mahler-smooth/) | Erdős Problem 933 (Mahler Smooth-Part Growth) | 1 | 1 (1 / 0) | Modular Suite | 6,405 | 295 | [PDF](20-erdos-933-mahler-smooth/PAPER.pdf) |
| 21 | [`21-adamczewski-faverjon-mahler`](21-adamczewski-faverjon-mahler/) | Adamczewski-Faverjon Theorem on Mahler Functions | 1 | 1 (1 / 0) | Modular Suite | 5,832 | 236 | [PDF](21-adamczewski-faverjon-mahler/PAPER.pdf) |
| 22 | [`22-thomassen-hamilton-cycles`](22-thomassen-hamilton-cycles/) | Edge-Disjoint Hamilton Cycles in Tournaments | 1 | 1 (1 / 0) | **Direct Root** | 5,698 | 243 | [PDF](22-thomassen-hamilton-cycles/PAPER.pdf) |
| 23 | [`23-erdos-570-cycle-ramsey`](23-erdos-570-cycle-ramsey/) | Erdős Problem 570 (Cycle-Graph Ramsey Numbers) | 1 | 1 (1 / 0) | **Direct Root** | 5,083 | 171 | [PDF](23-erdos-570-cycle-ramsey/PAPER.pdf) |
| 24 | [`24-erdos-1081-two-squares`](24-erdos-1081-two-squares/) | Erdős Problem 1081 (Representations as Two Squares) | 1 | 1 (1 / 0) | **Direct Root** | 4,678 | 205 | [PDF](24-erdos-1081-two-squares/PAPER.pdf) |
| 25 | [`25-gromov-polynomial-growth`](25-gromov-polynomial-growth/) | Gromov's Polynomial Growth Theorem | 1 | 1 (1 / 0) | **Direct Root** | 4,565 | 151 | [PDF](25-gromov-polynomial-growth/PAPER.pdf) |
| 26 | [`26-erdos-360-totient-partition`](26-erdos-360-totient-partition/) | Erdős Problem 360 (Deshouillers-Freiman / Lev Cyclic Leaf) | 1 | 1 (1 / 0) | Modular Suite | 4,293 | 152 | [PDF](26-erdos-360-totient-partition/PAPER.pdf) |
| 27 | [`27-pfister-pythagoras-number`](27-pfister-pythagoras-number/) | Pfister's Pythagoras Number Lower Bound (CEP Motzkin) | 1 | 1 (1 / 0) | Modular Suite | 3,889 | 163 | [PDF](27-pfister-pythagoras-number/PAPER.pdf) |
| 28 | [`28-sic-povm-dimension-68`](28-sic-povm-dimension-68/) | Open Quantum Problem 23: Dimension-68 SIC-POVM FQD Leaf | 1 | 1 (1 / 0) | Modular Suite | 2,883 | 209 | [PDF](28-sic-povm-dimension-68/PAPER.pdf) |
| 29 | [`29-erdos-525-konyagin-schlag`](29-erdos-525-konyagin-schlag/) | Erdős Problem 525 (Konyagin-Schlag Minimum Modulus) | 1 | 1 (1 / 0) | **Direct Root** | 2,397 | 1,283 | [PDF](29-erdos-525-konyagin-schlag/PAPER.pdf) |
| 30 | [`30-erdos-413-barriers`](30-erdos-413-barriers/) | Erdős Problem 413(ii) (Lau's Block Brun Sieve for $\omega$-Barriers) | 1 | 1 (1 / 0) | Modular Suite | 2,279 | 170 | [PDF](30-erdos-413-barriers/PAPER.pdf) |
| 31 | [`31-erdos-1-sum-distinct-n9`](31-erdos-1-sum-distinct-n9/) | Erdős Problem 1 ($n = 9$ Sum-Distinct Sets, Kernel Reduction) | 1 | 1 (1 / 0) | Reduction | 1,625 | 176 | [PDF](31-erdos-1-sum-distinct-n9/PAPER.pdf) |
| 32 | [`32-auslander-reiten-normal`](32-auslander-reiten-normal/) | Auslander-Reiten Conjecture for Normal Domains (Kimura) | 1 | 1 (1 / 0) | **Direct Root** | 1,065 | 46 | [PDF](32-auslander-reiten-normal/PAPER.pdf) |
| 33 | [`33-finite-groups-and-curvature`](33-finite-groups-and-curvature/) | Solvable $S_3$-Conjecture (1,103-line reduction), Erdős 1162 (295-line leaf), Positive Curvature (top-level reduction and four subproof PRs) | 3 | 7 (3 / 4) | Reduction | 2,056 | 148 | [PDF](33-finite-groups-and-curvature/PAPER.pdf) |
| **Total** | **33 clusters** | **47 distinct root theorems** | **47** | **210 (152 / 58)** | **16 Direct / 15 Modular / 2 Reduction** | **698,868** | **53,175** | **33 PDFs** |

*(Column key: `M` = merged into `lefttosolve2/open-math-agents`; `P` = open PR awaiting the upstream merger as of `2026-11-29`. Live SHAs and timestamps are pinned in [`MANIFEST.json`](MANIFEST.json).)*

---

## Repository Structure

```text
lean4-landmark-formalizations/
├── README.md                  # Archive overview and complete index
├── MANIFEST.json              # Pinned toolchain, FormalConjectures commit, and all 210 PRs with head SHAs
├── master_manifest.json       # Cluster-level catalog of all 33 clusters and 210 PRs
├── COMPENDIUM.pdf             # 12-page master compendium
└── <NN-cluster-name>/
    ├── manifest.json          # Exact PR numbers, URLs, statements, and line/declaration counts
    ├── PAPER.tex              # LaTeX source for the Formalization Companion Paper
    ├── PAPER.pdf              # Compiled companion PDF (4-7 pages)
    └── lean/
        └── *.lean             # Zero-sorry, zero-native_decide Lean 4 proof artifacts
```

## Verification Standards

1. **Zero Proof Shortcuts:** Every `.lean` artifact in this archive is audited for zero `sorry`, zero `sorryAx`, zero `admit`, zero `native_decide`, zero `unsafe` / `implemented_by`, and zero custom `axiom` declarations.
2. **Standard Logical Foundation:** All proofs rely strictly on Lean 4's standard classical axioms: `propext`, `Classical.choice`, and `Quot.sound`.
3. **Kernel-Checked Computation:** Where finite combinatorial certificates are needed (such as the Boolean-cube threshold tables, Bellman DP envelopes, and bitset branch-and-bound refutation in [`31-erdos-1-sum-distinct-n9`](31-erdos-1-sum-distinct-n9/)), computation runs strictly inside Lean's trusted kernel via `decide +kernel` rather than external compiler evaluation (`native_decide`).
4. **Upstream Provenance:** Each PR in [`MANIFEST.json`](MANIFEST.json) pins its exact pull request URL, commit SHA (`headSha`), state, timestamps, local file path, and line count against `lefttosolve2/open-math-agents` (`FormalConjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, toolchain `leanprover/lean4:v4.33.1`). Adapted upstream Lean libraries (such as Kneser's theorem by Bakšys and Dillies, `SICLean` by Yaoling Yang, or companion modules credited in source headers) are acknowledged in both source files and companion papers.

## Author

**Ali Uyar** · Vienna, Austria · [aliuyar.dev](https://aliuyar.dev) · [github.com/aliuyar1234](https://github.com/aliuyar1234)
