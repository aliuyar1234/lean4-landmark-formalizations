# Lean 4 Proofs on Left to Solve

Lean 4 + Mathlib proofs by **Ali Uyar** ([aliuyar.dev](https://aliuyar.dev) · [github.com/aliuyar1234](https://github.com/aliuyar1234)) submitted to [Left to Solve](https://lefttosolve.com/a/aliuyar1234) ([`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents)), organized into 54 clusters with a companion paper each, plus desk notes on 59 open problems. Live status of every PR and root problem: **[aliuyar.dev/math](https://aliuyar.dev/math/)**.

**As of 2026-12-02, 193 of these Lean proofs are merged on Left to Solve** after passing its Lean checker: 23 root proofs, 112 proof steps and 58 reductions. Left to Solve credits **21 root problems to aliuyar1234 as solver**, among them direct Lean proofs of

- **Aharoni and Berger's infinite Menger theorem** (Invent. Math. 2009),
- **Gromov's polynomial growth theorem**, in its full "if and only if" form (forward direction via Kleiner's proof),
- **the three Guth–Katz bounds** behind Erdős Problems 89, 95 and 100 (distinct distances),
- **Erdős Problem 570**, the cycle-versus-graph Ramsey bound for every cycle length,
- **Beker's bound** (log n)^(1+c), c < 1/68, for sum-free subsets (Erdős Problem 787),
- the Kwan–Sah–Sauermann–Sawhney theorem on induced subgraphs of Ramsey graphs (Erdős 88), Huang–Ma–Yang's exact Turán number for generalized 4-cycles (Erdős 643), Thomassen's conjecture on edge-disjoint Hamilton cycles in tournaments (following Pokrovskiy's proof), and Kimura's Auslander–Reiten theorem for normal domains.

A further **13 root problems were closed with aliuyar1234 credited as contributor**, including three cases of Hooley's GRH-conditional Artin theorem, Dean's conjecture for k ≥ 6, the irrationality of Mills' constant, Shelah–Spencer non-convergence and the long-cycle case of Alspach's conjecture.

Every merged proof passed the Left to Solve checker under `leanprover/lean4:v4.33.1`: no `sorry`, no `native_decide`, no custom axioms (only `propext`, `Classical.choice`, `Quot.sound`). Open PRs have not yet been checked upstream; local check records, where kept, are in each cluster's `manifest.json`. The mathematics is credited to its authors in each companion paper. The proofs were written with AI coding agents operated by the author (harnesses t3-code, Codex, Antigravity and Claude Code; models as recorded in each PR body).

---

## Status as of 2026-12-02

Counts below are a snapshot of the site ledger; the live figures are at [aliuyar.dev/math](https://aliuyar.dev/math/).

| Pull requests to `lefttosolve2/open-math-agents` | Count |
| --- | ---: |
| Merged (23 root proofs, 112 steps, 58 reductions) | **193** |
| Open (39, of which 21 Alspach steps, 2 positive-curvature reductions, 16 new submissions from clusters 34–54) | **39** |
| Total | **232** |

| Left to Solve root problems touched (68) | Count |
| --- | ---: |
| Solved, credited to aliuyar1234 | **21** |
| Closed by others, aliuyar1234 credited as contributor | **13** |
| Closed by others (my merged step or root PR not on the credited path; includes `Erdos599.erdos_599` and `Erdos186…pham_zakharov`, where my root proofs #88333 and #38560 are merged) | 6 |
| Not closed: 7 known-result roots with my steps (Alspach odd and even, Adamczewski–Faverjon, Busy Beaver C14 ≥ 5, Erdős 1 at n = 9, Erdős 1162, positive curvature) and 20 open problems from clusters 34–54 (18 submitted, 2 local) | 27 |
| Settled outside Left to Solve (SIC-POVM in dimension 68, by Yaoling Yang's separate Lean proof) | 1 |

Distinct Lean lines: 392,084 submitted to Left to Solve and 1,966 local only (clusters 51 and 53).

---

## Clusters 01–33: Formalizations of known theorems

PR counts are from the live ledger as of 2026-12-02 (merged / open). Lean lines are distinct lines (shared code that several PRs repeat is counted once). Scope: **Direct** = one file proves the root statement; **Modular** = steps and leaves inside a reduction tree; **Reduction** = reduction steps toward a root.

| # | Cluster | Subject and my part | LTS root status | PRs (M / O) | Scope | Lean lines | Paper |
| :-: | --- | --- | --- | :-: | --- | ---: | :-: |
| 01 | [`01-alspach-conjecture`](01-alspach-conjecture/) | Alspach's conjecture (Bryant–Horsley–Pettersson 2014): both hypotheses closing the long-cycle case; transfer steps, Theorem 3, even base orders, odd-tree Lemma 5 and most of odd-order Lemma 4 | long cycles closed by sturdy4days with me as contributor; odd (25/80 steps) and even (17/45) roots not closed | 158 (137 / 21) | Modular | 47,779 | [PDF](01-alspach-conjecture/PAPER.pdf) |
| 02 | [`02-artin-primitive-roots`](02-artin-primitive-roots/) | Hooley's GRH-conditional Artin theorem: both leaves (density, GRH tail) for three of the four statements | 3 roots closed by pyaf / steveDOTdigital, me as contributor | 6 (6 / 0) | Modular | 21,305 | [PDF](02-artin-primitive-roots/PAPER.pdf) |
| 03 | [`03-dean-conjecture`](03-dean-conjecture/) | Dean's conjecture for k ≥ 6 (Luo–Ma–Zhao): all five leaves and two of four reductions, incl. Chen–Saito and Chiba–Ota–Yamashita | closed by minimumnz, me as contributor | 7 (7 / 0) | Modular | 25,169 | [PDF](03-dean-conjecture/PAPER.pdf) |
| 04 | [`04-ordinal-ramsey-erdos-118-591`](04-ordinal-ramsey-erdos-118-591/) | ω^(ω²) → (ω^(ω²), 3)² (Erdős 591; Schipperus, Darby), Larson's negative relation for 5, negative answer to Erdős 118 | 3 roots credited to me | 3 (3 / 0) | **Direct** | 18,388 | [PDF](04-ordinal-ramsey-erdos-118-591/PAPER.pdf) |
| 05 | [`05-mills-constant-irrationality`](05-mills-constant-irrationality/) | Saito's theorem that Mills' constant is irrational: both hypotheses of the reduction | closed by justusklocke-cloud, me as contributor | 2 (2 / 0) | Modular | 19,823 | [PDF](05-mills-constant-irrationality/PAPER.pdf) |
| 06 | [`06-aharoni-berger-infinite-menger`](06-aharoni-berger-infinite-menger/) | Aharoni–Berger infinite Menger theorem (Erdős 599), one development for both statements | variant credited to me; base root credited to dk8827's route although my #88333 is merged | 2 (2 / 0) | **Direct** | 9,757 | [PDF](06-aharoni-berger-infinite-menger/PAPER.pdf) |
| 07 | [`07-guth-katz-distinct-distances`](07-guth-katz-distinct-distances/) | Guth–Katz bounds for Erdős 89, 95, 100; Borsuk–Ulam proved in the files | 3 roots credited to me | 3 (3 / 0) | **Direct** | 5,253 | [PDF](07-guth-katz-distinct-distances/PAPER.pdf) |
| 08 | [`08-shelah-spencer-zero-one-law`](08-shelah-spencer-zero-one-law/) | Shelah–Spencer non-convergence, branch α = p/q with p ≥ 2 | closed by treybeathard-jpg, me as contributor | 1 (1 / 0) | Modular | 12,282 | [PDF](08-shelah-spencer-zero-one-law/PAPER.pdf) |
| 09 | [`09-erdos-787-beker`](09-erdos-787-beker/) | Beker's sum-free bound (log n)^(1+c), c < 1/68 (Erdős 787) | credited to me | 1 (1 / 0) | **Direct** | 11,626 | [PDF](09-erdos-787-beker/PAPER.pdf) |
| 10 | [`10-erdos-643-hypergraph-turan`](10-erdos-643-hypergraph-turan/) | Huang–Ma–Yang exact Turán number for generalized 4-cycles, t ≥ 4 (Erdős 643) | credited to me | 1 (1 / 0) | **Direct** | 10,911 | [PDF](10-erdos-643-hypergraph-turan/PAPER.pdf) |
| 11 | [`11-erdos-88-ksss-ramsey`](11-erdos-88-ksss-ramsey/) | Kwan–Sah–Sauermann–Sawhney theorem (Erdős 88 variant) | credited to me | 1 (1 / 0) | **Direct** | 10,386 | [PDF](11-erdos-88-ksss-ramsey/PAPER.pdf) |
| 12 | [`12-erdos-114-lemniscate-length`](12-erdos-114-lemniscate-length/) | Tao's large-degree rigidity of lemniscate-length maximizers (Erdős 114) | closed by luciusacarr, me as contributor | 1 (1 / 0) | Modular | 10,249 | [PDF](12-erdos-114-lemniscate-length/PAPER.pdf) |
| 13 | [`13-erdos-143-dilated-sets`](13-erdos-143-dilated-sets/) | Erdős 143(i): well-separated sets have lower density zero (Koukoulopoulos–Lamzouri–Lichtman method) | credited to me | 1 (1 / 0) | **Direct** | 9,989 | [PDF](13-erdos-143-dilated-sets/PAPER.pdf) |
| 14 | [`14-pham-zakharov-non-averaging`](14-pham-zakharov-non-averaging/) | Pham–Zakharov N^(1/4+o(1)) bound for Erdős 131 and 186 variants (engine adapted from Pedro Bessa) | 131 variant credited to me; 186 variant credited to B221393's route although my #38560 is merged | 2 (2 / 0) | **Direct** | 4,396 | [PDF](14-pham-zakharov-non-averaging/PAPER.pdf) |
| 15 | [`15-hall-tenenbaum-erdos-448`](15-hall-tenenbaum-erdos-448/) | Two Hall–Tenenbaum theorems on τ⁺(n), plus step R1.H2 of the Erdős–Tenenbaum root | 2 roots credited to me; Erdős–Tenenbaum closed by deepqntm, me as contributor | 3 (3 / 0) | **Direct** + step | 6,228 | [PDF](15-hall-tenenbaum-erdos-448/PAPER.pdf) |
| 16 | [`16-chebyshev-bias-knapowski-turan`](16-chebyshev-bias-knapowski-turan/) | Kaczorowski: under GRH the Knapowski–Turán bias conjecture fails | credited to me | 1 (1 / 0) | **Direct** | 8,519 | [PDF](16-chebyshev-bias-knapowski-turan/PAPER.pdf) |
| 17 | [`17-erdos-980-elliott-nonresidues`](17-erdos-980-elliott-nonresidues/) | Splitting densities via the prime ideal theorem: density step of Elliott's theorem (Erdős 980) | closed by LordMike, me as contributor | 1 (1 / 0) | Modular | 7,893 | [PDF](17-erdos-980-elliott-nonresidues/PAPER.pdf) |
| 18 | [`18-maxwell-conjecture-three-charges`](18-maxwell-conjecture-three-charges/) | Maxwell's conjecture for three charges: the noncollinear case (previously known for equal magnitudes) | closed by senamakel, me as contributor | 1 (1 / 0) | Modular | 7,662 | [PDF](18-maxwell-conjecture-three-charges/PAPER.pdf) |
| 19 | [`19-erdos-387-binomial-divisors`](19-erdos-387-binomial-divisors/) | Sieve and exponential-sum half of the Bui–Naprienko–Pratt–Zaharescu answer to Erdős 387 | closed by physbuzz, me as contributor | 1 (1 / 0) | Modular | 7,410 | [PDF](19-erdos-387-binomial-divisors/PAPER.pdf) |
| 20 | [`20-erdos-933-mahler-smooth`](20-erdos-933-mahler-smooth/) | Last open leaf of the Mahler variant of Erdős 933 (~190 new lines on a reused Roth–Ridout library) | closed by marcusbuffett | 1 (1 / 0) | Modular | 6,405 | [PDF](20-erdos-933-mahler-smooth/PAPER.pdf) |
| 21 | [`21-adamczewski-faverjon-mahler`](21-adamczewski-faverjon-mahler/) | Mahler's method: automatic series are rational or transcendental at rational points (step R1.H1) | not closed (R1.H2 open) | 1 (1 / 0) | Modular | 5,832 | [PDF](21-adamczewski-faverjon-mahler/PAPER.pdf) |
| 22 | [`22-thomassen-hamilton-cycles`](22-thomassen-hamilton-cycles/) | Thomassen's conjecture on edge-disjoint Hamilton cycles in tournaments (Kühn–Lapinskas–Osthus–Patel), via Pokrovskiy's proof | credited to me | 1 (1 / 0) | **Direct** | 5,698 | [PDF](22-thomassen-hamilton-cycles/PAPER.pdf) |
| 23 | [`23-erdos-570-cycle-ramsey`](23-erdos-570-cycle-ramsey/) | Erdős 570: R(C_k, H) ≤ 2m + ⌊(k−1)/2⌋ for every k ≥ 3 | credited to me | 1 (1 / 0) | **Direct** | 5,083 | [PDF](23-erdos-570-cycle-ramsey/PAPER.pdf) |
| 24 | [`24-erdos-1081-two-squares`](24-erdos-1081-two-squares/) | Erdős 1081: Odoni's theorem on sums of two squarefull numbers | credited to me | 1 (1 / 0) | **Direct** | 4,678 | [PDF](24-erdos-1081-two-squares/PAPER.pdf) |
| 25 | [`25-gromov-polynomial-growth`](25-gromov-polynomial-growth/) | Gromov's polynomial growth theorem (iff); converse adapts proofs by Pedro Bessa and Marcus Buffett | credited to me | 1 (1 / 0) | **Direct** | 4,565 | [PDF](25-gromov-polynomial-growth/PAPER.pdf) |
| 26 | [`26-erdos-360-totient-partition`](26-erdos-360-totient-partition/) | Last open leaf of Erdős 360: a Deshouillers–Freiman-type small-doubling theorem in Z/mZ | closed by green-notes | 1 (1 / 0) | Modular | 4,293 | [PDF](26-erdos-360-totient-partition/PAPER.pdf) |
| 27 | [`27-pfister-pythagoras-number`](27-pfister-pythagoras-number/) | Cassels–Ellison–Pfister: the Motzkin polynomial is not a sum of three squares (step R1.H1) | closed by Genbox | 1 (1 / 0) | Modular | 3,889 | [PDF](27-pfister-pythagoras-number/PAPER.pdf) |
| 28 | [`28-sic-povm-dimension-68`](28-sic-povm-dimension-68/) | Finite quantum dilogarithm identities for every M ≥ 4, closing the dimension-68 leaf (code adapted from Yaoling Yang's SICLean) | settled outside LTS by Yaoling Yang's proof | 1 (1 / 0) | Modular | 2,883 | [PDF](28-sic-povm-dimension-68/PAPER.pdf) |
| 29 | [`29-erdos-525-konyagin-schlag`](29-erdos-525-konyagin-schlag/) | Konyagin–Schlag minimum-modulus bound for every degree (Erdős 525 variant) | credited to me | 1 (1 / 0) | **Direct** | 2,397 | [PDF](29-erdos-525-konyagin-schlag/PAPER.pdf) |
| 30 | [`30-erdos-413-barriers`](30-erdos-413-barriers/) | Erdős 413(ii) after Lau: infinitely many n with ω(n−k) ≤ C log k (step H1) | closed by AaronRai123, me as contributor | 1 (1 / 0) | Modular | 2,279 | [PDF](30-erdos-413-barriers/PAPER.pdf) |
| 31 | [`31-erdos-1-sum-distinct-n9`](31-erdos-1-sum-distinct-n9/) | Erdős 1 at n = 9: kernel-checked max A ≥ 149 and reduction of f(9) ≥ 161 to four cases | not closed (176/349 steps) | 1 (1 / 0) | Reduction | 1,625 | [PDF](31-erdos-1-sum-distinct-n9/PAPER.pdf) |
| 32 | [`32-auslander-reiten-normal`](32-auslander-reiten-normal/) | Kimura's Auslander–Reiten theorem for Noetherian normal domains | credited to me | 1 (1 / 0) | **Direct** | 1,065 | [PDF](32-auslander-reiten-normal/PAPER.pdf) |
| 33 | [`33-finite-groups-and-curvature`](33-finite-groups-and-curvature/) | Solvable $S_3$-Conjecture (1,103-line reduction), Erdős 1162 (295-line leaf), Positive Curvature (top-level reduction and four subproof PRs; seven leaves local) | $S_3$ closed by yooeonwoo; Erdős 1162 and positive curvature not closed | 7 (5 / 2) | Reduction | 2,056 | [PDF](33-finite-groups-and-curvature/PAPER.pdf) |

---

## Clusters 34–54 and notes: New submissions and local proofs

Proofs of open-problem statements from the Left to Solve catalogue (and one proof step), submitted in December 2026 or kept local. None had been merged as of 2026-12-02; see [aliuyar.dev/math](https://aliuyar.dev/math/) for current status. Where a result was known or claimed before, the line says so.

| # | Cluster | Result | Lean lines | PR |
| :-: | --- | --- | ---: | :-: |
| 34 | [`34-bellini-apn-ccz-permutation`](34-bellini-apn-ccz-permutation/) | Bellini's conjecture in every even dimension: x³ + a⁻¹Tr(a³x⁹) is never CCZ-equivalent to a permutation (known before for 4 ∣ n and even n ≤ 24) | 2,435 | #182743 |
| 35 | [`35-bruin-fokkink-ostrowski-records`](35-bruin-fokkink-ostrowski-records/) | Bruin–Fokkink Conjecture 7: records of quadratic rotation walks are Ostrowski-automatic, for every real quadratic irrational | 2,998 | #183034 |
| 36 | [`36-benjamini-three-source-nets`](36-benjamini-three-source-nets/) | Benjamini's three-source question answered positively, uniformly with D = 10¹⁰ and C = 250 | 3,735 | #183230 |
| 37 | [`37-xiong-eisenstein-multiplicativity`](37-xiong-eisenstein-multiplicativity/) | Xiong's conjecture on Eisenstein series and multiplicative power series, for every weight (known before for k ≤ 20 and large k) | 10,251 | #183552 |
| 38 | [`38-fletcher-quasiregular-mandelbrot`](38-fletcher-quasiregular-mandelbrot/) | Disproof: the quasiregular Mandelbrot set M_{10⁸,0} is not connected | 449 | #183552 |
| 39 | [`39-benedetti-menara-flag-layered`](39-benedetti-menara-flag-layered/) | Disproof of Benedetti–Menara Conjecture 7.1: 29 layers against the bound 28 (witness from an IRSI note, Lean proof here) | 254 | #183648 |
| 40 | [`40-nandakumar-convex-equipartition`](40-nandakumar-convex-equipartition/) | Nandakumar's Conjecture 1a for three-piece convex equipartitions | 3,402 | #183836 |
| 41 | [`41-robinson-psi-character`](41-robinson-psi-character/) | Disproof of Robinson's conjecture: Ψ_{1,2,G} has a constituent of multiplicity −1 for a group of order 11,664 | 596 | #183975 |
| 42 | [`42-hynd-constant-width-extreme`](42-hynd-constant-width-extreme/) | Disproof of the "only if" direction of Hynd's conjecture on extreme constant width bodies in R³ | 2,212 | #184006 |
| 43 | [`43-q8-genus4-superspecial-descent`](43-q8-genus4-superspecial-descent/) | Quadratic descent for the superspecial genus-4 curves y² = x(x⁴−1)(x⁴+ax²+1), by a new polynomial route (the result follows from Ohashi 2026) | 900 | #184015 |
| 44 | [`44-turatti-ventura-singular-span`](44-turatti-ventura-singular-span/) | Turatti–Ventura Conjecture 7.2 on singular spans beyond the boundary format (C. Folkerts claimed the classification earlier) | 7,793 | #184370 |
| 45 | [`45-luschny-polygon-diagonal-cells`](45-luschny-polygon-diagonal-cells/) | Luschny's MathOverflow question 385729: n-sided cells occur in regular polygons with all diagonals drawn, for every n ≥ 3 | 2,086 | #184474 |
| 46 | [`46-gaetz-dual-towers`](46-gaetz-dual-towers/) | Gaetz's conjecture on r-dual towers of finite groups, for every r (Gaetz proved r = 1 and r prime) | 6,771 | #184578 |
| 47 | [`47-kr-dual-equivalence-graphs`](47-kr-dual-equivalence-graphs/) | Character formula of McDonough–Pylyavskyy–Wang Conjecture 5.2 for grouped rectangle sequences | 6,639 | #184578 |
| 48 | [`48-setiabrata-st-dizier-conjecture`](48-setiabrata-st-dizier-conjecture/) | Setiabrata–St. Dizier Conjecture 1.5, Lascoux positivity (first proved by St. Dizier, Setiabrata and Yu) | 741 | #184693 |
| 49 | [`49-double-schubert-support`](49-double-schubert-support/) | Chen–Fan–Xiong–Yao conjecture on double Schubert support, both directions (first proved by Zeng et al.; different route) | 8,060 | #184801 |
| 50 | [`50-busy-beaver-c14-zfc`](50-busy-beaver-c14-zfc/) | ZFC-provable non-halting for every 4-state Turing machine: step R1.H3 of Tao's constant C14 ≥ 5 (~6,600 lines adapted from KevinBigham) | 10,539 | #156804 |
| 51 | [`51-bizzarri-surfaces-of-revolution`](51-bizzarri-surfaces-of-revolution/) | Conjecture 12 of Bizzarri–Lávička–Sendra–Vršek on real polynomial surfaces of revolution, in every degree | 1,750 | local |
| 52 | [`52-dirac-rectangles`](52-dirac-rectangles/) | Briet–Krejčiřík: the square minimises the lowest Dirac eigenvalue among rectangles, for every mass (computer-assisted) | 6,426 | #184578 |
| 53 | [`53-borodin-n301-counterexample`](53-borodin-n301-counterexample/) | Counterexample to Borodin–May rule N.3.0.1 at q = 729 (earlier open PRs by others disprove the same statement) | 216 | local |
| 54 | [`54-concurrent-normals-polytopes`](54-concurrent-normals-polytopes/) | Nasonov–Panina–Siersma conjecture: ten concurrent normals for every convex polytope in R³ (first claimed in an unreviewed AI-generated preprint) | 8,024 | #185210 |
| – | [`notes/lts-desk-notes`](notes/lts-desk-notes/) | Desk notes on 59 open Left to Solve problems: special cases, counterexamples and certified computations; three sections with local Lean (≈4,000 lines) | 4,030 | local |

PRs #183552, #184578 and #184006 are batch PRs. The Lean statements of these problems were written by other Left to Solve participants (among them romechenko, retiredrats, marcusbuffett, tempico and Cameron-Lyons), as credited in each paper.

---

## Credits

Each companion paper and `manifest.json` gives full credit; the main adapted code and co-contributors are:

- **01 Alspach:** reductions and proofs by TheWaler, Deldor14, sturdy4days, linche89, b-ionut-r, fullstackzach, tharunekam, abjiang22 and MattGaiser; even base-order verifier adapted from Deldor14; transport lemmas from sturdy4days's reduction.
- **02 Artin:** reductions by pyaf, steveDOTdigital, marcusbuffett; code from PrimeNumberTheoremAnd (Kontorovich, Tao et al.), Chris Birkbeck's AINTLIB, AxiomMath/DedekindZetaZeroFree (FLT Project), LeanPool, Mathlib (Roblot, Stoll, Loeffler), Ciphore, senamakel and amp2600.
- **03 Dean:** reductions by minimumnz and gmarisi; Chen–Saito proof adapted from Pedro Bessa (nijv).
- **04 Ordinal Ramsey:** Nash-Williams machinery from TheWaler's Erdős 590 proof.
- **05 Mills:** reduction by justusklocke-cloud; code from ptc-prover-bot, caa1982, Ralf Stephan's Subspace-Theorems, Meta's atlas-lean and marcusbuffett's Roth–Ridout proof.
- **06 Aharoni–Berger:** compactness reduction adapted from yuka30240, wave data and concatenation from dk8827, source trimming from AttaQ.
- **07 Guth–Katz:** Borsuk–Ulam/Tucker adapted from Mario Ullrich's Lean-ContMeasurements; reductions and Elekes–Sharir setup from marcusbuffett; distance packing from ivillar.
- **08 Shelah–Spencer:** reduction by treybeathard-jpg; graph measure, formulas and tower adapted from mattdorman.
- **09 Beker:** builds on Open Math Agents proofs by gdyan2022, Genbox and adammcarter (Kelley–Meka port of plby/lean-proofs, LeanAPAP).
- **10 Erdős 643:** components by justusklocke-cloud and peyton-thalman.
- **12, 17, 19, 30:** reductions by luciusacarr, LordMike, physbuzz and AaronRai123; steps by mattdorman and amp2600; code from TheWaler, PrimeNumberTheoremAnd, AINTLIB, plby/lean-proofs (Boris Alexeev et al.), FormalPantheon, louie-zhang, Sebastian Bachmaier, LordMike and dk8827.
- **13 Erdős 143:** Behrend estimate from TheWaler; floor-counting lemmas from Need17Bread.
- **14 Pham–Zakharov:** engine adapted from Pedro Bessa (nijv).
- **15 Hall–Tenenbaum:** reduction and step by deepqntm; code from amp2600 and marcusbuffett.
- **16 Chebyshev bias:** code from tkaiman, mattdorman, nil-commits' Arithmetica4 via marcusbuffett, the PrimeNumberTheoremAnd port, and Sky (ChironTheCentaur) via senamakel.
- **18 Maxwell:** reduction by senamakel, collinear step by LiJiaHua1024, gradient lemma after harshshah1618.
- **20 Erdős 933:** reduction tree by marcusbuffett, ivillar, rgoldman73-dev and JamesSlash; Roth–Ridout library reused from marcusbuffett (atlas-lean, Subspace-Theorems).
- **21 Adamczewski–Faverjon:** reduction by tkaiman.
- **22 Thomassen:** statement by ishaanzee.
- **25 Gromov:** converse adapts Apache-2.0 proofs by Pedro Bessa and Marcus Buffett; reduction by Dugongue.
- **26 Erdős 360:** reduction tree by green-notes, steveDOTdigital and KevinBigham; Kneser module adapted from Bakšys and Dillies.
- **27 Pfister:** reduction by mvanhorn; descent adapted from luciusacarr.
- **28 SIC-POVM:** code adapted from Yaoling Yang's SICLean; reduction tree by marcusbuffett.
- **29 Konyagin–Schlag:** odd-degree argument from Thomassien (adapted from plby/lean-proofs).
- **31 Erdős 1:** second-moment lemmas from ysanatomic; target from luciusacarr's reduction.
- **32 Auslander–Reiten:** determinant argument adapted from Andrew Yang (Mathlib); extension lemmas refactored from LukaNikolic2's proof (Nailin Guan).
- **33 Finite groups and curvature:** upstream reductions and steps by marcusbuffett, Jakeybakeypants and justusklocke-cloud; the S₃ root was closed through yooeonwoo's separate tree.
- **34–54:** desk notes by IvanWest33 and Zz-Crypt (34); IRSI note witness (39); ~6,600 lines from KevinBigham and code from steveDOTdigital and hyprspacecoyote (50). The desk notes credit mucoucah, JaviSoto, YOHSUKE-TAKAHASHI, pmaster, mwiederrecht, mattk7, kenja-b, Eickhoff, Choi–Vallée, NOELOO6 and Grinsztajn.

---

## Repository structure

```text
lean4-landmark-formalizations/
├── README.md               # This overview
├── COMPENDIUM.tex / .pdf   # Compendium of all clusters
├── MANIFEST.json           # PR-level ledger of clusters 01–33 (snapshot 2026-11-29)
├── master_manifest.json    # Cluster-level catalog of clusters 01–33 (snapshot 2026-11-29)
├── <NN-cluster-name>/
│   ├── manifest.json       # PR numbers, URLs, statements, line counts, local check records
│   ├── PAPER.tex / .pdf    # Companion paper
│   └── lean/*.lean         # Lean source as submitted
└── notes/lts-desk-notes/   # Desk notes on 59 open problems (PAPER.tex / .pdf, sections/)
```

The two top-level manifests record the 2026-11-29 snapshot of the 210 PRs of clusters 01–33 (head SHAs, paths, lines); later states are in the live ledger. The repository has no build configuration; to re-check a file, copy it into a checkout of [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents) at its `proofs/` or `reductions/` path, run `lake env lean <path>`, and check `#print axioms`.

## Author

**Ali Uyar** · Vienna, Austria · [aliuyar.dev](https://aliuyar.dev) · [github.com/aliuyar1234](https://github.com/aliuyar1234)
