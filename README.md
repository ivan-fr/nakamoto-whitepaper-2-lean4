# Confirmation Probabilities and Mining Incentives in Nakamoto Consensus

[![Verification](https://github.com/ivan-fr/nakamoto-whitepaper-2-lean4/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ivan-fr/nakamoto-whitepaper-2-lean4/actions/workflows/ci.yml)

Ivan Bešević · [ORCID](https://orcid.org/0009-0004-4124-4165) · [Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [MIT](LICENSE)

This repository studies the confirmation calculations in Section 11 and the mining incentives in Section 6 of the Bitcoin whitepaper. The paper and codebase keep a strict boundary between pure-kernel Lean 4 proofs (85 audited theorems, zero Mathlib, zero external dependencies), exact rational witness checks, interval/ball evaluations, and analytic probability arguments.

## Results and scope

| Question | Result | Verification |
|---|---|---|
| Zero delay (Sec. 11) | At the published confirmation counts, 8 of 8 rows exceed 0.001 if catching up suffices (`NB_tie`), and 5 of 8 exceed it under strict overtaking (`Rosenfeld`). All 48 confirmation counts at ε ∈ {10⁻³, 10⁻⁶, 10⁻⁹} are unique global minima over all z ∈ ℕ. | Lean 4 proves the exact O(z) central-binomial & Rosenfeld identities, strict anti-monotonicity, global minimality over all z ∈ ℕ (`Section11Theory.lean`), and an axiom-free 8/8 Poisson underestimation bound over any function satisfying the exponential axioms. Python and Julia independently cross-check in interval and ball arithmetic. |
| Bounded delay (Sec. 11) | 240 sufficient confirmation counts across 40 regimes of a jumper-renewal model with exact zero-overshoot factor C*(q, δ) collapsing identically at δ = 0. | Lean 4 proves the exact quadratic drift threshold, zero-delay collapse, and Cramér–Lundberg / Chernoff brackets across all 40 regimes (`Section11Delay.lean`). The continuous-time optional stopping bound is proved in the paper; Python (80-digit `mpmath.iv`) and Julia (256-bit FLINT-Arb) certify all 240 confirmation counts. |
| 17 infinite-state revenue intervals (Sec. 6) | Exact zero-gap honest optimality at 4 of 17 regimes: (1/4, 1/2), (1/6, 3/4) (core M = 4), (3/10, 1/4) (core M = 6), and (8/25, 0) (core M = 14); universal ρ*(α, 1) ≤ α/(1−α) for all α ∈ (0, 1/2). | Lean 4 proves the general infinite-state Bellman extension theorem (`GlobalParam.lean`) and certifies **all 17/17 upper bounds** over all settled policy trees (`Global.lean`, `GlobalCerts.lean`). Python and Julia verify both lower-bound Markov witnesses and upper-bound duals. |
| γ = 0 selfish-mining threshold | Machine-checked localization α*(0) ∈ [0.32939, 0.33000) (width 6.1 × 10⁻⁴); at (1/3, 0), a 73-node strategy earns 33412881968742139 / 100068742903403259 ≈ 0.333899. | Lean 4 proves global honest optimality at (32939/100000, 0) (`GlobalCerts.lean`), a 150-state strongly connected stationary witness earning ≈ 0.33003535 > 0.33 at (33/100, 0), and two-way BFS strong connectivity of the 73-state (1/3, 0) witness (`MarkovStrong.lean`). |
| Six two-pool games | At (1/4, 1/4, 1/2), both (H, H) and (SM1, SM1) coexist as pure Nash equilibria. | Lean 4 proves the universal Eyal–Sirer SM1 threshold and verifies all 6/6 39-state joint Markov chains (positivity, stationarity, two-way BFS strong connectivity, payoffs, and all Nash flags) with **zero axioms** (`TwoMinerNash.lean`). Python and Julia independently cross-verify. |

### Accounting assumptions

**6A.** If the expected fraction of orphaned honest work credited conditional on each history and outcome is at least 1−p_c, the model gives an upper bound of α / (1−p_c(1−α)); ideal credit (p_c = 0) gives sharp optimal rate α. [MarkovStrong.lean](lean/Nakamoto2/MarkovStrong.lean) proves full infinite-state policy-tree optimality for both p_c = 0 and arbitrary p_c ∈ [0, 1), and certifies all 3 archived 6A examples. The window length alone cannot establish the credit assumption: epoch boundaries, noncanonical parents, limited capacity, and optional inclusion can all prevent credit.

**Epoch boundary counterexample.** In the unit-work model, a miner can withhold the last block of an epoch for one discovery, then publish both private blocks or match a competing block. The displaced sibling cannot receive same-epoch credit. For epoch size m ≥ 2 the excess expected revenue share at cycle boundaries is

$$\frac{\alpha(1-\alpha)(2\alpha+(1-\alpha)\gamma-1)}{m}.$$

At α = 0.49, γ = 1 and m = 2016, this adds about 0.00607 percentage points. [Accounting.lean](lean/Nakamoto2/Accounting.lean) checks the height obstruction, payoff tree, strict long-run counterexample at γ = 1 and conditional work bound. This calculation assumes a fixed unit of work across epochs and does not estimate Bitcoin profits under actual difficulty adjustments.

**6B.** The comparison of extension and undercutting assumes a fork-win probability at most w, positive expected mempool fees, 0 < ε < φ/(1+φ) and φ ≤ 1−w. Lean proves the algebraic variance identity given the stationary recursions ([Accounting.lean](lean/Nakamoto2/Accounting.lean)), universal strict variance reduction 0 < ε² + φ(1−ε)²/(2−φ) < 1 across the entire regime, and exact certification of all 3 archived parameterizations ([MarkovStrong.lean](lean/Nakamoto2/MarkovStrong.lean)). The calculation assumes independent, identically distributed fees with positive finite variance. Protocol deployment and network behaviour lie outside these models.

## Reproduce the checks

Run from the repository root with elan, Python 3.12, Julia 1.13.4 and Tectonic. The Lean project has no external library dependencies. The [axiom audit](lean/CheckAxioms.lean) covers **85 declarations** across 13 Lean files and the [workflow](.github/workflows/ci.yml) checks their names, zero forbidden constructs, and axiom lists.

```sh
(cd lean && lake build && lake env lean CheckAxioms.lean)
python3 -m pip install -r verifiers/requirements.txt
python3 verifiers/verify_nakamoto_python.py
julia --project=verifiers -e 'using Pkg; Pkg.instantiate()'
julia --project=verifiers verifiers/verify_nakamoto_arb.jl data
python3 verifiers/test_mutations.py
tectonic -X compile paper/main.tex
```

The mutation tests copy the data to a temporary directory, change one certificate at a time and recompute SHA-256. Each verifier must reject contradictory revenue bounds, impossible joint payoffs, a broken core potential and an illegal action. The checks require Python assertions enabled.

## Reading the witnesses and Lean modules

- [Section11Exact.lean](lean/Nakamoto2/Section11Exact.lean), [Section11Theory.lean](lean/Nakamoto2/Section11Theory.lean), and [Section11Delay.lean](lean/Nakamoto2/Section11Delay.lean) formalize the Section 11 exact zero-delay identities, global minimality of all 48 confirmation thresholds, axiom-free 8/8 Poisson underestimation, quadratic bounded-delay drift threshold, zero-delay collapse, and all 40 Cramér–Lundberg / Chernoff regime brackets.
- [Global.lean](lean/Nakamoto2/Global.lean), [GlobalParam.lean](lean/Nakamoto2/GlobalParam.lean), and [GlobalCerts.lean](lean/Nakamoto2/GlobalCerts.lean) formalize the parametric infinite-state policy-tree MDP, universal γ = 1 optimality, the general infinite-state Bellman extension theorem, and all 17/17 Table 3 upper bounds plus the sharp (32939/100000, 0) honest-optimality dual.
- [MarkovStrong.lean](lean/Nakamoto2/MarkovStrong.lean), [TwoMinerNash.lean](lean/Nakamoto2/TwoMinerNash.lean), [Section6Bellman.lean](lean/Nakamoto2/Section6Bellman.lean), and [Accounting.lean](lean/Nakamoto2/Accounting.lean) formalize two-way BFS strong connectivity of the 73-state (1/3, 0) and 150-state (33/100, 0) witnesses, the γ = 0 threshold localization α*(0) ∈ [0.32939, 0.33000), the universal SM1 threshold and all 6/6 two-miner games, infinite-state Upgrade 6A optimality, the epoch-boundary counterexample, and Upgrade 6B anti-undercutting and strict variance reduction.
- [Revenue intervals](data/section6_bellman_sandwiches.json) store exact rational strings. Each policy row contains private length, public length, fork tag (0, 1, 2 for irrelevant, relevant, active), action (A, O, W, M for adopt, override, wait, match), and invariant weight. The core index is `3*((M+1)*a+h)+f` with zero-based indexing.
- [Two-pool games](data/section6_two_miner_nash.json) list weights in lexicographic order on pairs of leads 0 through 5, followed by ties involving pool one, pool two and both pools.
- The [Python](verifiers/witness.py) and [Julia](verifiers/witness.jl) implementations share the same data. The [manifest](data/SHA256SUMS) checks file integrity.

## Acknowledgments

Research assistance, formalization support and verification engineering by Google Gemini Neon.
