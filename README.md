# Confirmation Probabilities and Mining Incentives in Nakamoto Consensus

[![Verification](https://github.com/ivan-fr/nakamoto-whitepaper-2-lean4/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ivan-fr/nakamoto-whitepaper-2-lean4/actions/workflows/ci.yml)

Ivan Bešević · [ORCID](https://orcid.org/0009-0004-4124-1465) · [Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [MIT](LICENSE)

This repository studies the confirmation calculations in Section 11 and the mining incentives in Section 6 of the Bitcoin whitepaper. The paper separates mathematical arguments from Lean proofs and numerical checks.

## Results and scope

| Question | Result | Verification |
|---|---|---|
| Zero delay | At the published confirmation counts, 8 of 8 rows exceed 0.001 if catching up suffices. With strict overtaking and no pre-mine, 5 of 8 exceed it. | Lean checks the rational comparisons and all 48 threshold pairs at z and z−1. Python and Julia also evaluate the Poisson approximation. |
| Bounded delay | 240 sufficient confirmation counts across 40 regimes of a jumper renewal model | The paper derives an upper bound. Python intervals and Julia balls check the bound at each count and its predecessor. These are thresholds for the bound. |
| Mining at (α, γ) = (1/4, 1/2) | The optimal settled revenue ratio is 1/4. | Lean proves all state inequalities, the finite policy bound and honest attainment. Lean also proves sharpness for sequences of settled trees with eventually positive expected work. |
| Mining at (1/3, 0) | A 73-node strategy earns 33412881968742139 / 100068742903403259, approximately 0.333899. | Lean checks actions, transitions, stationarity and exact revenue. Both external verifiers also check strong connectivity. The policy class extends SM1. |
| 17 revenue intervals | The gaps vanish at (1/4, 1/2) and (8/25, 0). | Exact policy and dual witnesses are checked in both languages. The general extension to the infinite tail is proved in the paper. |
| Six two-pool games | At (1/4, 1/4, 1/2) both joint honesty and joint withholding are pure equilibria. | Both verifiers reconstruct the joint 39-state chain. Joint play caps each lead at five blocks. Unilateral SM1 uses the uncapped formula. |

### Accounting assumptions

**6A.** If the expected fraction of orphaned honest work credited conditional on each history and outcome is at least 1−p_c, the model gives an upper bound of α / (1−p_c(1−α)). Ideal credit gives α. The window length alone cannot establish the credit assumption. Epoch boundaries, noncanonical parents, limited capacity and optional inclusion can all prevent credit. The examples in the archive take p_c as an input.

**Epoch boundary counterexample.** In the unit-work model, a miner can withhold the last block of an epoch for one discovery, then publish both private blocks or match a competing block. The displaced sibling cannot receive same-epoch credit. For epoch size m ≥ 2 the excess expected revenue share at cycle boundaries is

$$\frac{\alpha(1-\alpha)(2\alpha+(1-\alpha)\gamma-1)}{m}.$$

At α = 0.49, γ = 1 and m = 2016, this adds about 0.00607 percentage points. [Accounting.lean](lean/Nakamoto2/Accounting.lean) checks the height obstruction, payoff tree, strict long-run counterexample at γ = 1 and conditional work bound. This calculation assumes a fixed unit of work across epochs. It does not estimate Bitcoin profits under actual difficulty adjustments.

**6B.** The comparison of extension and undercutting assumes a fork-win probability at most w, positive expected mempool fees, 0 < ε < φ/(1+φ) and φ ≤ 1−w. Lean checks the algebraic variance identity given the stationary recursions. The calculation assumes independent, identically distributed fees with positive finite variance. Protocol deployment and network behaviour lie outside these models.

## Reproduce the checks

Run from the repository root with elan, Python 3.12, Julia 1.13.4 and Tectonic. The Lean project has no external library dependencies. The [axiom audit](lean/CheckAxioms.lean) covers 44 declarations and the [workflow](.github/workflows/ci.yml) checks their names and axiom lists.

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

## Reading the witnesses

- [Global.lean](lean/Nakamoto2/Global.lean) uses units of 1/24 of a block. Policy leaves settle the public branch. Each decision can depend on the full history and can mix subtrees with rational probabilities. [Main.lean](lean/Nakamoto2/Main.lean) combines the principal checks.
- [Revenue intervals](data/section6_bellman_sandwiches.json) store exact rational strings. Each policy row contains private length, public length, fork tag (0, 1, 2 for irrelevant, relevant, active), action (A, O, W, M for adopt, override, wait, match), and invariant weight. A step includes the next mining event. Only positive-probability edges count toward reachability. The weight at (1,0,0) is one.
- The core index is `3*((M+1)*a+h)+f` with zero-based indexing. The offset and upper endpoint determine the exterior potential in the paper. For γ = 1 the linear potential replaces the table. The Lean proof uses a separate radius-six core.
- [Two-pool games](data/section6_two_miner_nash.json) list weights in lexicographic order on pairs of leads 0 through 5, followed by ties involving pool one, pool two and both pools. The initial weight is one. The verifiers recompute payoffs before testing deviations.
- The [Python](verifiers/witness.py) and [Julia](verifiers/witness.jl) implementations share the same data. The [manifest](data/SHA256SUMS) checks file integrity. Mathematical validity is checked separately.

## Acknowledgments

Research assistance, formalization support and verification engineering by Google Gemini Neon.
