# Hardening Nakamoto Consensus (Nakamoto 2.0): Lean 4.36.0 Formalization & Three-Stack Verification Suite

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))
**Preprint:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex))
**License:** MIT

A complete, self-contained, machine-checked hardening of **Sections 6 and 11** of Satoshi Nakamoto's 2008 Bitcoin whitepaper, verified across **three independent zero-search stacks**:

1. **Stack 1 — Pure-Kernel Lean 4.36.0** (`lean/Nakamoto2/`): Zero Mathlib, zero external dependencies, zero `sorry`, zero `admit`, zero `native_decide`, and **28 axiom-audited theorems** strictly within `{propext, Classical.choice, Quot.sound}`.
2. **Stack 2 — Python 3 Exact `Fraction` + 80-Digit Outward-Rounded `mpmath.iv`** (`verifiers/verify_nakamoto_python.py`).
3. **Stack 3 — Julia 1.11 Exact `Rational{BigInt}` + 256-Bit FLINT-Arb `Arblib.jl`** (`verifiers/verify_nakamoto_arb.jl`).

---

## Headline Results

### 1. Exact Zero-Delay Audit of Section 11 (Satoshi's Page-8 Table)
- Under **Convention A (`NB_tie`, Grunspan–Pérez-Marco Eq. 1)** matching Satoshi's $(q/p)^{z-k}$ catch-up exponent, Satoshi's Poisson approximation strictly underestimates double-spending risk on **all 8/8 rows** ($q = 0.10, \dots, 0.45$), and **all 8/8 rows violate $P < 0.001$**.
- Under **Convention B (`Rosenfeld 2014`, strict overtaking $a \ge h+1$, 0-block pre-mine)**, rows $q \in \{0.10, 0.15, 0.20\}$ pass $P < 0.001$, while **5/8 rows ($q \ge 0.25$) still violate $P < 0.001$**.
- Exact minimal confirmations $z^*$ are certified for $\varepsilon \in \{10^{-3}, 10^{-6}, 10^{-9}\}$ across all 8 rows in both conventions (`data/section11_zero_delay_audit.json`).

### 2. Non-Asymptotic Bounded-Delay Security ($\Delta > 0$)
- Under the jumper-renewal model $X_i = \Delta + E_i$ with dimensionless delay $\delta = \lambda\Delta \ge 0$, negative adversarial drift holds if and only if
  $$\delta q^2 - (2 + \delta) q + 1 > 0 \iff q < q_{\max}(\delta) = \frac{2}{2 + \delta + \sqrt{4 + \delta^2}}.$$
- We prove a non-asymptotic continuous-time zero-overshoot optional-stopping bound with prefactor $C^*(q, \delta) = \frac{1 - q e^{\theta^*}}{1 - q}$ that collapses identically to exact zero-delay probabilities at $\delta = 0$.
- All **40 $(\delta, q)$ regimes** ($\delta \in \{0, 1/60, 0.05, 0.10, 0.20\}$) and all **240 confirmation counts** ($\varepsilon \in \{10^{-3}, 10^{-6}, 10^{-9}\}$, tie & strict) are rigorously certified in 80-digit `mpmath.iv` and 256-bit FLINT-Arb (`data/section11_bounded_delay_table.json`).

### 3. Section 6 Infinite-State Rational Bellman Proofs & 2-Miner Equilibria
- **Exact Infinite-State Bellman Dual at $(\alpha, \gamma) = (1/4, 1/2)$:** Pure-kernel Lean 4 proof of $\rho^*(1/4, 1/2) = 1/4$ over all infinitely many states $(a, h, f) \in \mathbb{N}^2 \times \{I, R, A\}$ via an explicit finite core ($M=6$), shifted upper affine plane $U(a,h) = \frac{9a-3h-3}{8}$, and superharmonic lower tail $V_{\mathrm{tail}}(a,h) = -\frac{h}{4} + (h+1)3^{-(h-a+1)}$.
- **Universal $\gamma = 1$ Upper Bound:** One-line closed-form Lean 4 proof of $\rho^*(\alpha, 1) \le \frac{\alpha}{1-\alpha}$ for all $\alpha \in (0, 1/2)$.
- **Formal Rational Refutation of Eyal–Sirer's $1/3$ Bound at $\gamma = 0$:** Explicit 73-state stationary stubborn-mining Markov chain verified in Lean 4 achieving
  $$\rho(\pi_{73}) = \frac{33{,}412{,}881{,}968{,}742{,}139}{100{,}068{,}742{,}903{,}403{,}259} \approx 0.333899287623 > \frac{1}{3}.$$
- **17 Certified Sandwiches & 6 Two-Miner Nash Games:** Archived in `data/section6_bellman_sandwiches.json` (including exact `gap = 0` at $(1/4, 1/2)$ and $(8/25, 0)$) and `data/section6_two_miner_nash.json`.

### 4. Nakamoto 2.0 Protocol Upgrades (6A & 6B)
- **Upgrade 6A (Stale-Inclusive Total-Work DAA):** Counting uniquely referenced, same-epoch 80-byte stale headers in the DAA work denominator (with zero uncle reward and per-block header cap) yields the universal linear Bellman potential $V(a,h) = (1-\alpha)a - \alpha h$ and finite-horizon supermartingale telescoping proof (`bellman_telescoping_verification`), raising the ideal threshold to $\alpha^*_{\mathrm{6A}} = 1/2$ for **all** $\gamma \in [0, 1]$ while proving exact finite-window censorship & manipulation resistance $\rho^*_{\mathrm{6A}}(\alpha, \gamma; p_c) \le \frac{\alpha}{1 - p_c(1-\alpha)}$ (revenue distortion $< 2.7 \times 10^{-32}$ at $\alpha = 0.49, L = 100$ and $< 7.0 \times 10^{-626}$ at $L = 2{,}016$, with both silent private-block discard and fake-stale manufacturing strictly unprofitable).
- **Upgrade 6B (Delayed Smoothed Fee Reservoir with Direct Inclusion Tip $(\phi, \epsilon)$):** Whenever $\epsilon > 0$, $\epsilon < \frac{\phi}{1+\phi}$, and $\phi \le 1 - w$, proves strict inclusion incentive, strict petty-compliant anti-bribery, unconditional anti-undercutting for all $(S_0, F, x, E)$, zero fee burning, and exact stationary reward-variance ratio $\epsilon^2 + \frac{\phi(1-\epsilon)^2}{2-\phi}$ ($20\times$–$200\times$ reduction across certified configs in `data/section6_hardened_upgrades.json`).

---

## Repository Structure

```text
├── .github/workflows/ci.yml              # 4-job CI: Lean 4.36 + Python + Julia Arb + Tectonic PDF
├── data/
│   ├── SHA256SUMS                        # Cryptographic manifest of all 5 witness JSON files
│   ├── section11_zero_delay_audit.json
│   ├── section11_bounded_delay_table.json
│   ├── section6_bellman_sandwiches.json
│   ├── section6_two_miner_nash.json
│   └── section6_hardened_upgrades.json
├── lean/
│   ├── lean-toolchain                    # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                     # Zero external dependencies
│   ├── Nakamoto2.lean
│   ├── CheckAxioms.lean                  # Strict axiom audit across all 28 theorems
│   └── Nakamoto2/
│       ├── Section11Exact.lean           # Exact Section 11 audit & bounded-delay algebra
│       ├── Section6Bellman.lean          # Upgrades 6A/6B, 6C dual, 6D 73-state witness, 6E gamma=1
│       └── Main.lean                     # Master certificate bundle
├── verifiers/
│   ├── verify_nakamoto_python.py         # Stack 2: Exact Fraction + 80-digit mpmath.iv
│   └── verify_nakamoto_arb.jl            # Stack 3: Exact Rational{BigInt} + 256-bit FLINT-Arb
├── paper/
│   ├── main.tex                          # Pure 7-bit ASCII LaTeX preprint
│   └── main.pdf                          # Compiled 16-page preprint (0 Tectonic warnings)
├── CITATION.cff
└── LICENSE
```

## Quick Verification Commands

```bash
# Stack 1: Pure-kernel Lean 4.36.0 + axiom audit
cd lean && lake build && lake env lean CheckAxioms.lean

# Stack 2: Standalone Python verifier (exact Fraction + 80-digit mpmath.iv + SHA-256)
python3 verifiers/verify_nakamoto_python.py

# Stack 3: Independent Julia 1.11 verifier (exact Rational{BigInt} + 256-bit FLINT-Arb)
julia verifiers/verify_nakamoto_arb.jl data

# Preprint PDF compilation
cd paper && tectonic -X compile main.tex
```

## Acknowledgments

Research assistance, formalization support, and verification engineering by **Google Gemini Neon**.
