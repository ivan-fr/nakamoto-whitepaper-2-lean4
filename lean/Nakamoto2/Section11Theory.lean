/-
  Nakamoto2/Section11Theory.lean
  Pure-kernel Lean 4.36.0 proofs (ZERO Mathlib, ZERO sorry, ZERO native_decide)
  Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-4165)

  Establishes the complete Section 11 zero-delay theory in pure-kernel Lean 4:
  1. Exact algebraic equivalence between the direct Negative Binomial double-spend
     sum `nbTieDirect` and the O(z) central-binomial (Catalan) identity for ALL `q : Rat`, `z : Nat`.
  2. Exact algebraic equivalence `2 * (1 - q) * rosenfeldDirect q z = nbTieDirect q (z + 1)`
     for ALL `q ≠ 1`, `z : Nat`.
  3. Exact specification connecting `nbTieNumDen` (fast Int evaluator in Section11Exact.lean)
     to `nbTieDirect` and `rosenfeldDirect`.
  4. Strict monotonicity (`P(q, z₂) < P(q, z₁)` for `z₁ < z₂`, `0 < q < 1/2`), promoting
     all 48 certified confirmation thresholds to unique GLOBAL minima over ALL `z : Nat`.
  5. Axiom-free certified rational exponential enclosure (universally quantified over ANY
     function `E : Rat → Rat` satisfying `E(x + y) = E(x) * E(y)` and `1 + x ≤ E(x)`),
     proving `pSatoshi E q z_sat < 1/1000 < nbTieDirect q z_sat` on ALL 8 rows of
     Satoshi Nakamoto's 2008 page-8 table.
-/

import Nakamoto2.Section11Exact
import Nakamoto2.Main
import Std

namespace Nakamoto2.Section11Theory

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192

/-! ### Part 0: Elementary Pure-Lean Rat Helpers (Zero Mathlib) -/

theorem rat_inv_pos {b : Rat} (hb : 0 < b) : 0 < b⁻¹ := by
  have hne : b ≠ 0 := by grind
  have h1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hne
  apply Classical.byContradiction
  intro hnot
  have := Rat.mul_nonneg (Rat.le_of_lt hb) (show 0 ≤ -b⁻¹ by grind)
  grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (rat_inv_pos hb)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (rat_inv_pos hb))

theorem rat_div_le_div_of_pos {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  have := Rat.mul_nonneg (show 0 ≤ b - a by grind) (Rat.le_of_lt (rat_inv_pos hc))
  grind

theorem rat_div_lt_div_of_pos {a b c : Rat} (hab : a < b) (hc : 0 < c) : a / c < b / c := by
  rw [Rat.div_def, Rat.div_def]
  have := Rat.mul_pos (show 0 < b - a by grind) (rat_inv_pos hc)
  grind

theorem rat_div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have hne : b ≠ 0 := by grind
  have hmul : a / b * b = a := Rat.div_mul_cancel hne
  constructor
  · intro h
    have := Rat.mul_nonneg (show 0 ≤ c - a / b by grind) (Rat.le_of_lt hb)
    grind
  · intro h
    have := rat_div_le_div_of_pos h hb
    rw [Rat.mul_div_cancel hne] at this
    exact this

theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := by grind
  have hmul : b / c * c = b := Rat.div_mul_cancel hne
  constructor
  · intro h
    have := Rat.mul_nonneg (show 0 ≤ b / c - a by grind) (Rat.le_of_lt hc)
    grind
  · intro h
    have := rat_div_le_div_of_pos h hc
    rw [Rat.mul_div_cancel hne] at this
    exact this

theorem rat_div_lt_iff {a b c : Rat} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  have hne : b ≠ 0 := by grind
  have hmul : a / b * b = a := Rat.div_mul_cancel hne
  constructor
  · intro h
    have := Rat.mul_pos (show 0 < c - a / b by grind) hb
    grind
  · intro h
    have := rat_div_lt_div_of_pos h hb
    rw [Rat.mul_div_cancel hne] at this
    exact this

theorem rat_lt_div_iff {a b c : Rat} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have hne : c ≠ 0 := by grind
  have hmul : b / c * c = b := Rat.div_mul_cancel hne
  constructor
  · intro h
    have := Rat.mul_pos (show 0 < b / c - a by grind) hc
    grind
  · intro h
    have := rat_div_lt_div_of_pos h hc
    rw [Rat.mul_div_cancel hne] at this
    exact this

theorem rat_natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  exact Rat.natCast_lt_natCast.mpr hn

theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  exact Rat.natCast_le_natCast.mpr (Nat.zero_le n)

theorem rat_natCast_sub {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have hadd : (a - b) + b = a := Nat.sub_add_cancel h
  have := congrArg (fun x : Nat => (x : Rat)) hadd
  rw [Rat.natCast_add] at this
  grind

theorem rat_pow_add (x : Rat) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => rw [Nat.add_zero, Rat.pow_zero]; grind
  | succ b ih =>
    rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih]
    grind

theorem rat_mul_pow (x y : Rat) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero]; grind
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

theorem rat_pow_pos {x : Rat} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; decide
  | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_pos ih hx

theorem rat_pow_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; decide
  | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih hx

theorem rat_pow_le_pow {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have h1 := Rat.mul_nonneg (rat_pow_nonneg hx n) (show 0 ≤ y - x by grind)
    have h2 := Rat.mul_nonneg (show 0 ≤ y ^ n - x ^ n by grind) (show 0 ≤ y by grind)
    grind

theorem rat_intCast_pow (a : Int) (n : Nat) : ((a ^ n : Int) : Rat) = (a : Rat) ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Int.pow_succ, Rat.intCast_mul, Rat.pow_succ, ih]

theorem rat_natCast_pow (a : Nat) (n : Nat) : ((a ^ n : Nat) : Rat) = (a : Rat) ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ, ih]

theorem rat_div_pow (a b : Rat) (hb : b ≠ 0) (n : Nat) : (a / b) ^ n = a ^ n / b ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero, Rat.pow_zero]; grind
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    have hinv : (b ^ n * b)⁻¹ = (b ^ n)⁻¹ * b⁻¹ := by
      have hne1 : b ^ n ≠ 0 := by
        clear ih
        induction n with
        | zero => rw [Rat.pow_zero]; decide
        | succ k ihk => rw [Rat.pow_succ]; intro h; grind
      have hne2 : b ^ n * b ≠ 0 := by intro h; grind
      have hprod : (b ^ n * b) * ((b ^ n)⁻¹ * b⁻¹) = 1 := by
        calc (b ^ n * b) * ((b ^ n)⁻¹ * b⁻¹)
            = (b ^ n * (b ^ n)⁻¹) * (b * b⁻¹) := by grind
          _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ hne1, Rat.mul_inv_cancel _ hb]
          _ = 1 := by grind
      have hprod2 := Rat.mul_inv_cancel (b ^ n * b) hne2
      grind
    rw [hinv]
    grind

/-! ### Part 1: Binomial Coefficients and Direct vs. Central-Binomial Equivalence -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_gt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih, choose_gt n (n + 1) (by omega)]

theorem choose_pos (n k : Nat) (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; decide
  | succ n ih =>
    cases k with
    | zero => rw [choose_zero]; decide
    | succ k' =>
      simp only [choose]
      have := ih k' (by omega)
      omega

theorem choose_symm (n k : Nat) (h : k ≤ n) : choose n (n - k) = choose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero => simp [choose_self, choose_zero]
    | succ k' =>
      by_cases hkn : k' = n
      · subst hkn; simp [choose_self, choose_zero]
      · have h1 : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
        rw [h1]
        simp only [choose]
        have s1 := ih (k' + 1) (by omega)
        have s2 := ih k' (by omega)
        have h2 : n - (k' + 1) + 1 = n - k' := by omega
        rw [h2, s1, s2, Nat.add_comm]

theorem choose_central_twice (k : Nat) :
    choose (2 * k + 2) (k + 1) = 2 * choose (2 * k + 1) k := by
  have hstep : choose (2 * k + 2) (k + 1) = choose (2 * k + 1) k + choose (2 * k + 1) (k + 1) := rfl
  have hsym := choose_symm (2 * k + 1) k (by omega)
  have heq : 2 * k + 1 - k = k + 1 := by omega
  rw [heq] at hsym
  omega

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, choose_zero, ih]; omega

theorem choose_mul_diag (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ _ => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      simp [choose_one, choose_zero]
    | succ k' =>
      have hdef : choose (n + 2) (k' + 2) = choose (n + 1) (k' + 1) + choose (n + 1) (k' + 2) := rfl
      have h1 := ih (k' + 1)
      have h2 := ih k'
      have hdef2 : choose (n + 1) (k' + 1) = choose n k' + choose n (k' + 1) := rfl
      calc (k' + 1 + 1) * choose (n + 1 + 1) (k' + 1 + 1)
          = (k' + 2) * choose (n + 1) (k' + 1) + (k' + 2) * choose (n + 1) (k' + 2) := by
              rw [hdef, Nat.mul_add]
        _ = (k' + 1) * choose (n + 1) (k' + 1) + choose (n + 1) (k' + 1) +
            (n + 1) * choose n (k' + 1) := by
              rw [h1]; grind
        _ = (n + 1) * choose n k' + (choose n k' + choose n (k' + 1)) +
            (n + 1) * choose n (k' + 1) := by
              rw [h2, hdef2]
        _ = (n + 1 + 1) * (choose n k' + choose n (k' + 1)) := by grind
        _ = (n + 1 + 1) * choose (n + 1) (k' + 1) := by rw [← hdef2]

theorem choose_central_step (k : Nat) :
    (k + 1) * choose (2 * k + 2) (k + 1) = (4 * k + 2) * choose (2 * k) k := by
  have h1 := choose_central_twice k
  have h2 := choose_mul_diag (2 * k) k
  have hsym := choose_symm (2 * k + 1) k (by omega)
  have heq : 2 * k + 1 - k = k + 1 := by omega
  rw [heq] at hsym
  calc (k + 1) * choose (2 * k + 2) (k + 1)
      = (k + 1) * (2 * choose (2 * k + 1) k) := by rw [h1]
    _ = 2 * ((k + 1) * choose (2 * k + 1) (k + 1)) := by rw [hsym]; grind
    _ = 2 * ((2 * k + 1) * choose (2 * k) k) := by rw [h2]
    _ = (4 * k + 2) * choose (2 * k) k := by grind

def sumUp (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumUp f n + f n

/-- Partial Negative Binomial CDF `∑_{k=0}^{m-1} C(k + d, k) p^{d+1} q^k`. -/
def nbPartial (p q : Rat) (d m : Nat) : Rat :=
  sumUp (fun k => (choose (k + d) k : Rat) * p ^ (d + 1) * q ^ k) m

/-- Core telescoping lemma: increasing `d` by 1 subtracts one boundary term. -/
theorem nbPartial_step_d (p q : Rat) (hpq : p + q = 1) (d m : Nat) :
    nbPartial p q (d + 1) (m + 1) - nbPartial p q d (m + 1) =
      -(choose (m + d + 1) m : Rat) * p ^ (d + 1) * q ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [nbPartial, sumUp, choose_zero, Nat.zero_add, Rat.pow_zero]
    have hp2 : p ^ (d + 2) = p ^ (d + 1) * p := Rat.pow_succ p (d + 1)
    have hq1 : q ^ 1 = q := by rw [Rat.pow_succ, Rat.pow_zero]; grind
    rw [hp2, hq1]
    grind
  | succ m ih =>
    simp only [nbPartial, sumUp] at ih ⊢
    have hpas : choose (m + 1 + (d + 1)) (m + 1) =
        choose (m + d + 1) m + choose (m + 1 + d) (m + 1) := by
      have e1 : m + 1 + (d + 1) = (m + d + 1) + 1 := by omega
      have e2 : m + 1 + d = m + d + 1 := by omega
      rw [e1, e2]; rfl
    have hcast : (choose (m + 1 + (d + 1)) (m + 1) : Rat) =
        (choose (m + d + 1) m : Rat) + (choose (m + 1 + d) (m + 1) : Rat) := by
      rw [hpas]; exact Rat.natCast_add _ _
    have hp1 : p ^ (d + 1 + 1) = p ^ (d + 1) * p := Rat.pow_succ p (d + 1)
    have hq1 : q ^ (m + 1 + 1) = q ^ (m + 1) * q := Rat.pow_succ q (m + 1)
    have e3 : m + 1 + d + 1 = m + 1 + (d + 1) := by omega
    rw [e3, hp1, hq1]
    grind

/-- Diagonal increment of `nbPartial p q d (d + 1)` as `d → d + 1`. -/
theorem nbPartial_diag_step (p q : Rat) (hpq : p + q = 1) (d : Nat) :
    nbPartial p q (d + 1) (d + 2) - nbPartial p q d (d + 1) =
      (p - 1 / 2) * (choose (2 * d + 2) (d + 1) : Rat) * (p * q) ^ (d + 1) := by
  have h1 : nbPartial p q (d + 1) (d + 2) =
      nbPartial p q (d + 1) (d + 1) +
      (choose (d + 1 + (d + 1)) (d + 1) : Rat) * p ^ (d + 2) * q ^ (d + 1) := rfl
  rw [h1]
  have h2 := nbPartial_step_d p q hpq d d
  have htw := choose_central_twice d
  have htw_r : (choose (2 * d + 2) (d + 1) : Rat) = 2 * (choose (2 * d + 1) d : Rat) := by
    rw [htw, Rat.natCast_mul]; rfl
  have e1 : d + 1 + (d + 1) = 2 * d + 2 := by omega
  have e2 : d + d + 1 = 2 * d + 1 := by omega
  rw [e1]
  rw [e2] at h2
  have hpq_pow := rat_mul_pow p q (d + 1)
  have hp2 : p ^ (d + 2) = p ^ (d + 1) * p := Rat.pow_succ p (d + 1)
  rw [hpq_pow, hp2]
  grind

/-- Direct Negative Binomial tie-inclusive double-spend probability (Eq. (3)). -/
def nbTieDirect (q : Rat) (z : Nat) : Rat :=
  match z with
  | 0 => 1
  | d + 1 => 1 - (nbPartial (1 - q) q d (d + 1) - nbPartial q (1 - q) d (d + 1))

/-- Fast O(z) central-binomial (Catalan) representation (Prop. 2.1, Eq. (5)). -/
def nbTieCatalan (q : Rat) (z : Nat) : Rat :=
  1 - (1 - 2 * q) * sumUp (fun k => (choose (2 * k) k : Rat) * ((1 - q) * q) ^ k) z

/-- Exact algebraic equivalence `nbTieDirect q z = nbTieCatalan q z`
    for EVERY rational `q` and EVERY `z : Nat` (Proposition 2.1(1)). -/
theorem nbTieDirect_eq_catalan (q : Rat) (z : Nat) :
    nbTieDirect q z = nbTieCatalan q z := by
  induction z with
  | zero =>
    simp only [nbTieDirect, nbTieCatalan, sumUp]; grind
  | succ d ih =>
    cases d with
    | zero =>
      simp only [nbTieDirect, nbTieCatalan, nbPartial, sumUp, choose, Rat.pow_zero]
      have h1 : (1 - q) ^ 1 = 1 - q := by rw [Rat.pow_succ, Rat.pow_zero]; grind
      have h2 : q ^ 1 = q := by rw [Rat.pow_succ, Rat.pow_zero]; grind
      rw [h1, h2]
      grind
    | succ k =>
      have hstep1 := nbPartial_diag_step (1 - q) q (by grind) k
      have hstep2 := nbPartial_diag_step q (1 - q) (by grind) k
      have hcomm : q * (1 - q) = (1 - q) * q := by grind
      rw [hcomm] at hstep2
      simp only [nbTieDirect, nbTieCatalan, sumUp] at ih ⊢
      have e : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [e]
      grind

/-- Direct Rosenfeld strict-overtaking probability (Eq. (4)). -/
def rosenfeldDirect (q : Rat) (z : Nat) : Rat :=
  match z with
  | 0 => q / (1 - q)
  | d + 1 =>
    1 - (nbPartial (1 - q) q d (d + 2) - (q / (1 - q)) * nbPartial q (1 - q) d (d + 2))

/-- Exact algebraic equivalence `2 * (1 - q) * rosenfeldDirect q z = nbTieDirect q (z + 1)`
    for EVERY rational `q ≠ 1` and EVERY `z : Nat` (Proposition 2.1(2)). -/
theorem rosenfeldDirect_eq_nbTie (q : Rat) (hq : q ≠ 1) (z : Nat) :
    2 * (1 - q) * rosenfeldDirect q z = nbTieDirect q (z + 1) := by
  rw [nbTieDirect_eq_catalan]
  have hpne : (1 - q) ≠ 0 := by grind
  have hqdiv : (1 - q) * (q / (1 - q)) = q := by
    rw [Rat.mul_comm, Rat.div_mul_cancel hpne]
  cases z with
  | zero =>
    simp only [rosenfeldDirect, nbTieCatalan, sumUp, choose, Rat.pow_zero]
    grind
  | succ d =>
    have h1 : nbPartial (1 - q) q d (d + 2) =
        nbPartial (1 - q) q d (d + 1) +
        (choose (d + 1 + d) (d + 1) : Rat) * (1 - q) ^ (d + 1) * q ^ (d + 1) := rfl
    have h2 : nbPartial q (1 - q) d (d + 2) =
        nbPartial q (1 - q) d (d + 1) +
        (choose (d + 1 + d) (d + 1) : Rat) * q ^ (d + 1) * (1 - q) ^ (d + 1) := rfl
    have hdir := nbTieDirect_eq_catalan q (d + 1)
    simp only [nbTieDirect] at hdir
    have htw := choose_central_twice d
    have hsym := choose_symm (2 * d + 1) d (by omega)
    have heq1 : 2 * d + 1 - d = d + 1 := by omega
    have heq2 : d + 1 + d = 2 * d + 1 := by omega
    rw [heq1] at hsym
    rw [heq2, hsym] at h1 h2
    have htw_r : (choose (2 * d + 2) (d + 1) : Rat) = 2 * (choose (2 * d + 1) d : Rat) := by
      rw [htw, Rat.natCast_mul]; rfl
    have hpq_pow := rat_mul_pow (1 - q) q (d + 1)
    have hcat_step : nbTieCatalan q (d + 2) =
        nbTieCatalan q (d + 1) -
        (1 - 2 * q) * (choose (2 * (d + 1)) (d + 1) : Rat) * ((1 - q) * q) ^ (d + 1) := by
      simp only [nbTieCatalan, sumUp]; grind
    have e2 : 2 * (d + 1) = 2 * d + 2 := by omega
    rw [hcat_step, ← hdir, e2, htw_r, hpq_pow]
    simp only [rosenfeldDirect]
    rw [h1, h2]
    have hsum1 : nbPartial (1 - q) q d (d + 1) + nbPartial q (1 - q) d (d + 1) = 1 := by
      clear h1 h2 hdir hcat_step htw hsym heq1 heq2 htw_r hpq_pow e2
      induction d with
      | zero =>
        simp only [nbPartial, sumUp, choose, Rat.pow_zero]
        have ha : (1 - q) ^ 1 = 1 - q := by rw [Rat.pow_succ, Rat.pow_zero]; grind
        have hb : q ^ 1 = q := by rw [Rat.pow_succ, Rat.pow_zero]; grind
        rw [ha, hb]; grind
      | succ k ihk =>
        have s1 := nbPartial_diag_step (1 - q) q (by grind) k
        have s2 := nbPartial_diag_step q (1 - q) (by grind) k
        have hc : q * (1 - q) = (1 - q) * q := by grind
        rw [hc] at s2
        grind
    grind

/-! ### Part 2: Exact Specification of `nbTieNumDen` and Strict Monotonicity -/

private theorem go_spec (qn qd : Nat) (hqd : 0 < qd) (k rem : Nat) (acc : Int) :
    let p : Int := (qd : Int) - (qn : Int)
    let q : Int := (qn : Int)
    let pq : Int := p * q
    let qd2 : Int := (qd : Int) * (qd : Int)
    (nbTieNumDen.go pq qd2 k rem (choose (2 * k) k : Int) (pq ^ k) acc : Rat) * (qd2 : Rat) =
      (acc : Rat) * (qd2 : Rat) ^ (rem + 1) +
      (qd2 : Rat) ^ (k + rem) *
        (sumUp (fun j => (choose (2 * j) j : Rat) * ((pq : Rat) / (qd2 : Rat)) ^ j) (k + rem) -
         sumUp (fun j => (choose (2 * j) j : Rat) * ((pq : Rat) / (qd2 : Rat)) ^ j) k) := by
  intro p q pq qd2
  have hqd2_pos : (0 : Rat) < (qd2 : Rat) := by
    have : (0 : Int) < qd2 := Int.mul_pos (by omega) (by omega)
    exact Rat.intCast_lt_intCast.mpr this
  have hqd2_ne : (qd2 : Rat) ≠ 0 := by grind
  induction rem generalizing k acc with
  | zero =>
    simp only [nbTieNumDen.go, Nat.add_zero]
    have h1 : (qd2 : Rat) ^ 1 = (qd2 : Rat) := by rw [Rat.pow_succ, Rat.pow_zero]; grind
    rw [h1]; grind
  | succ r ih =>
    simp only [nbTieNumDen.go]
    have hdiv : ((choose (2 * k) k : Int) * (4 * ((k + 1 : Nat) : Int) - 2)) / ((k + 1 : Nat) : Int) =
        (choose (2 * (k + 1)) (k + 1) : Int) := by
      have hnat := choose_central_step k
      have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h1]
      have h2 : (choose (2 * k) k : Int) * (4 * ((k + 1 : Nat) : Int) - 2) =
          ((k + 1 : Nat) : Int) * (choose (2 * k + 2) (k + 1) : Int) := by
        have := congrArg (fun x : Nat => (x : Int)) hnat
        simp only [Int.natCast_mul, Int.natCast_add] at this ⊢
        grind
      rw [h2, Int.mul_ediv_cancel_left _ (by omega)]
    rw [hdiv]
    have hpow : pq ^ k * pq = pq ^ (k + 1) := (Int.pow_succ pq k).symm
    rw [hpow]
    have hih := ih (k + 1) (acc * qd2 + (choose (2 * k) k : Int) * pq ^ k)
    rw [hih]
    have heq : k + 1 + r = k + (r + 1) := by omega
    rw [heq]
    have hsum : sumUp (fun j => (choose (2 * j) j : Rat) * ((pq : Rat) / (qd2 : Rat)) ^ j) (k + 1) =
        sumUp (fun j => (choose (2 * j) j : Rat) * ((pq : Rat) / (qd2 : Rat)) ^ j) k +
        (choose (2 * k) k : Rat) * ((pq : Rat) / (qd2 : Rat)) ^ k := rfl
    rw [hsum]
    have hqd2_pow_add : (qd2 : Rat) ^ (k + (r + 1)) = (qd2 : Rat) ^ k * (qd2 : Rat) ^ (r + 1) :=
      rat_pow_add (qd2 : Rat) k (r + 1)
    have hqd2_pow_succ : (qd2 : Rat) ^ (r + 1 + 1) = (qd2 : Rat) ^ (r + 1) * (qd2 : Rat) :=
      Rat.pow_succ (qd2 : Rat) (r + 1)
    have hdiv_pow : (qd2 : Rat) ^ k * ((pq : Rat) / (qd2 : Rat)) ^ k = (pq : Rat) ^ k := by
      rw [rat_div_pow _ _ hqd2_ne k]
      have hne : (qd2 : Rat) ^ k ≠ 0 := by
        have := rat_pow_pos hqd2_pos k; grind
      calc (qd2 : Rat) ^ k * ((pq : Rat) ^ k / (qd2 : Rat) ^ k)
          = ((pq : Rat) ^ k / (qd2 : Rat) ^ k) * (qd2 : Rat) ^ k := by grind
        _ = (pq : Rat) ^ k := Rat.div_mul_cancel hne
    have hcast_acc : ((acc * qd2 + (choose (2 * k) k : Int) * pq ^ k : Int) : Rat) =
        (acc : Rat) * (qd2 : Rat) + (choose (2 * k) k : Rat) * (pq : Rat) ^ k := by
      have ha : ((acc * qd2 : Int) : Rat) = (acc : Rat) * (qd2 : Rat) := Rat.intCast_mul acc qd2
      have hb : (((choose (2 * k) k : Int) * pq ^ k : Int) : Rat) = (choose (2 * k) k : Rat) * (pq : Rat) ^ k := by
        rw [Rat.intCast_mul, rat_intCast_pow]; rfl
      rw [Rat.intCast_add, ha, hb]
    rw [hcast_acc, hqd2_pow_add, hqd2_pow_succ]
    have hterm : (qd2 : Rat) ^ k * (qd2 : Rat) ^ (r + 1) *
        ((choose (2 * k) k : Rat) * ((pq : Rat) / (qd2 : Rat)) ^ k) =
        (choose (2 * k) k : Rat) * (pq : Rat) ^ k * (qd2 : Rat) ^ (r + 1) := by
      calc (qd2 : Rat) ^ k * (qd2 : Rat) ^ (r + 1) *
            ((choose (2 * k) k : Rat) * ((pq : Rat) / (qd2 : Rat)) ^ k)
          = (choose (2 * k) k : Rat) * ((qd2 : Rat) ^ k * ((pq : Rat) / (qd2 : Rat)) ^ k) *
            (qd2 : Rat) ^ (r + 1) := by grind
        _ = (choose (2 * k) k : Rat) * (pq : Rat) ^ k * (qd2 : Rat) ^ (r + 1) := by rw [hdiv_pow]
    grind

/-- Exact specification of `nbTieNumDen`: for every `qn, qd, z` with `qd > 0`,
    `nbTieNumDen qn qd z` represents `nbTieDirect (qn / qd) z` with positive denominator. -/
theorem nbTieNumDen_spec (qn qd z : Nat) (hqd : 0 < qd) :
    let (n, d) := nbTieNumDen qn qd z
    (0 : Rat) < (d : Rat) ∧ (n : Rat) / (d : Rat) = nbTieDirect ((qn : Rat) / (qd : Rat)) z := by
  rw [nbTieDirect_eq_catalan]
  have hqd_pos : (0 : Rat) < (qd : Rat) := rat_natCast_pos hqd
  have hqd_ne : (qd : Rat) ≠ 0 := by grind
  cases z with
  | zero =>
    simp only [nbTieNumDen, beq_self_eq_true, ↓reduceIte, nbTieCatalan, sumUp]
    constructor <;> grind
  | succ m =>
    have hm0 : (m + 1 == 0) = false := by simp
    simp only [nbTieNumDen, hm0, Bool.false_eq_true, ↓reduceIte]
    have hden_pos : (0 : Rat) < (((qd : Int) ^ (2 * (m + 1) - 1) : Int) : Rat) := by
      rw [rat_intCast_pow]
      exact rat_pow_pos hqd_pos _
    have hden_ne : (((qd : Int) ^ (2 * (m + 1) - 1) : Int) : Rat) ≠ 0 := by grind
    refine ⟨hden_pos, ?_⟩
    have hgo := go_spec qn qd hqd 0 (m + 1) 0
    have hsum0 : sumUp (fun j => (choose (2 * j) j : Rat) *
        ((((qd : Int) - (qn : Int)) * (qn : Int) : Int) : Rat) / (((qd : Int) * (qd : Int) : Int) : Rat) ^ j) 0 = 0 := rfl
    simp only [Nat.mul_zero, choose_zero, Int.pow_zero, Nat.zero_add] at hgo
    have hzero_mul : ((0 : Int) : Rat) = 0 := rfl
    have hone_int : ((1 : Nat) : Int) = 1 := rfl
    rw [hzero_mul, hone_int] at hgo
    change (nbTieNumDen.go (((qd : Int) - (qn : Int)) * (qn : Int))
        ((qd : Int) * (qd : Int)) 0 (m + 1) 1 1 0 : Rat) *
        (((qd : Int) * (qd : Int) : Int) : Rat) =
      0 * (((qd : Int) * (qd : Int) : Int) : Rat) ^ (m + 1 + 1) +
      (((qd : Int) * (qd : Int) : Int) : Rat) ^ (m + 1) *
        (sumUp (fun j => (choose (2 * j) j : Rat) *
          (((((qd : Int) - (qn : Int)) * (qn : Int) : Int) : Rat) /
           (((qd : Int) * (qd : Int) : Int) : Rat)) ^ j) (m + 1) - 0) at hgo
    have hpq_eq : ((((qd : Int) - (qn : Int)) * (qn : Int) : Int) : Rat) /
        (((qd : Int) * (qd : Int) : Int) : Rat) =
        (1 - (qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat)) := by
      have hnum : ((((qd : Int) - (qn : Int)) * (qn : Int) : Int) : Rat) =
          ((qd : Rat) - (qn : Rat)) * (qn : Rat) := by
        rw [Rat.intCast_mul, Rat.intCast_sub]; rfl
      have hden : (((qd : Int) * (qd : Int) : Int) : Rat) = (qd : Rat) * (qd : Rat) := by
        rw [Rat.intCast_mul]; rfl
      rw [hnum, hden]
      have h1 : ((qd : Rat) - (qn : Rat)) * (qn : Rat) / ((qd : Rat) * (qd : Rat)) *
          ((qd : Rat) * (qd : Rat)) = ((qd : Rat) - (qn : Rat)) * (qn : Rat) :=
        Rat.div_mul_cancel (by intro h; grind)
      have h2 : (1 - (qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat)) *
          ((qd : Rat) * (qd : Rat)) = ((qd : Rat) - (qn : Rat)) * (qn : Rat) := by
        have hq : ((qn : Rat) / (qd : Rat)) * (qd : Rat) = (qn : Rat) := Rat.div_mul_cancel hqd_ne
        calc (1 - (qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat)) * ((qd : Rat) * (qd : Rat))
            = ((1 - (qn : Rat) / (qd : Rat)) * (qd : Rat)) * (((qn : Rat) / (qd : Rat)) * (qd : Rat)) := by grind
          _ = ((qd : Rat) - (qn : Rat)) * (qn : Rat) := by
              rw [hq]; have : (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) = (qd : Rat) - (qn : Rat) := by grind
              rw [this]
      grind
    rw [hpq_eq] at hgo
    have hqd2_eq : (((qd : Int) * (qd : Int) : Int) : Rat) = (qd : Rat) * (qd : Rat) := by
      rw [Rat.intCast_mul]; rfl
    have hden_eq : (((qd : Int) ^ (2 * (m + 1) - 1) : Int) : Rat) * (qd : Rat) =
        (((qd : Int) * (qd : Int) : Int) : Rat) ^ (m + 1) := by
      rw [rat_intCast_pow, hqd2_eq, rat_mul_pow]
      have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h1]
      change (qd : Rat) ^ (2 * m + 1) * (qd : Rat) = (qd : Rat) ^ (m + 1) * (qd : Rat) ^ (m + 1)
      rw [← Rat.pow_succ, ← rat_pow_add]
      have : 2 * m + 1 + 1 = m + 1 + (m + 1) := by omega
      rw [this]
    have hdiv_step : (nbTieNumDen.go (((qd : Int) - (qn : Int)) * (qn : Int))
          ((qd : Int) * (qd : Int)) 0 (m + 1) 1 1 0 : Rat) * (qd : Rat) =
        (((qd : Int) ^ (2 * (m + 1) - 1) : Int) : Rat) *
          sumUp (fun j => (choose (2 * j) j : Rat) *
            ((1 - (qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat))) ^ j) (m + 1) := by
      have hlhs : (nbTieNumDen.go (((qd : Int) - (qn : Int)) * (qn : Int))
            ((qd : Int) * (qd : Int)) 0 (m + 1) 1 1 0 : Rat) * (qd : Rat) * (qd : Rat) =
          (((qd : Int) ^ (2 * (m + 1) - 1) : Int) : Rat) * (qd : Rat) *
            sumUp (fun j => (choose (2 * j) j : Rat) *
              ((1 - (qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat))) ^ j) (m + 1) := by
        rw [hden_eq]
        have hgo' : (nbTieNumDen.go (((qd : Int) - (qn : Int)) * (qn : Int))
              ((qd : Int) * (qd : Int)) 0 (m + 1) 1 1 0 : Rat) *
            (((qd : Int) * (qd : Int) : Int) : Rat) =
          (((qd : Int) * (qd : Int) : Int) : Rat) ^ (m + 1) *
            sumUp (fun j => (choose (2 * j) j : Rat) *
              ((1 - (qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat))) ^ j) (m + 1) := by
          grind
        calc (nbTieNumDen.go (((qd : Int) - (qn : Int)) * (qn : Int))
                ((qd : Int) * (qd : Int)) 0 (m + 1) 1 1 0 : Rat) * (qd : Rat) * (qd : Rat)
            = (nbTieNumDen.go (((qd : Int) - (qn : Int)) * (qn : Int))
                ((qd : Int) * (qd : Int)) 0 (m + 1) 1 1 0 : Rat) * (((qd : Int) * (qd : Int) : Int) : Rat) := by
                rw [hqd2_eq]; grind
          _ = (((qd : Int) * (qd : Int) : Int) : Rat) ^ (m + 1) *
                sumUp (fun j => (choose (2 * j) j : Rat) *
                  ((1 - (qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat))) ^ j) (m + 1) := hgo'
      have hdiv := congrArg (fun x => x / (qd : Rat)) hlhs
      rw [Rat.mul_div_cancel hqd_ne] at hdiv
      have hr : (((qd : Int) ^ (2 * (m + 1) - 1) : Int) : Rat) * (qd : Rat) *
            sumUp (fun j => (choose (2 * j) j : Rat) *
              ((1 - (qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat))) ^ j) (m + 1) / (qd : Rat) =
          (((qd : Int) ^ (2 * (m + 1) - 1) : Int) : Rat) *
            sumUp (fun j => (choose (2 * j) j : Rat) *
              ((1 - (qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat))) ^ j) (m + 1) := by
        calc _ = (((qd : Int) ^ (2 * (m + 1) - 1) : Int) : Rat) *
                sumUp (fun j => (choose (2 * j) j : Rat) *
                  ((1 - (qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat))) ^ j) (m + 1) *
                (qd : Rat) / (qd : Rat) := by grind
          _ = _ := Rat.mul_div_cancel hqd_ne
      rw [hr] at hdiv
      exact hdiv
    have hpq_diff : (((((qd : Int) - (qn : Int)) - (qn : Int) : Int) : Rat)) =
        (1 - 2 * ((qn : Rat) / (qd : Rat))) * (qd : Rat) := by
      have h1 : ((qn : Rat) / (qd : Rat)) * (qd : Rat) = (qn : Rat) := Rat.div_mul_cancel hqd_ne
      rw [Rat.intCast_sub, Rat.intCast_sub]
      change ((qd : Rat) - (qn : Rat)) - (qn : Rat) = (1 - 2 * ((qn : Rat) / (qd : Rat))) * (qd : Rat)
      grind
    rw [nbTieCatalan]
    have hmul_eq : (((((qd : Int) ^ (2 * (m + 1) - 1) : Int) -
        (((qd : Int) - (qn : Int)) - (qn : Int)) *
          nbTieNumDen.go (((qd : Int) - (qn : Int)) * (qn : Int))
            ((qd : Int) * (qd : Int)) 0 (m + 1) 1 1 0 : Int) : Rat)) =
        (1 - (1 - 2 * ((qn : Rat) / (qd : Rat))) *
          sumUp (fun k => (choose (2 * k) k : Rat) *
            ((1 - (qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat))) ^ k) (m + 1)) *
          (((qd : Int) ^ (2 * (m + 1) - 1) : Int) : Rat) := by
      rw [Rat.intCast_sub, Rat.intCast_mul, hpq_diff]
      have hterm : (1 - 2 * ((qn : Rat) / (qd : Rat))) * (qd : Rat) *
          (nbTieNumDen.go (((qd : Int) - (qn : Int)) * (qn : Int))
            ((qd : Int) * (qd : Int)) 0 (m + 1) 1 1 0 : Rat) =
          (1 - 2 * ((qn : Rat) / (qd : Rat))) *
            ((((qd : Int) ^ (2 * (m + 1) - 1) : Int) : Rat) *
              sumUp (fun j => (choose (2 * j) j : Rat) *
                ((1 - (qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat))) ^ j) (m + 1)) := by
        calc _ = (1 - 2 * ((qn : Rat) / (qd : Rat))) *
                ((nbTieNumDen.go (((qd : Int) - (qn : Int)) * (qn : Int))
                  ((qd : Int) * (qd : Int)) 0 (m + 1) 1 1 0 : Rat) * (qd : Rat)) := by grind
          _ = _ := by rw [hdiv_step]
      grind
    rw [hmul_eq, Rat.mul_div_cancel hden_ne]

/-- Strict anti-monotonicity of `nbTieDirect` for `0 < q < 1/2`. -/
theorem nbTieDirect_strict_anti {q : Rat} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {z₁ z₂ : Nat} (hlt : z₁ < z₂) :
    nbTieDirect q z₂ < nbTieDirect q z₁ := by
  rw [nbTieDirect_eq_catalan, nbTieDirect_eq_catalan]
  have step : ∀ k, nbTieCatalan q (k + 1) < nbTieCatalan q k := by
    intro k
    simp only [nbTieCatalan, sumUp]
    have h1 : 0 < 1 - 2 * q := by grind
    have h2 : 0 < (choose (2 * k) k : Rat) := rat_natCast_pos (choose_pos (2 * k) k (by omega))
    have h3 : 0 < ((1 - q) * q) ^ k := rat_pow_pos (Rat.mul_pos (by grind) hq0) k
    have hterm : 0 < (1 - 2 * q) * ((choose (2 * k) k : Rat) * ((1 - q) * q) ^ k) :=
      Rat.mul_pos h1 (Rat.mul_pos h2 h3)
    grind
  obtain ⟨d, rfl⟩ : ∃ d, z₂ = z₁ + d + 1 := ⟨z₂ - z₁ - 1, by omega⟩
  induction d with
  | zero => exact step z₁
  | succ d ih =>
    have := step (z₁ + d + 1)
    have h : z₁ + (d + 1) + 1 = (z₁ + d + 1) + 1 := by omega
    rw [h]
    grind

/-- Strict anti-monotonicity of `rosenfeldDirect` for `0 < q < 1/2`. -/
theorem rosenfeldDirect_strict_anti {q : Rat} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    {z₁ z₂ : Nat} (hlt : z₁ < z₂) :
    rosenfeldDirect q z₂ < rosenfeldDirect q z₁ := by
  have h1 := rosenfeldDirect_eq_nbTie q (by grind) z₁
  have h2 := rosenfeldDirect_eq_nbTie q (by grind) z₂
  have hlt' := nbTieDirect_strict_anti hq0 hq1 (show z₁ + 1 < z₂ + 1 by omega)
  rw [← h1, ← h2] at hlt'
  apply Classical.byContradiction
  intro hge
  have := Rat.mul_nonneg (show 0 ≤ 2 * (1 - q) by grind)
    (show 0 ≤ rosenfeldDirect q z₂ - rosenfeldDirect q z₁ by grind)
  grind

/-- Bridge lemma: `nbTieLt = true` and `nbTieGe = true` certify global minimality over ALL `z : Nat`. -/
theorem nbTie_global_min_of_pair {qn qd zStar : Nat} {epsDen : Int}
    (hqn : 0 < qn) (hq1 : 2 * qn < qd) (hz : 0 < zStar) (heps : 0 < epsDen)
    (hlt : nbTieLt qn qd zStar 1 epsDen = true)
    (hge : nbTieGe qn qd (zStar - 1) 1 epsDen = true) :
    ∀ z : Nat, nbTieDirect ((qn : Rat) / (qd : Rat)) z < 1 / (epsDen : Rat) ↔ zStar ≤ z := by
  have hqd : 0 < qd := by omega
  have hqd_pos : (0 : Rat) < (qd : Rat) := rat_natCast_pos hqd
  have hq0 : (0 : Rat) < (qn : Rat) / (qd : Rat) := rat_div_pos (rat_natCast_pos hqn) hqd_pos
  have hqhalf : (qn : Rat) / (qd : Rat) < 1 / 2 := by
    rw [rat_div_lt_iff hqd_pos]
    have : (2 * qn : Nat) < qd := hq1
    have hlt_r : ((2 * qn : Nat) : Rat) < (qd : Rat) := Rat.natCast_lt_natCast.mpr this
    rw [Rat.natCast_mul] at hlt_r
    grind
  have heps_pos : (0 : Rat) < (epsDen : Rat) := Rat.intCast_lt_intCast.mpr heps
  have hspec_hi := nbTieNumDen_spec qn qd zStar hqd
  have hspec_lo := nbTieNumDen_spec qn qd (zStar - 1) hqd
  simp only [nbTieLt, decide_eq_true_eq] at hlt
  simp only [nbTieGe, decide_eq_true_eq] at hge
  have hP_lt : nbTieDirect ((qn : Rat) / (qd : Rat)) zStar < 1 / (epsDen : Rat) := by
    rcases hnd : nbTieNumDen qn qd zStar with ⟨n, d⟩
    rw [hnd] at hspec_hi hlt
    rcases hspec_hi with ⟨hd_pos, hdiv⟩
    rw [← hdiv, rat_div_lt_iff hd_pos]
    have hlt_r : ((n * epsDen : Int) : Rat) < ((1 * d : Int) : Rat) := Rat.intCast_lt_intCast.mpr hlt
    rw [Rat.intCast_mul, Rat.intCast_mul] at hlt_r
    have hc : (1 / (epsDen : Rat)) * (epsDen : Rat) = 1 := Rat.div_mul_cancel (by grind)
    have hmul : ((n : Rat) - (1 / (epsDen : Rat)) * (d : Rat)) * (epsDen : Rat) =
        (n : Rat) * (epsDen : Rat) - (d : Rat) := by
      calc _ = (n : Rat) * (epsDen : Rat) - (d : Rat) * ((1 / (epsDen : Rat)) * (epsDen : Rat)) := by grind
        _ = (n : Rat) * (epsDen : Rat) - (d : Rat) := by rw [hc]; grind
    apply Classical.byContradiction
    intro hnot
    have hnn := Rat.mul_nonneg (show 0 ≤ (n : Rat) - (1 / (epsDen : Rat)) * (d : Rat) by grind)
      (Rat.le_of_lt heps_pos)
    rw [hmul] at hnn
    grind
  have hP_ge : 1 / (epsDen : Rat) ≤ nbTieDirect ((qn : Rat) / (qd : Rat)) (zStar - 1) := by
    rcases hnd : nbTieNumDen qn qd (zStar - 1) with ⟨n, d⟩
    rw [hnd] at hspec_lo hge
    rcases hspec_lo with ⟨hd_pos, hdiv⟩
    rw [← hdiv, rat_le_div_iff hd_pos]
    have hge_r : ((1 * d : Int) : Rat) ≤ ((n * epsDen : Int) : Rat) := Rat.intCast_le_intCast.mpr hge
    rw [Rat.intCast_mul, Rat.intCast_mul] at hge_r
    have hc : (1 / (epsDen : Rat)) * (epsDen : Rat) = 1 := Rat.div_mul_cancel (by grind)
    have hmul : ((1 / (epsDen : Rat)) * (d : Rat) - (n : Rat)) * (epsDen : Rat) =
        (d : Rat) - (n : Rat) * (epsDen : Rat) := by
      calc _ = (d : Rat) * ((1 / (epsDen : Rat)) * (epsDen : Rat)) - (n : Rat) * (epsDen : Rat) := by grind
        _ = (d : Rat) - (n : Rat) * (epsDen : Rat) := by rw [hc]; grind
    apply Classical.byContradiction
    intro hnot
    have hpos := Rat.mul_pos (show 0 < (1 / (epsDen : Rat)) * (d : Rat) - (n : Rat) by grind) heps_pos
    rw [hmul] at hpos
    grind
  intro z
  constructor
  · intro hlt_z
    apply Classical.byContradiction
    intro hnot
    by_cases heq : z = zStar - 1
    · rw [heq] at hlt_z; grind
    · have := nbTieDirect_strict_anti hq0 hqhalf (show z < zStar - 1 by omega)
      grind
  · intro hge_z
    by_cases heq : z = zStar
    · rw [heq]; exact hP_lt
    · have := nbTieDirect_strict_anti hq0 hqhalf (show zStar < z by omega)
      grind

/-- Bridge lemma: `rosenfeldLt = true` and `rosenfeldGe = true` certify global minimality over ALL `z : Nat`. -/
theorem rosenfeld_global_min_of_pair {qn qd wStar : Nat} {epsDen : Int}
    (hqn : 0 < qn) (hq1 : 2 * qn < qd) (hw : 0 < wStar) (heps : 0 < epsDen)
    (hlt : rosenfeldLt qn qd wStar 1 epsDen = true)
    (hge : rosenfeldGe qn qd (wStar - 1) 1 epsDen = true) :
    ∀ z : Nat, rosenfeldDirect ((qn : Rat) / (qd : Rat)) z < 1 / (epsDen : Rat) ↔ wStar ≤ z := by
  have hqd : 0 < qd := by omega
  have hqd_pos : (0 : Rat) < (qd : Rat) := rat_natCast_pos hqd
  have hq0 : (0 : Rat) < (qn : Rat) / (qd : Rat) := rat_div_pos (rat_natCast_pos hqn) hqd_pos
  have hqhalf : (qn : Rat) / (qd : Rat) < 1 / 2 := by
    rw [rat_div_lt_iff hqd_pos]
    have hlt_r : ((2 * qn : Nat) : Rat) < (qd : Rat) := Rat.natCast_lt_natCast.mpr hq1
    rw [Rat.natCast_mul] at hlt_r
    grind
  have hp_pos : (0 : Rat) < 2 * (1 - (qn : Rat) / (qd : Rat)) := by grind
  have h2p_eq : ((2 * ((qd : Int) - (qn : Int)) : Int) : Rat) =
      2 * (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) := by
    have h1 : ((qn : Rat) / (qd : Rat)) * (qd : Rat) = (qn : Rat) := Rat.div_mul_cancel (by grind)
    rw [Rat.intCast_mul, Rat.intCast_sub]
    change 2 * ((qd : Rat) - (qn : Rat)) = 2 * (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat)
    grind
  have heps_pos : (0 : Rat) < (epsDen : Rat) := Rat.intCast_lt_intCast.mpr heps
  simp only [rosenfeldLt, decide_eq_true_eq] at hlt
  simp only [rosenfeldGe, decide_eq_true_eq] at hge
  have hP_lt : rosenfeldDirect ((qn : Rat) / (qd : Rat)) wStar < 1 / (epsDen : Rat) := by
    have hspec := nbTieNumDen_spec qn qd (wStar + 1) hqd
    generalize hnd : nbTieNumDen qn qd (wStar + 1) = nd at hspec hlt
    rcases nd with ⟨n, d⟩
    rcases hspec with ⟨hd_pos, hdiv⟩
    have hros := rosenfeldDirect_eq_nbTie ((qn : Rat) / (qd : Rat)) (by grind) wStar
    rw [← hdiv] at hros
    have hlt_r : ((n * (qd : Int) * epsDen : Int) : Rat) <
        ((1 * (2 * ((qd : Int) - (qn : Int))) * d : Int) : Rat) := Rat.intCast_lt_intCast.mpr hlt
    have hlhs_r : ((n * (qd : Int) * epsDen : Int) : Rat) = (n : Rat) * (qd : Rat) * (epsDen : Rat) := by
      rw [Rat.intCast_mul, Rat.intCast_mul]; rfl
    have hrhs_r : ((1 * (2 * ((qd : Int) - (qn : Int))) * d : Int) : Rat) =
        2 * (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) * (d : Rat) := by
      rw [Rat.intCast_mul, Rat.intCast_mul, h2p_eq]; grind
    rw [hlhs_r, hrhs_r] at hlt_r
    have hden_pos : 0 < 2 * (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) * (d : Rat) * (epsDen : Rat) :=
      Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hp_pos hqd_pos) hd_pos) heps_pos
    have h1 : rosenfeldDirect ((qn : Rat) / (qd : Rat)) wStar *
        (2 * (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) * (d : Rat) * (epsDen : Rat)) =
        (n : Rat) * (qd : Rat) * (epsDen : Rat) := by
      calc _ = (2 * (1 - (qn : Rat) / (qd : Rat)) * rosenfeldDirect ((qn : Rat) / (qd : Rat)) wStar) *
              (d : Rat) * (qd : Rat) * (epsDen : Rat) := by grind
        _ = (n : Rat) / (d : Rat) * (d : Rat) * (qd : Rat) * (epsDen : Rat) := by rw [hros]
        _ = _ := by rw [Rat.div_mul_cancel (by grind)]
    have h2 : (1 / (epsDen : Rat)) *
        (2 * (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) * (d : Rat) * (epsDen : Rat)) =
        2 * (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) * (d : Rat) := by
      have hc : (1 / (epsDen : Rat)) * (epsDen : Rat) = 1 := Rat.div_mul_cancel (by grind)
      grind
    apply Classical.byContradiction
    intro hnot
    have := Rat.mul_nonneg
      (show 0 ≤ rosenfeldDirect ((qn : Rat) / (qd : Rat)) wStar - 1 / (epsDen : Rat) by grind)
      (Rat.le_of_lt hden_pos)
    grind
  have hP_ge : 1 / (epsDen : Rat) ≤ rosenfeldDirect ((qn : Rat) / (qd : Rat)) (wStar - 1) := by
    have hspec := nbTieNumDen_spec qn qd (wStar - 1 + 1) hqd
    generalize hnd : nbTieNumDen qn qd (wStar - 1 + 1) = nd at hspec hge
    rcases nd with ⟨n, d⟩
    rcases hspec with ⟨hd_pos, hdiv⟩
    have hros := rosenfeldDirect_eq_nbTie ((qn : Rat) / (qd : Rat)) (by grind) (wStar - 1)
    rw [← hdiv] at hros
    have hge_r : ((1 * (2 * ((qd : Int) - (qn : Int))) * d : Int) : Rat) ≤
        ((n * (qd : Int) * epsDen : Int) : Rat) := Rat.intCast_le_intCast.mpr hge
    have hlhs_r : ((n * (qd : Int) * epsDen : Int) : Rat) = (n : Rat) * (qd : Rat) * (epsDen : Rat) := by
      rw [Rat.intCast_mul, Rat.intCast_mul]; rfl
    have hrhs_r : ((1 * (2 * ((qd : Int) - (qn : Int))) * d : Int) : Rat) =
        2 * (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) * (d : Rat) := by
      rw [Rat.intCast_mul, Rat.intCast_mul, h2p_eq]; grind
    rw [hlhs_r, hrhs_r] at hge_r
    have hden_pos : 0 < 2 * (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) * (d : Rat) * (epsDen : Rat) :=
      Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hp_pos hqd_pos) hd_pos) heps_pos
    have h1 : rosenfeldDirect ((qn : Rat) / (qd : Rat)) (wStar - 1) *
        (2 * (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) * (d : Rat) * (epsDen : Rat)) =
        (n : Rat) * (qd : Rat) * (epsDen : Rat) := by
      calc _ = (2 * (1 - (qn : Rat) / (qd : Rat)) * rosenfeldDirect ((qn : Rat) / (qd : Rat)) (wStar - 1)) *
              (d : Rat) * (qd : Rat) * (epsDen : Rat) := by grind
        _ = (n : Rat) / (d : Rat) * (d : Rat) * (qd : Rat) * (epsDen : Rat) := by rw [hros]
        _ = _ := by rw [Rat.div_mul_cancel (by grind)]
    have h2 : (1 / (epsDen : Rat)) *
        (2 * (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) * (d : Rat) * (epsDen : Rat)) =
        2 * (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) * (d : Rat) := by
      have hc : (1 / (epsDen : Rat)) * (epsDen : Rat) = 1 := Rat.div_mul_cancel (by grind)
      grind
    apply Classical.byContradiction
    intro hnot
    have := Rat.mul_pos
      (show 0 < 1 / (epsDen : Rat) - rosenfeldDirect ((qn : Rat) / (qd : Rat)) (wStar - 1) by grind)
      hden_pos
    grind
  intro z
  constructor
  · intro hlt_z
    apply Classical.byContradiction
    intro hnot
    by_cases heq : z = wStar - 1
    · rw [heq] at hlt_z; grind
    · have := rosenfeldDirect_strict_anti hq0 hqhalf (show z < wStar - 1 by omega)
      grind
  · intro hge_z
    by_cases heq : z = wStar
    · rw [heq]; exact hP_lt
    · have := rosenfeldDirect_strict_anti hq0 hqhalf (show wStar < z by omega)
      grind

/-- All 24 threshold rows `(qn, qd, z_nb_tie, z_ros, eps_den)` covering all 48 values in Table 1. -/
def thresholdTable : List (Nat × Nat × Nat × Nat × Int) := [
  (1, 10, 6, 4, 1000), (1, 10, 12, 11, 1000000), (1, 10, 19, 17, 1000000000),
  (3, 20, 9, 7, 1000), (3, 20, 19, 17, 1000000), (3, 20, 28, 27, 1000000000),
  (1, 5, 13, 11, 1000), (1, 5, 28, 26, 1000000), (1, 5, 43, 41, 1000000000),
  (1, 4, 20, 17, 1000), (1, 4, 42, 40, 1000000), (1, 4, 66, 63, 1000000000),
  (3, 10, 32, 29, 1000), (3, 10, 69, 67, 1000000), (3, 10, 108, 105, 1000000000),
  (7, 20, 58, 55, 1000), (7, 20, 128, 124, 1000000), (7, 20, 199, 195, 1000000000),
  (2, 5, 133, 128, 1000), (2, 5, 294, 289, 1000000), (2, 5, 458, 453, 1000000000),
  (9, 20, 539, 530, 1000), (9, 20, 1191, 1181, 1000000), (9, 20, 1858, 1847, 1000000000)]

private theorem thresholdTable_checks :
    thresholdTable.all (fun (qn, qd, z, w, eps) =>
      decide (0 < qn) && decide (2 * qn < qd) && decide (0 < z) && decide (0 < w) &&
      decide (0 < eps) && thresholdPair qn qd z w eps) = true := by
  have hpair := all_threshold_pairs
  simp only [thresholdTable, List.all_cons, List.all_nil, Bool.and_true]
  simp only [allThresholds, List.all_cons, List.all_nil, id_eq, Bool.and_true] at hpair
  simp only [Bool.and_eq_true] at hpair ⊢
  rcases hpair with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12,
                     p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24⟩
  refine ⟨⟨by decide, p1⟩, ⟨by decide, p2⟩, ⟨by decide, p3⟩, ⟨by decide, p4⟩,
          ⟨by decide, p5⟩, ⟨by decide, p6⟩, ⟨by decide, p7⟩, ⟨by decide, p8⟩,
          ⟨by decide, p9⟩, ⟨by decide, p10⟩, ⟨by decide, p11⟩, ⟨by decide, p12⟩,
          ⟨by decide, p13⟩, ⟨by decide, p14⟩, ⟨by decide, p15⟩, ⟨by decide, p16⟩,
          ⟨by decide, p17⟩, ⟨by decide, p18⟩, ⟨by decide, p19⟩, ⟨by decide, p20⟩,
          ⟨by decide, p21⟩, ⟨by decide, p22⟩, ⟨by decide, p23⟩, ⟨by decide, p24⟩⟩

/-- Global Minimality Theorem for ALL 48 zero-delay confirmation thresholds in Table 1:
    For EVERY row `(q, z*_tie, z*_ros, ε)` in `thresholdTable` and EVERY `z : Nat`,
    `nbTieDirect q z < ε ↔ z ≥ z*_tie` AND `rosenfeldDirect q z < ε ↔ z ≥ z*_ros`. -/
theorem all_48_thresholds_globally_minimal :
    ∀ row ∈ thresholdTable,
      let (qn, qd, zStar, wStar, epsDen) := row
      (∀ z : Nat, nbTieDirect ((qn : Rat) / (qd : Rat)) z < 1 / (epsDen : Rat) ↔ zStar ≤ z) ∧
      (∀ z : Nat, rosenfeldDirect ((qn : Rat) / (qd : Rat)) z < 1 / (epsDen : Rat) ↔ wStar ≤ z) := by
  intro row hmem
  have hchk := List.all_eq_true.mp thresholdTable_checks row hmem
  rcases row with ⟨qn, qd, zStar, wStar, epsDen⟩
  simp only [thresholdPair, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hqn, hq1⟩, hz⟩, hw⟩, heps⟩, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
  exact ⟨nbTie_global_min_of_pair hqn hq1 hz heps h1 h2,
         rosenfeld_global_min_of_pair hqn hq1 hw heps h3 h4⟩

/-! ### Part 3: Axiom-Free Certified Exponential Bounds & Satoshi Poisson Audit (All 8 Rows) -/

/-- Any function `E : Rat → Rat` satisfying the two defining exponential properties:
    the addition law `E(x + y) = E(x) * E(y)` and the tangent inequality `1 + x ≤ E(x)`.
    No axioms are introduced: theorems are universally quantified over all such `E`. -/
structure IsExp (E : Rat → Rat) : Prop where
  add : ∀ x y : Rat, E (x + y) = E x * E y
  tangent : ∀ x : Rat, 1 + x ≤ E x

theorem IsExp.zero {E : Rat → Rat} (hE : IsExp E) : E 0 = 1 := by
  have h1 : E 0 = E 0 * E 0 := by
    have := hE.add 0 0
    have hz : (0 : Rat) + 0 = 0 := by grind
    rw [hz] at this
    exact this
  have hpos : 1 ≤ E 0 := by
    have := hE.tangent 0
    grind
  grind

theorem IsExp.mul_neg {E : Rat → Rat} (hE : IsExp E) (x : Rat) : E x * E (-x) = 1 := by
  have := hE.add x (-x)
  have hz : x + (-x) = 0 := by grind
  rw [hz, hE.zero] at this
  exact this.symm

theorem IsExp.pos {E : Rat → Rat} (hE : IsExp E) (x : Rat) : 0 < E x := by
  have hhalf : E x = E (x / 2) * E (x / 2) := by
    have := hE.add (x / 2) (x / 2)
    have hsum : x / 2 + x / 2 = x := by grind
    rw [hsum] at this
    exact this
  have hne : E (x / 2) ≠ 0 := by
    intro h0
    have := hE.mul_neg (x / 2)
    rw [h0] at this
    grind
  rw [hhalf]
  by_cases hp : 0 < E (x / 2)
  · exact Rat.mul_pos hp hp
  · have hn : 0 < -E (x / 2) := by grind
    have := Rat.mul_pos hn hn
    grind

theorem IsExp.pow_nat {E : Rat → Rat} (hE : IsExp E) (x : Rat) (n : Nat) :
    E ((n : Rat) * x) = (E x) ^ n := by
  induction n with
  | zero =>
    rw [Rat.pow_zero]
    have : ((0 : Nat) : Rat) * x = 0 := by grind
    rw [this, hE.zero]
  | succ n ih =>
    rw [Rat.pow_succ, ← ih]
    have h1 : (((n + 1 : Nat) : Rat) * x) = (n : Rat) * x + x := by
      rw [Rat.natCast_add]; grind
    rw [h1, hE.add]

theorem IsExp.pow_two {E : Rat → Rat} (hE : IsExp E) (x : Rat) (k : Nat) :
    E x = (E (x / ((2 ^ k : Nat) : Rat))) ^ (2 ^ k) := by
  have hne : ((2 ^ k : Nat) : Rat) ≠ 0 := by
    have := rat_natCast_pos (Nat.two_pow_pos k); grind
  have h1 := hE.pow_nat (x / ((2 ^ k : Nat) : Rat)) (2 ^ k)
  have h2 : ((2 ^ k : Nat) : Rat) * (x / ((2 ^ k : Nat) : Rat)) = x := by
    rw [Rat.mul_comm, Rat.div_mul_cancel hne]
  rw [h2] at h1
  exact h1

/-- Tail-recursive fixed-point rounded squaring (lower bound): `sqLo S a k / S ≤ (a / S)^(2^k)`.
    Tail recursion guarantees O(k) kernel reduction with zero call-by-name duplication. -/
def sqLo (S : Nat) : Nat → Nat → Nat
  | a, 0 => a
  | a, k + 1 => sqLo S ((a * a) / S) k

/-- Tail-recursive fixed-point rounded squaring (upper bound): `(a / S)^(2^k) ≤ sqHi S a k / S`. -/
def sqHi (S : Nat) : Nat → Nat → Nat
  | a, 0 => a
  | a, k + 1 => sqHi S ((a * a + S - 1) / S) k

theorem nat_div_le_rat (m S : Nat) (hS : 0 < S) :
    ((m / S : Nat) : Rat) ≤ (m : Rat) / (S : Rat) := by
  have h1 : (m / S) * S ≤ m := Nat.div_mul_le_self m S
  have h2 : ((m / S : Nat) : Rat) * (S : Rat) ≤ (m : Rat) := by
    rw [← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr h1
  exact (rat_le_div_iff (rat_natCast_pos hS)).mpr h2

theorem rat_le_nat_ceil_div (m S : Nat) (hS : 0 < S) :
    (m : Rat) / (S : Rat) ≤ (((m + S - 1) / S : Nat) : Rat) := by
  have h1 : m ≤ ((m + S - 1) / S) * S := by
    have hdm := Nat.div_add_mod (m + S - 1) S
    have hmod := Nat.mod_lt (m + S - 1) hS
    have hm : S * ((m + S - 1) / S) = ((m + S - 1) / S) * S := Nat.mul_comm _ _
    omega
  have h2 : (m : Rat) ≤ (((m + S - 1) / S : Nat) : Rat) * (S : Rat) := by
    rw [← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr h1
  exact (rat_div_le_iff (rat_natCast_pos hS)).mpr h2

theorem sqLo_le (S a k : Nat) (hS : 0 < S) :
    ((sqLo S a k : Rat) / (S : Rat)) ≤ ((a : Rat) / (S : Rat)) ^ (2 ^ k) := by
  have hS_pos : (0 : Rat) < (S : Rat) := rat_natCast_pos hS
  induction k generalizing a with
  | zero =>
    simp only [sqLo, Nat.pow_zero]
    rw [Rat.pow_succ, Rat.pow_zero]; grind
  | succ k ih =>
    simp only [sqLo]
    have h1 := ih ((a * a) / S)
    have hstep1 := nat_div_le_rat (a * a) S hS
    have hstep2 : (((a * a) / S : Nat) : Rat) / (S : Rat) ≤
        ((a : Rat) / (S : Rat)) * ((a : Rat) / (S : Rat)) := by
      have hd := rat_div_le_div_of_pos hstep1 hS_pos
      have hrhs : ((a * a : Nat) : Rat) / (S : Rat) / (S : Rat) =
          ((a : Rat) / (S : Rat)) * ((a : Rat) / (S : Rat)) := by
        rw [Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def]; grind
      rw [hrhs] at hd
      exact hd
    have hpow := rat_pow_le_pow (rat_div_nonneg (rat_natCast_nonneg _) hS_pos) hstep2 (2 ^ k)
    have hmul : (((a : Rat) / (S : Rat)) * ((a : Rat) / (S : Rat))) ^ (2 ^ k) =
        ((a : Rat) / (S : Rat)) ^ (2 ^ (k + 1)) := by
      rw [rat_mul_pow, ← rat_pow_add]
      have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by omega
      rw [this]
    rw [hmul] at hpow
    exact Rat.le_trans h1 hpow

theorem le_sqHi (S a k : Nat) (hS : 0 < S) :
    ((a : Rat) / (S : Rat)) ^ (2 ^ k) ≤ ((sqHi S a k : Rat) / (S : Rat)) := by
  have hS_pos : (0 : Rat) < (S : Rat) := rat_natCast_pos hS
  induction k generalizing a with
  | zero =>
    simp only [sqHi, Nat.pow_zero]
    rw [Rat.pow_succ, Rat.pow_zero]; grind
  | succ k ih =>
    simp only [sqHi]
    have h1 := ih ((a * a + S - 1) / S)
    have hstep1 := rat_le_nat_ceil_div (a * a) S hS
    have hstep2 : ((a : Rat) / (S : Rat)) * ((a : Rat) / (S : Rat)) ≤
        (((a * a + S - 1) / S : Nat) : Rat) / (S : Rat) := by
      have hd := rat_div_le_div_of_pos hstep1 hS_pos
      have hlhs : ((a * a : Nat) : Rat) / (S : Rat) / (S : Rat) =
          ((a : Rat) / (S : Rat)) * ((a : Rat) / (S : Rat)) := by
        rw [Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def]; grind
      rw [hlhs] at hd
      exact hd
    have hnn := rat_div_nonneg (rat_natCast_nonneg a) hS_pos
    have hpow := rat_pow_le_pow (Rat.mul_nonneg hnn hnn) hstep2 (2 ^ k)
    have hmul : (((a : Rat) / (S : Rat)) * ((a : Rat) / (S : Rat))) ^ (2 ^ k) =
        ((a : Rat) / (S : Rat)) ^ (2 ^ (k + 1)) := by
      rw [rat_mul_pow, ← rat_pow_add]
      have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by omega
      rw [this]
    rw [hmul] at hpow
    exact Rat.le_trans hpow h1

/-- Certified fixed-point lower bound `expPosLo S k xn xd / S ≤ E (xn / xd)`. -/
def expPosLo (S k xn xd : Nat) : Nat :=
  let a := S + (S * xn) / (xd * 2 ^ k)
  sqLo S a k

/-- Certified fixed-point upper bound `E (xn / xd) ≤ expPosHi S k xn xd / S`. -/
def expPosHi (S k xn xd : Nat) : Nat :=
  let den := xd * 2 ^ k - xn
  let a := (S * (xd * 2 ^ k) + den - 1) / den
  sqHi S a k

theorem expPosLo_le {E : Rat → Rat} (hE : IsExp E) (S k xn xd : Nat)
    (hS : 0 < S) (hxd : 0 < xd) :
    ((expPosLo S k xn xd : Rat) / (S : Rat)) ≤ E ((xn : Rat) / (xd : Rat)) := by
  unfold expPosLo
  have hS_pos : (0 : Rat) < (S : Rat) := rat_natCast_pos hS
  have hxd_pos : (0 : Rat) < (xd : Rat) := rat_natCast_pos hxd
  have h2k_pos : (0 : Rat) < ((2 ^ k : Nat) : Rat) := rat_natCast_pos (Nat.two_pow_pos k)
  have h1 := sqLo_le S (S + (S * xn) / (xd * 2 ^ k)) k hS
  have hstep : ((S + (S * xn) / (xd * 2 ^ k) : Nat) : Rat) / (S : Rat) ≤
      1 + ((xn : Rat) / (xd : Rat)) / ((2 ^ k : Nat) : Rat) := by
    have hden_pos : 0 < xd * 2 ^ k := Nat.mul_pos hxd (Nat.two_pow_pos k)
    have hdiv := nat_div_le_rat (S * xn) (xd * 2 ^ k) hden_pos
    have hdivS := rat_div_le_div_of_pos hdiv hS_pos
    have hS_ne : (S : Rat) ≠ 0 := by grind
    have hadd : ((S + (S * xn) / (xd * 2 ^ k) : Nat) : Rat) / (S : Rat) =
        1 + (((S * xn) / (xd * 2 ^ k) : Nat) : Rat) / (S : Rat) := by
      rw [Rat.natCast_add, Rat.div_def, Rat.div_def]
      have hc : (S : Rat) * (S : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hS_ne
      grind
    have hrhs : ((S * xn : Nat) : Rat) / ((xd * 2 ^ k : Nat) : Rat) / (S : Rat) =
        ((xn : Rat) / (xd : Rat)) / ((2 ^ k : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_mul]
      have hden_ne : (xd : Rat) * ((2 ^ k : Nat) : Rat) ≠ 0 := by
        have := Rat.mul_pos hxd_pos h2k_pos; grind
      have hc1 : (S : Rat) * (xn : Rat) / ((xd : Rat) * ((2 ^ k : Nat) : Rat)) / (S : Rat) *
          ((S : Rat) * ((xd : Rat) * ((2 ^ k : Nat) : Rat))) = (S : Rat) * (xn : Rat) := by
        calc _ = ((S : Rat) * (xn : Rat) / ((xd : Rat) * ((2 ^ k : Nat) : Rat)) / (S : Rat) * (S : Rat)) *
                ((xd : Rat) * ((2 ^ k : Nat) : Rat)) := by grind
          _ = (S : Rat) * (xn : Rat) / ((xd : Rat) * ((2 ^ k : Nat) : Rat)) *
                ((xd : Rat) * ((2 ^ k : Nat) : Rat)) := by rw [Rat.div_mul_cancel hS_ne]
          _ = _ := Rat.div_mul_cancel hden_ne
      have hc2 : ((xn : Rat) / (xd : Rat)) / ((2 ^ k : Nat) : Rat) *
          ((S : Rat) * ((xd : Rat) * ((2 ^ k : Nat) : Rat))) = (S : Rat) * (xn : Rat) := by
        calc _ = (S : Rat) * ((((xn : Rat) / (xd : Rat)) / ((2 ^ k : Nat) : Rat) * ((2 ^ k : Nat) : Rat)) * (xd : Rat)) := by grind
          _ = (S : Rat) * (((xn : Rat) / (xd : Rat)) * (xd : Rat)) := by rw [Rat.div_mul_cancel (by grind)]
          _ = (S : Rat) * (xn : Rat) := by rw [Rat.div_mul_cancel (by grind)]
      have hne_all : (S : Rat) * ((xd : Rat) * ((2 ^ k : Nat) : Rat)) ≠ 0 := by
        have := Rat.mul_pos hS_pos (Rat.mul_pos hxd_pos h2k_pos); grind
      grind
    rw [hadd]
    rw [hrhs] at hdivS
    grind
  have htan := hE.tangent (((xn : Rat) / (xd : Rat)) / ((2 ^ k : Nat) : Rat))
  have hbase := Rat.le_trans hstep htan
  have hpow := rat_pow_le_pow (rat_div_nonneg (rat_natCast_nonneg _) hS_pos) hbase (2 ^ k)
  rw [← hE.pow_two ((xn : Rat) / (xd : Rat)) k] at hpow
  exact Rat.le_trans h1 hpow

theorem le_expPosHi {E : Rat → Rat} (hE : IsExp E) (S k xn xd : Nat)
    (hS : 0 < S) (hxd : 0 < xd) (hlt : xn < xd * 2 ^ k) :
    E ((xn : Rat) / (xd : Rat)) ≤ ((expPosHi S k xn xd : Rat) / (S : Rat)) := by
  unfold expPosHi
  have hS_pos : (0 : Rat) < (S : Rat) := rat_natCast_pos hS
  have hxd_pos : (0 : Rat) < (xd : Rat) := rat_natCast_pos hxd
  have h2k_pos : (0 : Rat) < ((2 ^ k : Nat) : Rat) := rat_natCast_pos (Nat.two_pow_pos k)
  have hden_pos : 0 < xd * 2 ^ k - xn := by omega
  have hden_rpos : (0 : Rat) < ((xd * 2 ^ k - xn : Nat) : Rat) := rat_natCast_pos hden_pos
  have hnum_rpos : (0 : Rat) < ((xd * 2 ^ k : Nat) : Rat) := rat_natCast_pos (Nat.mul_pos hxd (Nat.two_pow_pos k))
  have h1 := le_sqHi S ((S * (xd * 2 ^ k) + (xd * 2 ^ k - xn) - 1) / (xd * 2 ^ k - xn)) k hS
  let u : Rat := ((xn : Rat) / (xd : Rat)) / ((2 ^ k : Nat) : Rat)
  have hu_mul : u * ((xd * 2 ^ k : Nat) : Rat) = (xn : Rat) := by
    rw [Rat.natCast_mul]
    calc u * ((xd : Rat) * ((2 ^ k : Nat) : Rat))
        = ((((xn : Rat) / (xd : Rat)) / ((2 ^ k : Nat) : Rat)) * ((2 ^ k : Nat) : Rat)) * (xd : Rat) := by grind
      _ = ((xn : Rat) / (xd : Rat)) * (xd : Rat) := by rw [Rat.div_mul_cancel (by grind)]
      _ = (xn : Rat) := Rat.div_mul_cancel (by grind)
  have hu_eq : 1 - u = ((xd * 2 ^ k - xn : Nat) : Rat) / ((xd * 2 ^ k : Nat) : Rat) := by
    have hsub := rat_natCast_sub (show xn ≤ xd * 2 ^ k by omega)
    have hne : ((xd * 2 ^ k : Nat) : Rat) ≠ 0 := by grind
    have hc : (1 - u) * ((xd * 2 ^ k : Nat) : Rat) = ((xd * 2 ^ k - xn : Nat) : Rat) := by grind
    rw [← hc, Rat.mul_div_cancel hne]
  have hEu_le : E u ≤ ((xd * 2 ^ k : Nat) : Rat) / ((xd * 2 ^ k - xn : Nat) : Rat) := by
    have htan := hE.tangent (-u)
    have hmul := hE.mul_neg u
    have hprod : E u * (1 - u) ≤ 1 := by
      have hp := Rat.mul_nonneg (Rat.le_of_lt (hE.pos u)) (show 0 ≤ E (-u) - (1 - u) by grind)
      grind
    rw [hu_eq] at hprod
    have hEu_mul : E u * ((xd * 2 ^ k - xn : Nat) : Rat) ≤ ((xd * 2 ^ k : Nat) : Rat) := by
      have hm := Rat.mul_nonneg
        (show 0 ≤ 1 - E u * (((xd * 2 ^ k - xn : Nat) : Rat) / ((xd * 2 ^ k : Nat) : Rat)) by grind)
        (Rat.le_of_lt hnum_rpos)
      have hc : E u * (((xd * 2 ^ k - xn : Nat) : Rat) / ((xd * 2 ^ k : Nat) : Rat)) *
          ((xd * 2 ^ k : Nat) : Rat) = E u * ((xd * 2 ^ k - xn : Nat) : Rat) := by
        calc _ = E u * ((((xd * 2 ^ k - xn : Nat) : Rat) / ((xd * 2 ^ k : Nat) : Rat)) *
                  ((xd * 2 ^ k : Nat) : Rat)) := by grind
          _ = _ := by rw [Rat.div_mul_cancel (by grind)]
      grind
    exact (rat_le_div_iff hden_rpos).mpr hEu_mul
  have hceil := rat_le_nat_ceil_div (S * (xd * 2 ^ k)) (xd * 2 ^ k - xn) hden_pos
  have hceilS := rat_div_le_div_of_pos hceil hS_pos
  have hlhs : ((S * (xd * 2 ^ k) : Nat) : Rat) / ((xd * 2 ^ k - xn : Nat) : Rat) / (S : Rat) =
      ((xd * 2 ^ k : Nat) : Rat) / ((xd * 2 ^ k - xn : Nat) : Rat) := by
    rw [Rat.natCast_mul]
    have hS_ne : (S : Rat) ≠ 0 := by grind
    have hd_ne : ((xd * 2 ^ k - xn : Nat) : Rat) ≠ 0 := by grind
    have hne_all : (S : Rat) * ((xd * 2 ^ k - xn : Nat) : Rat) ≠ 0 := by
      have := Rat.mul_pos hS_pos hden_rpos; grind
    have hc1 : (S : Rat) * ((xd * 2 ^ k : Nat) : Rat) / ((xd * 2 ^ k - xn : Nat) : Rat) / (S : Rat) *
        ((S : Rat) * ((xd * 2 ^ k - xn : Nat) : Rat)) = (S : Rat) * ((xd * 2 ^ k : Nat) : Rat) := by
      calc _ = ((S : Rat) * ((xd * 2 ^ k : Nat) : Rat) / ((xd * 2 ^ k - xn : Nat) : Rat) / (S : Rat) * (S : Rat)) *
              ((xd * 2 ^ k - xn : Nat) : Rat) := by grind
        _ = (S : Rat) * ((xd * 2 ^ k : Nat) : Rat) / ((xd * 2 ^ k - xn : Nat) : Rat) *
              ((xd * 2 ^ k - xn : Nat) : Rat) := by rw [Rat.div_mul_cancel hS_ne]
        _ = _ := Rat.div_mul_cancel hd_ne
    have hc2 : ((xd * 2 ^ k : Nat) : Rat) / ((xd * 2 ^ k - xn : Nat) : Rat) *
        ((S : Rat) * ((xd * 2 ^ k - xn : Nat) : Rat)) = (S : Rat) * ((xd * 2 ^ k : Nat) : Rat) := by
      calc _ = (S : Rat) * (((xd * 2 ^ k : Nat) : Rat) / ((xd * 2 ^ k - xn : Nat) : Rat) *
              ((xd * 2 ^ k - xn : Nat) : Rat)) := by grind
        _ = _ := by rw [Rat.div_mul_cancel hd_ne]
    grind
  rw [hlhs] at hceilS
  have hbase := Rat.le_trans hEu_le hceilS
  have hpow := rat_pow_le_pow (Rat.le_of_lt (hE.pos u)) hbase (2 ^ k)
  rw [← hE.pow_two ((xn : Rat) / (xd : Rat)) k] at hpow
  exact Rat.le_trans hpow h1

/-! #### Exact Satoshi Poisson Formula and Machine-Checked Audit of All 8 Rows -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact Satoshi (2008, Section 11) Poisson formula (Eq. (2)):
    `P_Satoshi(E, q, z) = 1 - E(-λ) * ∑_{k=0}^{z} (λ^k / k!) * (1 - r^(z - k))`,
    where `r = q / (1 - q)` and `λ = z * r`. -/
def satoshiSum (q : Rat) (z : Nat) : Rat :=
  let r := q / (1 - q)
  let lam := (z : Rat) * r
  sumUp (fun k => (lam ^ k / (fact k : Rat)) * (1 - r ^ (z - k))) (z + 1)

def pSatoshi (E : Rat → Rat) (q : Rat) (z : Nat) : Rat :=
  let lam := (z : Rat) * (q / (1 - q))
  1 - E (-lam) * satoshiSum q z

def satoshiLoop (qn z pn lamN : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, k, term, acc =>
    let pPow := pn ^ (z - k)
    let qPow := qn ^ (z - k)
    acc + (term * (pPow - qPow)) / pPow
  | rem + 1, k, term, acc =>
    let pPow := pn ^ (z - k)
    let qPow := qn ^ (z - k)
    let acc' := acc + (term * (pPow - qPow)) / pPow
    let k' := k + 1
    let term' := (term * lamN) / (pn * k')
    satoshiLoop qn z pn lamN rem k' term' acc'

/-- Fast certified fixed-point lower bound on `satoshiSum (qn / qd) z` in units of `1 / S`. -/
def satoshiSumLo (S qn qd z : Nat) : Nat :=
  let pn := qd - qn
  satoshiLoop qn z pn (z * qn) z 0 S 0

private theorem fact_pos (k : Nat) : 0 < fact k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

private theorem satoshi_term_loop_le (S qn qd z : Nat) (hq : 2 * qn < qd) (hS : 0 < S) :
    let pn := qd - qn
    let r : Rat := ((qn : Rat) / (qd : Rat)) / (1 - (qn : Rat) / (qd : Rat))
    let lam : Rat := (z : Rat) * r
    ∀ (rem k term acc : Nat),
      z - k = rem → k ≤ z →
      (term : Rat) / (S : Rat) ≤ lam ^ k / (fact k : Rat) →
      (acc : Rat) / (S : Rat) ≤ sumUp (fun j => (lam ^ j / (fact j : Rat)) * (1 - r ^ (z - j))) k →
      ((satoshiLoop qn z pn (z * qn) rem k term acc : Nat) : Rat) / (S : Rat) ≤
        sumUp (fun j => (lam ^ j / (fact j : Rat)) * (1 - r ^ (z - j))) (z + 1) := by
  intro pn r lam
  have hpn_pos : 0 < pn := by omega
  have hqd_pos : 0 < qd := by omega
  have hS_pos : (0 : Rat) < (S : Rat) := rat_natCast_pos hS
  have hpn_rpos : (0 : Rat) < (pn : Rat) := rat_natCast_pos hpn_pos
  have hqd_rpos : (0 : Rat) < (qd : Rat) := rat_natCast_pos hqd_pos
  have hr_eq : r = (qn : Rat) / (pn : Rat) := by
    have h1 : 1 - (qn : Rat) / (qd : Rat) = (pn : Rat) / (qd : Rat) := by
      have hsub := rat_natCast_sub (show qn ≤ qd by omega)
      have hc : (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) = (pn : Rat) := by
        have hq := Rat.div_mul_cancel (a := (qn : Rat)) (b := (qd : Rat)) (by grind)
        grind
      rw [← hc, Rat.mul_div_cancel (by grind)]
    simp only [r]
    rw [h1]
    have hne : (pn : Rat) / (qd : Rat) ≠ 0 := by
      have := rat_div_pos hpn_rpos hqd_rpos; grind
    have hc1 : ((qn : Rat) / (qd : Rat)) / ((pn : Rat) / (qd : Rat)) * (pn : Rat) = (qn : Rat) := by
      have hp : (pn : Rat) = ((pn : Rat) / (qd : Rat)) * (qd : Rat) := (Rat.div_mul_cancel (by grind)).symm
      calc _ = (((qn : Rat) / (qd : Rat)) / ((pn : Rat) / (qd : Rat)) * ((pn : Rat) / (qd : Rat))) * (qd : Rat) := by
              rw [hp]; grind
        _ = ((qn : Rat) / (qd : Rat)) * (qd : Rat) := by rw [Rat.div_mul_cancel hne]
        _ = (qn : Rat) := Rat.div_mul_cancel (by grind)
    calc ((qn : Rat) / (qd : Rat)) / ((pn : Rat) / (qd : Rat))
        = (((qn : Rat) / (qd : Rat)) / ((pn : Rat) / (qd : Rat)) * (pn : Rat)) / (pn : Rat) :=
            (Rat.mul_div_cancel (by grind)).symm
      _ = (qn : Rat) / (pn : Rat) := by rw [hc1]
  have hlam_eq : lam = ((z * qn : Nat) : Rat) / (pn : Rat) := by
    simp only [lam, hr_eq, Rat.natCast_mul, Rat.div_def]; grind
  intro rem
  induction rem with
  | zero =>
    intro k term acc hrem hkz hterm hacc
    have hk_eq : k = z := by omega
    subst hk_eq
    simp only [satoshiLoop, Nat.sub_self, Nat.pow_zero]
    simp only [sumUp, Nat.sub_self, Rat.pow_zero]
    have hzero : (term * (1 - 1)) / 1 = 0 := by simp
    rw [hzero, Nat.add_zero]
    grind
  | succ rem ih =>
    intro k term acc hrem hkz hterm hacc
    simp only [satoshiLoop]
    have hp_pow_pos : 0 < pn ^ (z - k) := Nat.pow_pos hpn_pos
    have hp_pow_rpos : (0 : Rat) < ((pn ^ (z - k) : Nat) : Rat) := rat_natCast_pos hp_pow_pos
    have hq_le_p : qn ^ (z - k) ≤ pn ^ (z - k) := Nat.pow_le_pow_left (by omega) _
    have hfactor : ((pn ^ (z - k) - qn ^ (z - k) : Nat) : Rat) / ((pn ^ (z - k) : Nat) : Rat) =
        1 - r ^ (z - k) := by
      have hsub := rat_natCast_sub hq_le_p
      rw [hr_eq, rat_div_pow _ _ (by grind), ← rat_natCast_pow, ← rat_natCast_pow]
      have hc : (1 - ((qn ^ (z - k) : Nat) : Rat) / ((pn ^ (z - k) : Nat) : Rat)) *
          ((pn ^ (z - k) : Nat) : Rat) = ((pn ^ (z - k) - qn ^ (z - k) : Nat) : Rat) := by
        have hq := Rat.div_mul_cancel (a := ((qn ^ (z - k) : Nat) : Rat))
          (b := ((pn ^ (z - k) : Nat) : Rat)) (by grind)
        grind
      rw [← hc, Rat.mul_div_cancel (by grind)]
    have hcontrib_le : (((term * (pn ^ (z - k) - qn ^ (z - k))) / (pn ^ (z - k)) : Nat) : Rat) / (S : Rat) ≤
        (lam ^ k / (fact k : Rat)) * (1 - r ^ (z - k)) := by
      have hd1 := nat_div_le_rat (term * (pn ^ (z - k) - qn ^ (z - k))) (pn ^ (z - k)) hp_pow_pos
      have hhd : ((term * (pn ^ (z - k) - qn ^ (z - k)) : Nat) : Rat) / ((pn ^ (z - k) : Nat) : Rat) =
          (term : Rat) * (1 - r ^ (z - k)) := by
        rw [Rat.natCast_mul, ← hfactor, Rat.div_def, Rat.div_def]; grind
      rw [hhd] at hd1
      have h1 := rat_div_le_div_of_pos hd1 hS_pos
      have h1eq : (term : Rat) * (1 - r ^ (z - k)) / (S : Rat) = ((term : Rat) / (S : Rat)) * (1 - r ^ (z - k)) := by
        rw [Rat.div_def, Rat.div_def]; grind
      rw [h1eq] at h1
      have h1mr_nn : 0 ≤ 1 - r ^ (z - k) := by
        rw [← hfactor]; exact rat_div_nonneg (rat_natCast_nonneg _) hp_pow_rpos
      have h2 := Rat.mul_nonneg (show 0 ≤ lam ^ k / (fact k : Rat) - (term : Rat) / (S : Rat) by grind) h1mr_nn
      grind
    have hacc' : ((acc + (term * (pn ^ (z - k) - qn ^ (z - k))) / (pn ^ (z - k)) : Nat) : Rat) / (S : Rat) ≤
        sumUp (fun j => (lam ^ j / (fact j : Rat)) * (1 - r ^ (z - j))) (k + 1) := by
      rw [Rat.natCast_add]
      have hadd : ((acc : Rat) + (((term * (pn ^ (z - k) - qn ^ (z - k))) / (pn ^ (z - k)) : Nat) : Rat)) / (S : Rat) =
          (acc : Rat) / (S : Rat) + (((term * (pn ^ (z - k) - qn ^ (z - k))) / (pn ^ (z - k)) : Nat) : Rat) / (S : Rat) := by
        rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
      rw [hadd]
      simp only [sumUp]
      grind
    have hterm' : (((term * (z * qn)) / (pn * (k + 1)) : Nat) : Rat) / (S : Rat) ≤
        lam ^ (k + 1) / (fact (k + 1) : Rat) := by
      have hpk_pos : 0 < pn * (k + 1) := Nat.mul_pos hpn_pos (Nat.succ_pos k)
      have hpk_rpos : (0 : Rat) < ((pn * (k + 1) : Nat) : Rat) := rat_natCast_pos hpk_pos
      have hd1 := nat_div_le_rat (term * (z * qn)) (pn * (k + 1)) hpk_pos
      have hdivS := rat_div_le_div_of_pos hd1 hS_pos
      have hnext : lam ^ (k + 1) / (fact (k + 1) : Rat) =
          (lam ^ k / (fact k : Rat)) * (((z * qn : Nat) : Rat) / ((pn * (k + 1) : Nat) : Rat)) := by
        rw [Rat.pow_succ, hlam_eq]
        simp only [fact]
        rw [Rat.natCast_mul, Rat.natCast_mul]
        have hf_pos : (0 : Rat) < (fact k : Rat) := rat_natCast_pos (fact_pos k)
        have hk1_pos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
        have hden_ne : (pn : Rat) * (((k + 1 : Nat) : Rat) * (fact k : Rat)) ≠ 0 := by
          have := Rat.mul_pos hpn_rpos (Rat.mul_pos hk1_pos hf_pos); grind
        have hc1 : lam ^ k * (((z * qn : Nat) : Rat) / (pn : Rat)) /
            (((k + 1 : Nat) : Rat) * (fact k : Rat)) *
            ((pn : Rat) * (((k + 1 : Nat) : Rat) * (fact k : Rat))) =
            lam ^ k * ((z * qn : Nat) : Rat) := by
          calc _ = (lam ^ k * (((z * qn : Nat) : Rat) / (pn : Rat)) /
                  (((k + 1 : Nat) : Rat) * (fact k : Rat)) * (((k + 1 : Nat) : Rat) * (fact k : Rat))) * (pn : Rat) := by grind
            _ = lam ^ k * (((z * qn : Nat) : Rat) / (pn : Rat)) * (pn : Rat) := by
                  rw [Rat.div_mul_cancel (by have := Rat.mul_pos hk1_pos hf_pos; grind)]
            _ = lam ^ k * ((((z * qn : Nat) : Rat) / (pn : Rat)) * (pn : Rat)) := by grind
            _ = _ := by rw [Rat.div_mul_cancel (by grind)]
        have hc2 : (lam ^ k / (fact k : Rat)) * (((z * qn : Nat) : Rat) / ((pn : Rat) * ((k + 1 : Nat) : Rat))) *
            ((pn : Rat) * (((k + 1 : Nat) : Rat) * (fact k : Rat))) =
            lam ^ k * ((z * qn : Nat) : Rat) := by
          calc _ = ((lam ^ k / (fact k : Rat)) * (fact k : Rat)) *
                  ((((z * qn : Nat) : Rat) / ((pn : Rat) * ((k + 1 : Nat) : Rat))) * ((pn : Rat) * ((k + 1 : Nat) : Rat))) := by grind
            _ = lam ^ k * ((z * qn : Nat) : Rat) := by
                  rw [Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by have := Rat.mul_pos hpn_rpos hk1_pos; grind)]
        grind
      have hstep_eq : ((term * (z * qn) : Nat) : Rat) / ((pn * (k + 1) : Nat) : Rat) / (S : Rat) =
          ((term : Rat) / (S : Rat)) * (((z * qn : Nat) : Rat) / ((pn * (k + 1) : Nat) : Rat)) := by
        rw [Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def]; grind
      rw [hstep_eq] at hdivS
      rw [hnext]
      have hfac_nn := rat_div_nonneg (rat_natCast_nonneg (z * qn)) hpk_rpos
      have hm2 := Rat.mul_nonneg (show 0 ≤ lam ^ k / (fact k : Rat) - (term : Rat) / (S : Rat) by grind) hfac_nn
      grind
    exact ih (k + 1) ((term * (z * qn)) / (pn * (k + 1)))
      (acc + (term * (pn ^ (z - k) - qn ^ (z - k))) / (pn ^ (z - k)))
      (by omega) (by omega) hterm' hacc'

theorem satoshiSumLo_le (S qn qd z : Nat) (hS : 0 < S) (hq : 2 * qn < qd) :
    ((satoshiSumLo S qn qd z : Nat) : Rat) / (S : Rat) ≤
      satoshiSum ((qn : Rat) / (qd : Rat)) z := by
  unfold satoshiSumLo satoshiSum
  apply satoshi_term_loop_le S qn qd z hq hS z 0 S 0 (Nat.sub_zero z) (Nat.zero_le z)
  · simp only [fact, Rat.pow_zero]
    have hS_ne : (S : Rat) ≠ 0 := by have := rat_natCast_pos hS; grind
    have h1 : (S : Rat) / (S : Rat) = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ hS_ne]
    rw [h1]; grind
  · simp only [sumUp]
    change (0 : Rat) / (S : Rat) ≤ 0
    have : (0 : Rat) / (S : Rat) = 0 := by rw [Rat.div_def]; grind
    rw [this]; exact Rat.le_refl

/-- Sufficient pure-integer certificate checking `pSatoshi E (qn/qd) z < 1 / 1000`. -/
def checkSatoshiLt1e3 (S k qn qd z : Nat) : Bool :=
  let pn := qd - qn
  let lamN := z * qn
  decide (0 < S) && decide (2 * qn < qd) && decide (lamN < pn * 2 ^ k) &&
  decide (999 * expPosHi S k lamN pn < 1000 * satoshiSumLo S qn qd z)

theorem pSatoshi_lt_1e3_of_check {E : Rat → Rat} (hE : IsExp E) (S k qn qd z : Nat)
    (hchk : checkSatoshiLt1e3 S k qn qd z = true) :
    pSatoshi E ((qn : Rat) / (qd : Rat)) z < 1 / 1000 := by
  simp only [checkSatoshiLt1e3, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hS, hq⟩, hlt_lam⟩, hineq⟩
  have hpn_pos : 0 < qd - qn := by omega
  have hqd_pos : 0 < qd := by omega
  have hS_pos : (0 : Rat) < (S : Rat) := rat_natCast_pos hS
  have hpn_rpos : (0 : Rat) < ((qd - qn : Nat) : Rat) := rat_natCast_pos hpn_pos
  have hqd_rpos : (0 : Rat) < (qd : Rat) := rat_natCast_pos hqd_pos
  have hlam_eq : (z : Rat) * (((qn : Rat) / (qd : Rat)) / (1 - (qn : Rat) / (qd : Rat))) =
      ((z * qn : Nat) : Rat) / ((qd - qn : Nat) : Rat) := by
    have h1 : 1 - (qn : Rat) / (qd : Rat) = ((qd - qn : Nat) : Rat) / (qd : Rat) := by
      have hsub := rat_natCast_sub (show qn ≤ qd by omega)
      have hc : (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) = ((qd - qn : Nat) : Rat) := by
        have hq' := Rat.div_mul_cancel (a := (qn : Rat)) (b := (qd : Rat)) (by grind)
        grind
      rw [← hc, Rat.mul_div_cancel (by grind)]
    rw [h1]
    have hne : ((qd - qn : Nat) : Rat) / (qd : Rat) ≠ 0 := by
      have := rat_div_pos hpn_rpos hqd_rpos; grind
    have hr : ((qn : Rat) / (qd : Rat)) / (((qd - qn : Nat) : Rat) / (qd : Rat)) =
        (qn : Rat) / ((qd - qn : Nat) : Rat) := by
      have hp : ((qd - qn : Nat) : Rat) = (((qd - qn : Nat) : Rat) / (qd : Rat)) * (qd : Rat) :=
        (Rat.div_mul_cancel (by grind)).symm
      have hc1 : ((qn : Rat) / (qd : Rat)) / (((qd - qn : Nat) : Rat) / (qd : Rat)) *
          ((qd - qn : Nat) : Rat) = (qn : Rat) := by
        calc _ = (((qn : Rat) / (qd : Rat)) / (((qd - qn : Nat) : Rat) / (qd : Rat)) *
                (((qd - qn : Nat) : Rat) / (qd : Rat))) * (qd : Rat) := by rw [hp]; grind
          _ = ((qn : Rat) / (qd : Rat)) * (qd : Rat) := by rw [Rat.div_mul_cancel hne]
          _ = (qn : Rat) := Rat.div_mul_cancel (by grind)
      calc ((qn : Rat) / (qd : Rat)) / (((qd - qn : Nat) : Rat) / (qd : Rat))
          = (((qn : Rat) / (qd : Rat)) / (((qd - qn : Nat) : Rat) / (qd : Rat)) *
              ((qd - qn : Nat) : Rat)) / ((qd - qn : Nat) : Rat) := (Rat.mul_div_cancel (by grind)).symm
        _ = (qn : Rat) / ((qd - qn : Nat) : Rat) := by rw [hc1]
    rw [hr, Rat.natCast_mul, Rat.div_def, Rat.div_def]; grind
  have hexp := le_expPosHi hE S k (z * qn) (qd - qn) hS hpn_pos hlt_lam
  have hsum := satoshiSumLo_le S qn qd z hS hq
  have hineq_r : 999 * (((expPosHi S k (z * qn) (qd - qn) : Nat) : Rat) / (S : Rat)) <
      1000 * (((satoshiSumLo S qn qd z : Nat) : Rat) / (S : Rat)) := by
    have hnat : ((999 * expPosHi S k (z * qn) (qd - qn) : Nat) : Rat) <
        ((1000 * satoshiSumLo S qn qd z : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hineq
    have hd := rat_div_lt_div_of_pos hnat hS_pos
    rw [Rat.natCast_mul, Rat.natCast_mul] at hd
    have ha : (999 : Rat) * ((expPosHi S k (z * qn) (qd - qn) : Nat) : Rat) / (S : Rat) =
        999 * (((expPosHi S k (z * qn) (qd - qn) : Nat) : Rat) / (S : Rat)) := by
      rw [Rat.div_def, Rat.div_def]; grind
    have hb : (1000 : Rat) * ((satoshiSumLo S qn qd z : Nat) : Rat) / (S : Rat) =
        1000 * (((satoshiSumLo S qn qd z : Nat) : Rat) / (S : Rat)) := by
      rw [Rat.div_def, Rat.div_def]; grind
    grind
  have hcomb : 999 * E (((z * qn : Nat) : Rat) / ((qd - qn : Nat) : Rat)) <
      1000 * satoshiSum ((qn : Rat) / (qd : Rat)) z := by grind
  unfold pSatoshi
  rw [hlam_eq]
  have heneg_pos := hE.pos (-(((z * qn : Nat) : Rat) / ((qd - qn : Nat) : Rat)))
  have hmul1 := hE.mul_neg (((z * qn : Nat) : Rat) / ((qd - qn : Nat) : Rat))
  have hscaled := Rat.mul_pos
    (show 0 < 1000 * satoshiSum ((qn : Rat) / (qd : Rat)) z -
        999 * E (((z * qn : Nat) : Rat) / ((qd - qn : Nat) : Rat)) by grind) heneg_pos
  have hsimp : 999 * E (((z * qn : Nat) : Rat) / ((qd - qn : Nat) : Rat)) *
      E (-(((z * qn : Nat) : Rat) / ((qd - qn : Nat) : Rat))) = 999 := by
    calc _ = 999 * (E (((z * qn : Nat) : Rat) / ((qd - qn : Nat) : Rat)) *
              E (-(((z * qn : Nat) : Rat) / ((qd - qn : Nat) : Rat)))) := by grind
      _ = 999 * 1 := by rw [hmul1]
      _ = 999 := by grind
  grind

def satoshiPage8Table : List (Nat × Nat × Nat) :=
  [(1, 10, 5), (3, 20, 8), (1, 5, 11), (1, 4, 15),
   (3, 10, 24), (7, 20, 41), (2, 5, 89), (9, 20, 340)]

private theorem satoshi_page8_poisson_checks :
    satoshiPage8Table.all (fun (qn, qd, z) =>
      checkSatoshiLt1e3 (2 ^ 70) 40 qn qd z && nbTieGt qn qd z 1 1000) = true := by
  decide +kernel

/-- Complete Machine-Checked Audit of Satoshi's 2008 Page-8 Table (ALL 8 Rows):
    For EVERY function `E : Rat → Rat` satisfying `E(x+y) = E(x) E(y)` and `1 + x ≤ E(x)`,
    and EVERY row `(q, z_sat)` of Satoshi's 2008 page-8 table,
    `P_Satoshi(E, q, z_sat) < 1/1000 < P_NB_tie^direct(q, z_sat)`! -/
theorem satoshi_poisson_all8_strict_underestimate (E : Rat → Rat) (hE : IsExp E) :
    ∀ row ∈ satoshiPage8Table,
      let (qn, qd, z) := row
      pSatoshi E ((qn : Rat) / (qd : Rat)) z < 1 / 1000 ∧
      1 / 1000 < nbTieDirect ((qn : Rat) / (qd : Rat)) z := by
  intro row hmem
  have hchk := List.all_eq_true.mp satoshi_page8_poisson_checks row hmem
  rcases row with ⟨qn, qd, z⟩
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hp, hgt⟩
  refine ⟨pSatoshi_lt_1e3_of_check hE (2 ^ 70) 40 qn qd z hp, ?_⟩
  have hq : 2 * qn < qd := by
    simp only [checkSatoshiLt1e3, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.1.2
  have hqd : 0 < qd := by omega
  have hspec := nbTieNumDen_spec qn qd z hqd
  simp only [nbTieGt, decide_eq_true_eq] at hgt
  generalize hnd : nbTieNumDen qn qd z = nd at hspec hgt
  rcases nd with ⟨n, d⟩
  rcases hspec with ⟨hd_pos, hdiv⟩
  rw [← hdiv, rat_lt_div_iff hd_pos]
  have hgt_r : ((1 * d : Int) : Rat) < ((n * 1000 : Int) : Rat) := Rat.intCast_lt_intCast.mpr hgt
  rw [Rat.intCast_mul, Rat.intCast_mul] at hgt_r
  grind

end Nakamoto2.Section11Theory
