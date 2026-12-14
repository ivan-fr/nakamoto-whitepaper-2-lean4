/-
  Nakamoto2/Section11Delay.lean
  Pure-kernel Lean 4.36.0 proofs (ZERO Mathlib, ZERO sorry, ZERO native_decide)
  Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-4165)

  Certifies the Section 11 bounded-delay (Delta >= 0) theory across ALL 40 (delta, q) regimes:
  1. Exact algebraic drift condition `delta * q^2 - (2 + delta) * q + 1 > 0` for all 40 regimes.
  2. Exact zero-delay collapse (Theorem 3.2): at `delta = 0` and `E(theta) = (1 - q) / q`,
     `phi(theta) = 1`, `C*(q, 0) = q / (1 - q) = E(-theta)`, and `C* * E(-theta * d) = (q / (1 - q))^(d + 1)`.
  3. Axiom-free certified brackets (universally quantified over ANY `E : Rat -> Rat` with `IsExp E`)
     for ALL 40 regimes:
       - Pole safety `q * E(theta_hi) < 1`,
       - Cramer-Lundberg root bracket `phi(theta_lo) < 1 < phi(theta_hi)` (width <= 5e-9),
       - Chernoff minimizer bracket `dlogPhi(s_lo) < 0 < dlogPhi(s_hi)` (width <= 5e-9).
-/

import Nakamoto2.Section11Theory
import Std

namespace Nakamoto2.Section11Delay

open Nakamoto2.Section11Theory

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192

theorem exp_mono {E : Rat → Rat} (hE : IsExp E) {x y : Rat} (hxy : x ≤ y) : E x ≤ E y := by
  have h1 : E y = E x * E (y - x) := by
    have := hE.add x (y - x)
    have hsum : x + (y - x) = y := by grind
    rw [hsum] at this
    exact this
  have htan : 1 ≤ E (y - x) := by
    have := hE.tangent (y - x)
    grind
  have hm := Rat.mul_nonneg (Rat.le_of_lt (hE.pos x)) (show 0 ≤ E (y - x) - 1 by grind)
  grind

/-- Single-renewal MGF `phi(theta) = E(-theta + q * delta * (E(theta) - 1)) * (1 - q) / (1 - q * E(theta))`. -/
def phi (E : Rat → Rat) (q delta th : Rat) : Rat :=
  E (-th + q * delta * (E th - 1)) * (1 - q) / (1 - q * E th)

/-- Log-derivative `(ln phi)'(s) = -1 + q * delta * E(s) + (q * E(s)) / (1 - q * E(s))`. -/
def dlogPhi (E : Rat → Rat) (q delta s : Rat) : Rat :=
  -1 + q * delta * E s + (q * E s) / (1 - q * E s)

/-- Zero-overshoot prefactor `C*(q, delta) = (1 - q * E(theta*)) / (1 - q)`. -/
def cStar (E : Rat → Rat) (q th : Rat) : Rat :=
  (1 - q * E th) / (1 - q)

/-- Exact algebraic drift polynomial `delta * q^2 - (2 + delta) * q + 1`. -/
def driftPoly (q delta : Rat) : Rat :=
  delta * q * q - (2 + delta) * q + 1

/-- Theorem 3.2 (Zero-Delay Collapse): at `delta = 0`, if `E(theta) = (1 - q) / q` (`0 < q < 1/2`),
    then `phi(theta) = 1`, `C*(q, 0) = q / (1 - q) = E(-theta)`, and `C* * E(-theta * d) = (q / (1 - q))^(d + 1)`. -/
theorem cStar_zero_delay_exact (E : Rat → Rat) (hE : IsExp E) (q th : Rat)
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hth : E th = (1 - q) / q) :
    phi E q 0 th = 1 ∧
    cStar E q th = q / (1 - q) ∧
    E (-th) = q / (1 - q) ∧
    ∀ d : Nat, cStar E q th * E (-th * (d : Rat)) = (q / (1 - q)) ^ (d + 1) := by
  have hq_ne : q ≠ 0 := by grind
  have hp_ne : 1 - q ≠ 0 := by grind
  have hqE : q * E th = 1 - q := by
    rw [hth, Rat.mul_comm, Rat.div_mul_cancel hq_ne]
  have h1mqE : 1 - q * E th = q := by grind
  have hEneg : E (-th) = q / (1 - q) := by
    have hmul := hE.mul_neg th
    rw [hth] at hmul
    have h1 : E (-th) * (1 - q) = q := by
      have hc : ((1 - q) / q) * q = 1 - q := Rat.div_mul_cancel hq_ne
      calc E (-th) * (1 - q) = E (-th) * (((1 - q) / q) * q) := by rw [hc]
        _ = (((1 - q) / q) * E (-th)) * q := by grind
        _ = 1 * q := by rw [hmul]
        _ = q := by grind
    calc E (-th) = E (-th) * (1 - q) / (1 - q) := (Rat.mul_div_cancel hp_ne).symm
      _ = q / (1 - q) := by rw [h1]
  refine ⟨?_, ?_, hEneg, ?_⟩
  · unfold phi
    have hz : -th + q * 0 * (E th - 1) = -th := by grind
    rw [hz, hEneg, h1mqE]
    have hcancel : (q / (1 - q)) * (1 - q) = q := Rat.div_mul_cancel hp_ne
    rw [hcancel, Rat.div_def, Rat.mul_inv_cancel _ hq_ne]
  · unfold cStar
    rw [h1mqE]
  · intro d
    unfold cStar
    rw [h1mqE]
    have hpow : E (-th * (d : Rat)) = (q / (1 - q)) ^ d := by
      have hcomm : -th * (d : Rat) = (d : Rat) * (-th) := by grind
      rw [hcomm, hE.pow_nat (-th) d, hEneg]
    rw [hpow, Rat.pow_succ]
    grind

def B_DEN : Nat := 1000000000
def EXP_S : Nat := 2 ^ 96
def EXP_K : Nat := 46

/-- Pure-integer certificate for drift safety, pole safety, Cramer-Lundberg bracket, and Chernoff bracket. -/
def checkDelayRegime (row : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (qn, qd, dn, dd, thLoN, thHiN, sLoN, sHiN) := row
  let S := EXP_S
  let k := EXP_K
  let D := B_DEN
  let driftPos := decide (0 < qn) && decide (2 * qn < qd) && decide (0 < dd) &&
    decide (0 < thLoN) && decide (thLoN < thHiN) && decide (0 < sLoN) && decide (sLoN < sHiN) &&
    decide ((dn : Int) * qn * qn - (2 * (dd : Int) + dn) * qn * qd + (dd : Int) * qd * qd > 0)
  let eLo1 := expPosLo S k thLoN D
  let eHi1 := expPosHi S k thLoN D
  let arg1N := qn * dn * (eHi1 - S)
  let arg1D := qd * dd * S
  let expArg1Hi := expPosHi S k arg1N arg1D
  let ok1 := decide (thLoN < D * 2 ^ k) && decide (S ≤ eLo1) && decide (qn * eHi1 < qd * S) &&
    decide (arg1N < arg1D * 2 ^ k) &&
    decide ((qd - qn) * expArg1Hi * S < eLo1 * (qd * S - qn * eHi1))
  let eLo2 := expPosLo S k thHiN D
  let eHi2 := expPosHi S k thHiN D
  let arg2N := qn * dn * (eLo2 - S)
  let arg2D := qd * dd * S
  let expArg2Lo := expPosLo S k arg2N arg2D
  let ok2 := decide (thHiN < D * 2 ^ k) && decide (S ≤ eLo2) && decide (qn * eHi2 < qd * S) &&
    decide (eHi2 * (qd * S - qn * eLo2) < (qd - qn) * expArg2Lo * S)
  let eHi3 := expPosHi S k sLoN D
  let ok3 := decide (sLoN < D * 2 ^ k) && decide (qn * eHi3 < qd * S) &&
    decide (qn * dn * eHi3 * (qd * S - qn * eHi3) + dd * qd * S * qn * eHi3 <
            dd * qd * S * (qd * S - qn * eHi3))
  let eLo4 := expPosLo S k sHiN D
  let eHi4 := expPosHi S k sHiN D
  let ok4 := decide (sHiN < D * 2 ^ k) && decide (qn * eHi4 < qd * S) &&
    decide (dd * qd * S * (qd * S - qn * eLo4) <
            qn * dn * eLo4 * (qd * S - qn * eLo4) + dd * qd * S * qn * eLo4)
  driftPos && ok1 && ok2 && ok3 && ok4

/-! #### Modular Soundness Lemmas (Fast, Focused Proof Obligations) -/

private theorem pole_of_nat {qn qd S e : Nat} (hqd : 0 < qd) (hS : 0 < S)
    (hlt : qn * e < qd * S) :
    ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (S : Rat)) < 1 := by
  have hqd_r := rat_natCast_pos hqd
  have hS_r := rat_natCast_pos hS
  have hlt_r : ((qn * e : Nat) : Rat) < ((qd * S : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hlt
  rw [Rat.natCast_mul, Rat.natCast_mul] at hlt_r
  have hc : ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (S : Rat)) * ((qd : Rat) * (S : Rat)) =
      (qn : Rat) * (e : Rat) := by
    calc _ = (((qn : Rat) / (qd : Rat)) * (qd : Rat)) * (((e : Rat) / (S : Rat)) * (S : Rat)) := by grind
      _ = _ := by rw [Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)]
  apply Classical.byContradiction
  intro hnot
  have := Rat.mul_nonneg (show 0 ≤ ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (S : Rat)) - 1 by grind)
    (Rat.le_of_lt (Rat.mul_pos hqd_r hS_r))
  grind

private theorem drift_sound {qn qd dn dd : Nat} (hqd : 0 < qd) (hdd : 0 < dd)
    (hdrift : (dn : Int) * qn * qn - (2 * (dd : Int) + dn) * qn * qd + (dd : Int) * qd * qd > 0) :
    0 < driftPoly ((qn : Rat) / (qd : Rat)) ((dn : Rat) / (dd : Rat)) := by
  unfold driftPoly
  have hqd_r := rat_natCast_pos hqd
  have hdd_r := rat_natCast_pos hdd
  have hmul_pos := Rat.mul_pos hdd_r (Rat.mul_pos hqd_r hqd_r)
  have hq_c : ((qn : Rat) / (qd : Rat)) * (qd : Rat) = (qn : Rat) := Rat.div_mul_cancel (by grind)
  have hd_c : ((dn : Rat) / (dd : Rat)) * (dd : Rat) = (dn : Rat) := Rat.div_mul_cancel (by grind)
  have hgt0 : (0 : Rat) < (((dn : Int) * qn * qn - (2 * (dd : Int) + dn) * qn * qd + (dd : Int) * qd * qd : Int) : Rat) :=
    Rat.intCast_lt_intCast.mpr hdrift
  have hpoly_eq : (((dn : Int) * qn * qn - (2 * (dd : Int) + dn) * qn * qd + (dd : Int) * qd * qd : Int) : Rat) =
      (((dn : Rat) / (dd : Rat)) * ((qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat)) -
       (2 + (dn : Rat) / (dd : Rat)) * ((qn : Rat) / (qd : Rat)) + 1) *
      ((dd : Rat) * ((qd : Rat) * (qd : Rat))) := by
    rw [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul,
        Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul,
        Rat.intCast_add, Rat.intCast_mul]
    change (dn : Rat) * (qn : Rat) * (qn : Rat) - (2 * (dd : Rat) + (dn : Rat)) * (qn : Rat) * (qd : Rat) +
        (dd : Rat) * (qd : Rat) * (qd : Rat) = _
    calc (dn : Rat) * (qn : Rat) * (qn : Rat) - (2 * (dd : Rat) + (dn : Rat)) * (qn : Rat) * (qd : Rat) +
            (dd : Rat) * (qd : Rat) * (qd : Rat)
        = (((dn : Rat) / (dd : Rat)) * (dd : Rat)) * (((qn : Rat) / (qd : Rat)) * (qd : Rat)) *
            (((qn : Rat) / (qd : Rat)) * (qd : Rat)) -
          (2 * (dd : Rat) + ((dn : Rat) / (dd : Rat)) * (dd : Rat)) *
            (((qn : Rat) / (qd : Rat)) * (qd : Rat)) * (qd : Rat) +
          (dd : Rat) * (qd : Rat) * (qd : Rat) := by rw [hq_c, hd_c]
      _ = _ := by grind
  rw [hpoly_eq] at hgt0
  apply Classical.byContradiction
  intro hnot
  have := Rat.mul_nonneg
    (show 0 ≤ -(((dn : Rat) / (dd : Rat)) * ((qn : Rat) / (qd : Rat)) * ((qn : Rat) / (qd : Rat)) -
       (2 + (dn : Rat) / (dd : Rat)) * ((qn : Rat) / (qd : Rat)) + 1) by grind)
    (Rat.le_of_lt hmul_pos)
  grind

private theorem one_sub_q_eq {qn qd : Nat} (hle : qn ≤ qd) (hqd : 0 < qd) :
    1 - (qn : Rat) / (qd : Rat) = ((qd - qn : Nat) : Rat) / (qd : Rat) := by
  have hqd_r := rat_natCast_pos hqd
  have hsub := rat_natCast_sub hle
  have hc : (1 - (qn : Rat) / (qd : Rat)) * (qd : Rat) = ((qd - qn : Nat) : Rat) := by
    have := Rat.div_mul_cancel (a := (qn : Rat)) (b := (qd : Rat)) (by grind)
    grind
  rw [← hc, Rat.mul_div_cancel (by grind)]

private theorem phi_lo_sound {E : Rat → Rat} (hE : IsExp E)
    {qn qd dn dd thN : Nat}
    (hqn : 0 < qn) (hq2 : 2 * qn < qd) (hdd : 0 < dd)
    (hth_dom : thN < B_DEN * 2 ^ EXP_K)
    (heLo_ge : EXP_S ≤ expPosLo EXP_S EXP_K thN B_DEN)
    (hq_eHi : qn * expPosHi EXP_S EXP_K thN B_DEN < qd * EXP_S)
    (harg_dom : qn * dn * (expPosHi EXP_S EXP_K thN B_DEN - EXP_S) < qd * dd * EXP_S * 2 ^ EXP_K)
    (hineq : (qd - qn) * expPosHi EXP_S EXP_K (qn * dn * (expPosHi EXP_S EXP_K thN B_DEN - EXP_S))
        (qd * dd * EXP_S) * EXP_S <
      expPosLo EXP_S EXP_K thN B_DEN * (qd * EXP_S - qn * expPosHi EXP_S EXP_K thN B_DEN)) :
    phi E ((qn : Rat) / (qd : Rat)) ((dn : Rat) / (dd : Rat)) ((thN : Rat) / (B_DEN : Rat)) < 1 := by
  have hqd : 0 < qd := by omega
  have hS : 0 < EXP_S := by decide
  have hD : 0 < B_DEN := by decide
  have hqd_r := rat_natCast_pos hqd
  have hdd_r := rat_natCast_pos hdd
  have hS_r := rat_natCast_pos hS
  have hq_pos := rat_div_pos (rat_natCast_pos hqn) hqd_r
  have hd_nn := rat_div_nonneg (rat_natCast_nonneg dn) hdd_r
  have h1mq_eq := one_sub_q_eq (show qn ≤ qd by omega) hqd
  have h1mq_pos : 0 < 1 - (qn : Rat) / (qd : Rat) := by
    rw [h1mq_eq]; exact rat_div_pos (rat_natCast_pos (by omega)) hqd_r
  let eLo := expPosLo EXP_S EXP_K thN B_DEN
  let eHi := expPosHi EXP_S EXP_K thN B_DEN
  let expArg := expPosHi EXP_S EXP_K (qn * dn * (eHi - EXP_S)) (qd * dd * EXP_S)
  have he_lo : (eLo : Rat) / (EXP_S : Rat) ≤ E ((thN : Rat) / (B_DEN : Rat)) :=
    expPosLo_le hE EXP_S EXP_K thN B_DEN hS hD
  have he_hi : E ((thN : Rat) / (B_DEN : Rat)) ≤ (eHi : Rat) / (EXP_S : Rat) :=
    le_expPosHi hE EXP_S EXP_K thN B_DEN hS hD hth_dom
  have hp_hi : ((qn : Rat) / (qd : Rat)) * ((eHi : Rat) / (EXP_S : Rat)) < 1 :=
    pole_of_nat hqd hS hq_eHi
  have hpole : ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat)) < 1 := by
    have hm := Rat.mul_nonneg (Rat.le_of_lt hq_pos)
      (show 0 ≤ (eHi : Rat) / (EXP_S : Rat) - E ((thN : Rat) / (B_DEN : Rat)) by grind)
    grind
  have hS_le_eHi : EXP_S ≤ eHi := by
    have hle : (eLo : Rat) / (EXP_S : Rat) ≤ (eHi : Rat) / (EXP_S : Rat) := Rat.le_trans he_lo he_hi
    have h1 := (rat_div_le_iff hS_r).mp hle
    rw [Rat.div_mul_cancel (by grind)] at h1
    have h2 := Rat.natCast_le_natCast.mp h1
    omega
  have harg_le : ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) *
      (E ((thN : Rat) / (B_DEN : Rat)) - 1) ≤
      ((qn * dn * (eHi - EXP_S) : Nat) : Rat) / ((qd * dd * EXP_S : Nat) : Rat) := by
    have h1 : E ((thN : Rat) / (B_DEN : Rat)) - 1 ≤ ((eHi - EXP_S : Nat) : Rat) / (EXP_S : Rat) := by
      have hsub := rat_natCast_sub hS_le_eHi
      have hc : ((eHi : Rat) / (EXP_S : Rat) - 1) * (EXP_S : Rat) = ((eHi - EXP_S : Nat) : Rat) := by
        have := Rat.div_mul_cancel (a := (eHi : Rat)) (b := (EXP_S : Rat)) (by grind); grind
      rw [← hc, Rat.mul_div_cancel (by grind)]; grind
    have hmul_eq : ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) *
        (((eHi - EXP_S : Nat) : Rat) / (EXP_S : Rat)) =
        ((qn * dn * (eHi - EXP_S) : Nat) : Rat) / ((qd * dd * EXP_S : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
      have hden_ne : (qd : Rat) * (dd : Rat) * (EXP_S : Rat) ≠ 0 := by
        have := Rat.mul_pos (Rat.mul_pos hqd_r hdd_r) hS_r; grind
      have hc : ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) *
          (((eHi - EXP_S : Nat) : Rat) / (EXP_S : Rat)) * ((qd : Rat) * (dd : Rat) * (EXP_S : Rat)) =
          (qn : Rat) * (dn : Rat) * ((eHi - EXP_S : Nat) : Rat) := by
        calc _ = (((qn : Rat) / (qd : Rat)) * (qd : Rat)) * (((dn : Rat) / (dd : Rat)) * (dd : Rat)) *
                ((((eHi - EXP_S : Nat) : Rat) / (EXP_S : Rat)) * (EXP_S : Rat)) := by grind
          _ = _ := by rw [Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)]
      rw [← hc, Rat.mul_div_cancel hden_ne]
    rw [← hmul_eq]
    have hm := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hq_pos) hd_nn)
      (show 0 ≤ ((eHi - EXP_S : Nat) : Rat) / (EXP_S : Rat) - (E ((thN : Rat) / (B_DEN : Rat)) - 1) by grind)
    grind
  have hEarg_hi : E (((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) *
      (E ((thN : Rat) / (B_DEN : Rat)) - 1)) ≤ (expArg : Rat) / (EXP_S : Rat) :=
    Rat.le_trans (exp_mono hE harg_le)
      (le_expPosHi hE EXP_S EXP_K (qn * dn * (eHi - EXP_S)) (qd * dd * EXP_S)
        hS (Nat.mul_pos (Nat.mul_pos hqd hdd) hS) harg_dom)
  -- Scale integer inequality to Rat:
  have hstrict : ((expArg : Rat) / (EXP_S : Rat)) * (1 - (qn : Rat) / (qd : Rat)) <
      ((eLo : Rat) / (EXP_S : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * ((eHi : Rat) / (EXP_S : Rat))) := by
    have hint_r : (((qd - qn) * expArg * EXP_S : Nat) : Rat) < ((eLo * (qd * EXP_S - qn * eHi) : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr hineq
    have hdiv_den := Rat.mul_pos hqd_r (Rat.mul_pos hS_r hS_r)
    have hl : (((qd - qn) * expArg * EXP_S : Nat) : Rat) =
        ((expArg : Rat) / (EXP_S : Rat)) * (1 - (qn : Rat) / (qd : Rat)) * ((qd : Rat) * ((EXP_S : Rat) * (EXP_S : Rat))) := by
      rw [h1mq_eq, Rat.natCast_mul, Rat.natCast_mul]
      calc _ = (((expArg : Rat) / (EXP_S : Rat)) * (EXP_S : Rat)) * ((((qd - qn : Nat) : Rat) / (qd : Rat)) * (qd : Rat)) * (EXP_S : Rat) := by
            rw [Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)]; grind
        _ = _ := by grind
    have hr : ((eLo * (qd * EXP_S - qn * eHi) : Nat) : Rat) =
        ((eLo : Rat) / (EXP_S : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * ((eHi : Rat) / (EXP_S : Rat))) *
        ((qd : Rat) * ((EXP_S : Rat) * (EXP_S : Rat))) := by
      rw [Rat.natCast_mul, rat_natCast_sub (Nat.le_of_lt hq_eHi), Rat.natCast_mul, Rat.natCast_mul]
      have hc1 : ((eLo : Rat) / (EXP_S : Rat)) * (EXP_S : Rat) = (eLo : Rat) := Rat.div_mul_cancel (by grind)
      have hc2 : (1 - ((qn : Rat) / (qd : Rat)) * ((eHi : Rat) / (EXP_S : Rat))) * ((qd : Rat) * (EXP_S : Rat)) =
          (qd : Rat) * (EXP_S : Rat) - (qn : Rat) * (eHi : Rat) := by
        have ha : ((qn : Rat) / (qd : Rat)) * ((eHi : Rat) / (EXP_S : Rat)) * ((qd : Rat) * (EXP_S : Rat)) =
            (qn : Rat) * (eHi : Rat) := by
          calc _ = (((qn : Rat) / (qd : Rat)) * (qd : Rat)) * (((eHi : Rat) / (EXP_S : Rat)) * (EXP_S : Rat)) := by grind
            _ = _ := by rw [Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)]
        grind
      calc _ = (((eLo : Rat) / (EXP_S : Rat)) * (EXP_S : Rat)) *
              ((1 - ((qn : Rat) / (qd : Rat)) * ((eHi : Rat) / (EXP_S : Rat))) * ((qd : Rat) * (EXP_S : Rat))) := by rw [hc1, hc2]
        _ = _ := by grind
    rw [hl, hr] at hint_r
    apply Classical.byContradiction; intro hnot
    have := Rat.mul_nonneg
      (show 0 ≤ ((expArg : Rat) / (EXP_S : Rat)) * (1 - (qn : Rat) / (qd : Rat)) -
        ((eLo : Rat) / (EXP_S : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * ((eHi : Rat) / (EXP_S : Rat))) by grind)
      (Rat.le_of_lt hdiv_den)
    grind
  have hl_le : E (((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) *
      (E ((thN : Rat) / (B_DEN : Rat)) - 1)) * (1 - (qn : Rat) / (qd : Rat)) ≤
      ((expArg : Rat) / (EXP_S : Rat)) * (1 - (qn : Rat) / (qd : Rat)) := by
    have := Rat.mul_nonneg (show 0 ≤ (expArg : Rat) / (EXP_S : Rat) -
        E (((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * (E ((thN : Rat) / (B_DEN : Rat)) - 1)) by grind)
      (Rat.le_of_lt h1mq_pos)
    grind
  have hr_le : ((eLo : Rat) / (EXP_S : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * ((eHi : Rat) / (EXP_S : Rat))) ≤
      E ((thN : Rat) / (B_DEN : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat))) := by
    have h1 := Rat.mul_nonneg (show 0 ≤ E ((thN : Rat) / (B_DEN : Rat)) - (eLo : Rat) / (EXP_S : Rat) by grind)
      (show 0 ≤ 1 - ((qn : Rat) / (qd : Rat)) * ((eHi : Rat) / (EXP_S : Rat)) by grind)
    have h2 := Rat.mul_nonneg (Rat.le_of_lt (hE.pos ((thN : Rat) / (B_DEN : Rat))))
      (Rat.mul_nonneg (Rat.le_of_lt hq_pos) (show 0 ≤ (eHi : Rat) / (EXP_S : Rat) - E ((thN : Rat) / (B_DEN : Rat)) by grind))
    grind
  have hkey : E (((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) *
      (E ((thN : Rat) / (B_DEN : Rat)) - 1)) * (1 - (qn : Rat) / (qd : Rat)) <
      E ((thN : Rat) / (B_DEN : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat))) := by grind
  unfold phi
  rw [rat_div_lt_iff (show 0 < 1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat)) by grind)]
  rw [hE.add]
  have hmul_neg := hE.mul_neg ((thN : Rat) / (B_DEN : Rat))
  have hscaled := Rat.mul_pos
    (show 0 < E ((thN : Rat) / (B_DEN : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat))) -
      E (((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * (E ((thN : Rat) / (B_DEN : Rat)) - 1)) *
      (1 - (qn : Rat) / (qd : Rat)) by grind)
    (hE.pos (-((thN : Rat) / (B_DEN : Rat))))
  have hsimp : E ((thN : Rat) / (B_DEN : Rat)) *
      (1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat))) *
      E (-((thN : Rat) / (B_DEN : Rat))) =
      1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat)) := by
    calc _ = (E ((thN : Rat) / (B_DEN : Rat)) * E (-((thN : Rat) / (B_DEN : Rat)))) *
            (1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat))) := by grind
      _ = 1 * (1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat))) := by rw [hmul_neg]
      _ = _ := by grind
  grind

private theorem phi_hi_sound {E : Rat → Rat} (hE : IsExp E)
    {qn qd dn dd thN : Nat}
    (hqn : 0 < qn) (hq2 : 2 * qn < qd) (hdd : 0 < dd)
    (hth_dom : thN < B_DEN * 2 ^ EXP_K)
    (heLo_ge : EXP_S ≤ expPosLo EXP_S EXP_K thN B_DEN)
    (hq_eHi : qn * expPosHi EXP_S EXP_K thN B_DEN < qd * EXP_S)
    (hineq : expPosHi EXP_S EXP_K thN B_DEN * (qd * EXP_S - qn * expPosLo EXP_S EXP_K thN B_DEN) <
      (qd - qn) * expPosLo EXP_S EXP_K (qn * dn * (expPosLo EXP_S EXP_K thN B_DEN - EXP_S))
        (qd * dd * EXP_S) * EXP_S) :
    ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat)) < 1 ∧
    1 < phi E ((qn : Rat) / (qd : Rat)) ((dn : Rat) / (dd : Rat)) ((thN : Rat) / (B_DEN : Rat)) := by
  have hqd : 0 < qd := by omega
  have hS : 0 < EXP_S := by decide
  have hD : 0 < B_DEN := by decide
  have hqd_r := rat_natCast_pos hqd
  have hdd_r := rat_natCast_pos hdd
  have hS_r := rat_natCast_pos hS
  have hq_pos := rat_div_pos (rat_natCast_pos hqn) hqd_r
  have hd_nn := rat_div_nonneg (rat_natCast_nonneg dn) hdd_r
  have h1mq_eq := one_sub_q_eq (show qn ≤ qd by omega) hqd
  have h1mq_pos : 0 < 1 - (qn : Rat) / (qd : Rat) := by
    rw [h1mq_eq]; exact rat_div_pos (rat_natCast_pos (by omega)) hqd_r
  let eLo := expPosLo EXP_S EXP_K thN B_DEN
  let eHi := expPosHi EXP_S EXP_K thN B_DEN
  let expArg := expPosLo EXP_S EXP_K (qn * dn * (eLo - EXP_S)) (qd * dd * EXP_S)
  have he_lo : (eLo : Rat) / (EXP_S : Rat) ≤ E ((thN : Rat) / (B_DEN : Rat)) :=
    expPosLo_le hE EXP_S EXP_K thN B_DEN hS hD
  have he_hi : E ((thN : Rat) / (B_DEN : Rat)) ≤ (eHi : Rat) / (EXP_S : Rat) :=
    le_expPosHi hE EXP_S EXP_K thN B_DEN hS hD hth_dom
  have hp_hi : ((qn : Rat) / (qd : Rat)) * ((eHi : Rat) / (EXP_S : Rat)) < 1 :=
    pole_of_nat hqd hS hq_eHi
  have hpole : ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat)) < 1 := by
    have hm := Rat.mul_nonneg (Rat.le_of_lt hq_pos)
      (show 0 ≤ (eHi : Rat) / (EXP_S : Rat) - E ((thN : Rat) / (B_DEN : Rat)) by grind)
    grind
  refine ⟨hpole, ?_⟩
  have hq_eLo : qn * eLo < qd * EXP_S := by
    have hle : (eLo : Rat) / (EXP_S : Rat) ≤ (eHi : Rat) / (EXP_S : Rat) := Rat.le_trans he_lo he_hi
    have h1 := (rat_div_le_iff hS_r).mp hle
    rw [Rat.div_mul_cancel (by grind)] at h1
    have h2 := Rat.natCast_le_natCast.mp h1
    have h3 := Nat.mul_le_mul_left qn h2
    exact Nat.lt_of_le_of_lt h3 hq_eHi
  have harg_ge : ((qn * dn * (eLo - EXP_S) : Nat) : Rat) / ((qd * dd * EXP_S : Nat) : Rat) ≤
      ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * (E ((thN : Rat) / (B_DEN : Rat)) - 1) := by
    have h1 : ((eLo - EXP_S : Nat) : Rat) / (EXP_S : Rat) ≤ E ((thN : Rat) / (B_DEN : Rat)) - 1 := by
      have hsub := rat_natCast_sub heLo_ge
      have hc : ((eLo : Rat) / (EXP_S : Rat) - 1) * (EXP_S : Rat) = ((eLo - EXP_S : Nat) : Rat) := by
        have := Rat.div_mul_cancel (a := (eLo : Rat)) (b := (EXP_S : Rat)) (by grind); grind
      rw [← hc, Rat.mul_div_cancel (by grind)]; grind
    have hmul_eq : ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) *
        (((eLo - EXP_S : Nat) : Rat) / (EXP_S : Rat)) =
        ((qn * dn * (eLo - EXP_S) : Nat) : Rat) / ((qd * dd * EXP_S : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
      have hden_ne : (qd : Rat) * (dd : Rat) * (EXP_S : Rat) ≠ 0 := by
        have := Rat.mul_pos (Rat.mul_pos hqd_r hdd_r) hS_r; grind
      have hc : ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) *
          (((eLo - EXP_S : Nat) : Rat) / (EXP_S : Rat)) * ((qd : Rat) * (dd : Rat) * (EXP_S : Rat)) =
          (qn : Rat) * (dn : Rat) * ((eLo - EXP_S : Nat) : Rat) := by
        calc _ = (((qn : Rat) / (qd : Rat)) * (qd : Rat)) * (((dn : Rat) / (dd : Rat)) * (dd : Rat)) *
                ((((eLo - EXP_S : Nat) : Rat) / (EXP_S : Rat)) * (EXP_S : Rat)) := by grind
          _ = _ := by rw [Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)]
      rw [← hc, Rat.mul_div_cancel hden_ne]
    rw [← hmul_eq]
    have hm := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hq_pos) hd_nn)
      (show 0 ≤ (E ((thN : Rat) / (B_DEN : Rat)) - 1) - ((eLo - EXP_S : Nat) : Rat) / (EXP_S : Rat) by grind)
    grind
  have hEarg_lo : (expArg : Rat) / (EXP_S : Rat) ≤
      E (((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * (E ((thN : Rat) / (B_DEN : Rat)) - 1)) :=
    Rat.le_trans
      (expPosLo_le hE EXP_S EXP_K (qn * dn * (eLo - EXP_S)) (qd * dd * EXP_S)
        hS (Nat.mul_pos (Nat.mul_pos hqd hdd) hS))
      (exp_mono hE harg_ge)
  have hstrict : ((eHi : Rat) / (EXP_S : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * ((eLo : Rat) / (EXP_S : Rat))) <
      ((expArg : Rat) / (EXP_S : Rat)) * (1 - (qn : Rat) / (qd : Rat)) := by
    have hint_r : ((eHi * (qd * EXP_S - qn * eLo) : Nat) : Rat) < (((qd - qn) * expArg * EXP_S : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr hineq
    have hdiv_den := Rat.mul_pos hqd_r (Rat.mul_pos hS_r hS_r)
    have hl : ((eHi * (qd * EXP_S - qn * eLo) : Nat) : Rat) =
        ((eHi : Rat) / (EXP_S : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * ((eLo : Rat) / (EXP_S : Rat))) *
        ((qd : Rat) * ((EXP_S : Rat) * (EXP_S : Rat))) := by
      rw [Rat.natCast_mul, rat_natCast_sub (Nat.le_of_lt hq_eLo), Rat.natCast_mul, Rat.natCast_mul]
      have hc1 : ((eHi : Rat) / (EXP_S : Rat)) * (EXP_S : Rat) = (eHi : Rat) := Rat.div_mul_cancel (by grind)
      have hc2 : (1 - ((qn : Rat) / (qd : Rat)) * ((eLo : Rat) / (EXP_S : Rat))) * ((qd : Rat) * (EXP_S : Rat)) =
          (qd : Rat) * (EXP_S : Rat) - (qn : Rat) * (eLo : Rat) := by
        have ha : ((qn : Rat) / (qd : Rat)) * ((eLo : Rat) / (EXP_S : Rat)) * ((qd : Rat) * (EXP_S : Rat)) =
            (qn : Rat) * (eLo : Rat) := by
          calc _ = (((qn : Rat) / (qd : Rat)) * (qd : Rat)) * (((eLo : Rat) / (EXP_S : Rat)) * (EXP_S : Rat)) := by grind
            _ = _ := by rw [Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)]
        grind
      calc _ = (((eHi : Rat) / (EXP_S : Rat)) * (EXP_S : Rat)) *
              ((1 - ((qn : Rat) / (qd : Rat)) * ((eLo : Rat) / (EXP_S : Rat))) * ((qd : Rat) * (EXP_S : Rat))) := by rw [hc1, hc2]
        _ = _ := by grind
    have hr : (((qd - qn) * expArg * EXP_S : Nat) : Rat) =
        ((expArg : Rat) / (EXP_S : Rat)) * (1 - (qn : Rat) / (qd : Rat)) * ((qd : Rat) * ((EXP_S : Rat) * (EXP_S : Rat))) := by
      rw [h1mq_eq, Rat.natCast_mul, Rat.natCast_mul]
      calc _ = (((expArg : Rat) / (EXP_S : Rat)) * (EXP_S : Rat)) * ((((qd - qn : Nat) : Rat) / (qd : Rat)) * (qd : Rat)) * (EXP_S : Rat) := by
            rw [Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)]; grind
        _ = _ := by grind
    rw [hl, hr] at hint_r
    apply Classical.byContradiction; intro hnot
    have := Rat.mul_nonneg
      (show 0 ≤ ((eHi : Rat) / (EXP_S : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * ((eLo : Rat) / (EXP_S : Rat))) -
        ((expArg : Rat) / (EXP_S : Rat)) * (1 - (qn : Rat) / (qd : Rat)) by grind)
      (Rat.le_of_lt hdiv_den)
    grind
  have hl_le : E ((thN : Rat) / (B_DEN : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat))) ≤
      ((eHi : Rat) / (EXP_S : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * ((eLo : Rat) / (EXP_S : Rat))) := by
    have hp_lo : 0 < 1 - ((qn : Rat) / (qd : Rat)) * ((eLo : Rat) / (EXP_S : Rat)) := by
      have := pole_of_nat hqd hS hq_eLo; grind
    have h1 := Rat.mul_nonneg (show 0 ≤ (eHi : Rat) / (EXP_S : Rat) - E ((thN : Rat) / (B_DEN : Rat)) by grind)
      (Rat.le_of_lt hp_lo)
    have h2 := Rat.mul_nonneg (Rat.le_of_lt (hE.pos ((thN : Rat) / (B_DEN : Rat))))
      (Rat.mul_nonneg (Rat.le_of_lt hq_pos) (show 0 ≤ E ((thN : Rat) / (B_DEN : Rat)) - (eLo : Rat) / (EXP_S : Rat) by grind))
    grind
  have hr_le : ((expArg : Rat) / (EXP_S : Rat)) * (1 - (qn : Rat) / (qd : Rat)) ≤
      E (((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) *
        (E ((thN : Rat) / (B_DEN : Rat)) - 1)) * (1 - (qn : Rat) / (qd : Rat)) := by
    have := Rat.mul_nonneg (show 0 ≤ E (((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) *
        (E ((thN : Rat) / (B_DEN : Rat)) - 1)) - (expArg : Rat) / (EXP_S : Rat) by grind)
      (Rat.le_of_lt h1mq_pos)
    grind
  have hkey : E ((thN : Rat) / (B_DEN : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat))) <
      E (((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) *
        (E ((thN : Rat) / (B_DEN : Rat)) - 1)) * (1 - (qn : Rat) / (qd : Rat)) := by grind
  unfold phi
  rw [rat_lt_div_iff (show 0 < 1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat)) by grind)]
  rw [hE.add]
  have hmul_neg := hE.mul_neg ((thN : Rat) / (B_DEN : Rat))
  have hscaled := Rat.mul_pos
    (show 0 < E (((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * (E ((thN : Rat) / (B_DEN : Rat)) - 1)) *
      (1 - (qn : Rat) / (qd : Rat)) -
      E ((thN : Rat) / (B_DEN : Rat)) * (1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat))) by grind)
    (hE.pos (-((thN : Rat) / (B_DEN : Rat))))
  have hsimp : E ((thN : Rat) / (B_DEN : Rat)) *
      (1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat))) *
      E (-((thN : Rat) / (B_DEN : Rat))) =
      1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat)) := by
    calc _ = (E ((thN : Rat) / (B_DEN : Rat)) * E (-((thN : Rat) / (B_DEN : Rat)))) *
            (1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat))) := by grind
      _ = 1 * (1 - ((qn : Rat) / (qd : Rat)) * E ((thN : Rat) / (B_DEN : Rat))) := by rw [hmul_neg]
      _ = _ := by grind
  grind

private theorem dlogPhi_mono_e {q delta e1 e2 : Rat}
    (hq0 : 0 < q) (hd0 : 0 ≤ delta) (hle : e1 ≤ e2) (hpole : q * e2 < 1) :
    -1 + q * delta * e1 + (q * e1) / (1 - q * e1) ≤
      -1 + q * delta * e2 + (q * e2) / (1 - q * e2) := by
  have h1 : 0 < 1 - q * e2 := by grind
  have h2 : 0 < 1 - q * e1 := by
    have := Rat.mul_nonneg (Rat.le_of_lt hq0) (show 0 ≤ e2 - e1 by grind); grind
  have hterm1 : q * delta * e1 ≤ q * delta * e2 := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hq0) hd0) (show 0 ≤ e2 - e1 by grind); grind
  have hterm2 : (q * e1) / (1 - q * e1) ≤ (q * e2) / (1 - q * e2) := by
    rw [rat_div_le_iff h2]
    have hnum : (q * e1) * (1 - q * e2) ≤ (q * e2) * (1 - q * e1) := by
      have := Rat.mul_nonneg (Rat.le_of_lt hq0) (show 0 ≤ e2 - e1 by grind); grind
    have hmul : (q * e2) / (1 - q * e2) * (1 - q * e1) * (1 - q * e2) = (q * e2) * (1 - q * e1) := by
      calc _ = ((q * e2) / (1 - q * e2) * (1 - q * e2)) * (1 - q * e1) := by grind
        _ = _ := by rw [Rat.div_mul_cancel (by grind)]
    apply Classical.byContradiction; intro hnot
    have := Rat.mul_pos (show 0 < q * e1 - (q * e2) / (1 - q * e2) * (1 - q * e1) by grind) h1
    grind
  grind

private theorem dlog_num_ident {qn qd dn dd S e : Nat} (hqd : 0 < qd) (hdd : 0 < dd) (hS : 0 < S)
    (hqe : qn * e < qd * S) :
    let q : Rat := (qn : Rat) / (qd : Rat)
    let d : Rat := (dn : Rat) / (dd : Rat)
    let er : Rat := (e : Rat) / (S : Rat)
    (q * d * er * (1 - q * er) + q * er - (1 - q * er)) *
      ((dd : Rat) * ((qd : Rat) * (qd : Rat)) * ((S : Rat) * (S : Rat))) =
    ((qn * dn * e * (qd * S - qn * e) + dd * qd * S * qn * e : Nat) : Rat) -
    ((dd * qd * S * (qd * S - qn * e) : Nat) : Rat) := by
  intro q d er
  have hqd_r := rat_natCast_pos hqd
  have hdd_r := rat_natCast_pos hdd
  have hS_r := rat_natCast_pos hS
  rw [Rat.natCast_add]
  repeat rw [Rat.natCast_mul]
  rw [rat_natCast_sub (Nat.le_of_lt hqe)]
  repeat rw [Rat.natCast_mul]
  have hq_c : q * (qd : Rat) = (qn : Rat) := Rat.div_mul_cancel (by grind)
  have hd_c : d * (dd : Rat) = (dn : Rat) := Rat.div_mul_cancel (by grind)
  have he_c : er * (S : Rat) = (e : Rat) := Rat.div_mul_cancel (by grind)
  calc _ = (q * (qd : Rat)) * (d * (dd : Rat)) * (er * (S : Rat)) *
            ((qd : Rat) * (S : Rat) - (q * (qd : Rat)) * (er * (S : Rat))) +
          (dd : Rat) * (qd : Rat) * (S : Rat) * (q * (qd : Rat)) * (er * (S : Rat)) -
          (dd : Rat) * (qd : Rat) * (S : Rat) *
            ((qd : Rat) * (S : Rat) - (q * (qd : Rat)) * (er * (S : Rat))) := by grind
    _ = _ := by rw [hq_c, hd_c, he_c]

private theorem dlog_lo_sound {E : Rat → Rat} (hE : IsExp E)
    {qn qd dn dd sN : Nat} (hqn : 0 < qn) (hq2 : 2 * qn < qd) (hdd : 0 < dd)
    (hs_dom : sN < B_DEN * 2 ^ EXP_K)
    (hq_eHi : qn * expPosHi EXP_S EXP_K sN B_DEN < qd * EXP_S)
    (hineq : qn * dn * expPosHi EXP_S EXP_K sN B_DEN * (qd * EXP_S - qn * expPosHi EXP_S EXP_K sN B_DEN) +
        dd * qd * EXP_S * qn * expPosHi EXP_S EXP_K sN B_DEN <
      dd * qd * EXP_S * (qd * EXP_S - qn * expPosHi EXP_S EXP_K sN B_DEN)) :
    dlogPhi E ((qn : Rat) / (qd : Rat)) ((dn : Rat) / (dd : Rat)) ((sN : Rat) / (B_DEN : Rat)) < 0 := by
  have hqd : 0 < qd := by omega
  have hS : 0 < EXP_S := by decide
  have hD : 0 < B_DEN := by decide
  have hqd_r := rat_natCast_pos hqd
  have hdd_r := rat_natCast_pos hdd
  have hS_r := rat_natCast_pos hS
  have hq_pos := rat_div_pos (rat_natCast_pos hqn) hqd_r
  have hd_nn := rat_div_nonneg (rat_natCast_nonneg dn) hdd_r
  let e := expPosHi EXP_S EXP_K sN B_DEN
  have he_hi : E ((sN : Rat) / (B_DEN : Rat)) ≤ (e : Rat) / (EXP_S : Rat) :=
    le_expPosHi hE EXP_S EXP_K sN B_DEN hS hD hs_dom
  have hp := pole_of_nat hqd hS hq_eHi
  have hmono := dlogPhi_mono_e hq_pos hd_nn he_hi hp
  have hden : 0 < 1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) := by grind
  have hident := dlog_num_ident (dn := dn) hqd hdd hS hq_eHi
  have hint_r : ((qn * dn * e * (qd * EXP_S - qn * e) + dd * qd * EXP_S * qn * e : Nat) : Rat) <
      ((dd * qd * EXP_S * (qd * EXP_S - qn * e) : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hineq
  have hscale_pos := Rat.mul_pos (Rat.mul_pos hdd_r (Rat.mul_pos hqd_r hqd_r)) (Rat.mul_pos hS_r hS_r)
  have hmul_lt : ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) *
      (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) +
      ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) <
      1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) := by
    apply Classical.byContradiction; intro hnot
    have hnn := Rat.mul_nonneg
      (show 0 ≤ ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) *
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) +
        ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) -
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) by grind)
      (Rat.le_of_lt hscale_pos)
    dsimp only at hident
    rw [hident] at hnn
    clear hmono he_hi hp hden hident hscale_pos hq_eHi hs_dom hineq
    grind
  have hdiv_c : (((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) /
      (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) *
      (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) =
      ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) := Rat.div_mul_cancel (by grind)
  have hlt_e : -1 + ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) +
      (((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) /
      (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) < 0 := by
    apply Classical.byContradiction; intro hnot
    have hnn := Rat.mul_nonneg
      (show 0 ≤ -1 + ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) +
        (((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) /
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) by grind)
      (Rat.le_of_lt hden)
    have hexp : (-1 + ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) +
        (((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) /
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)))) *
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) =
        ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) *
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) +
        ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) -
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) := by
      clear hmono he_hi hp hden hident hscale_pos hq_eHi hs_dom hineq hmul_lt hnn hnot
      calc _ = (-1 + ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat))) *
              (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) +
              ((((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) /
               (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) *
               (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)))) := by grind
        _ = _ := by rw [hdiv_c]; grind
    rw [hexp] at hnn
    clear hmono he_hi hp hden hident hscale_pos hq_eHi hs_dom hineq hdiv_c hexp
    grind
  unfold dlogPhi
  clear he_hi hp hden hident hscale_pos hq_eHi hs_dom hineq hmul_lt hdiv_c
  grind

private theorem dlog_hi_sound {E : Rat → Rat} (hE : IsExp E)
    {qn qd dn dd sN : Nat} (hqn : 0 < qn) (hq2 : 2 * qn < qd) (hdd : 0 < dd)
    (hs_dom : sN < B_DEN * 2 ^ EXP_K)
    (hq_eHi : qn * expPosHi EXP_S EXP_K sN B_DEN < qd * EXP_S)
    (hineq : dd * qd * EXP_S * (qd * EXP_S - qn * expPosLo EXP_S EXP_K sN B_DEN) <
      qn * dn * expPosLo EXP_S EXP_K sN B_DEN * (qd * EXP_S - qn * expPosLo EXP_S EXP_K sN B_DEN) +
        dd * qd * EXP_S * qn * expPosLo EXP_S EXP_K sN B_DEN) :
    0 < dlogPhi E ((qn : Rat) / (qd : Rat)) ((dn : Rat) / (dd : Rat)) ((sN : Rat) / (B_DEN : Rat)) := by
  have hqd : 0 < qd := by omega
  have hS : 0 < EXP_S := by decide
  have hD : 0 < B_DEN := by decide
  have hqd_r := rat_natCast_pos hqd
  have hdd_r := rat_natCast_pos hdd
  have hS_r := rat_natCast_pos hS
  have hq_pos := rat_div_pos (rat_natCast_pos hqn) hqd_r
  have hd_nn := rat_div_nonneg (rat_natCast_nonneg dn) hdd_r
  let e := expPosLo EXP_S EXP_K sN B_DEN
  let eHi := expPosHi EXP_S EXP_K sN B_DEN
  have he_lo : (e : Rat) / (EXP_S : Rat) ≤ E ((sN : Rat) / (B_DEN : Rat)) :=
    expPosLo_le hE EXP_S EXP_K sN B_DEN hS hD
  have he_hi : E ((sN : Rat) / (B_DEN : Rat)) ≤ (eHi : Rat) / (EXP_S : Rat) :=
    le_expPosHi hE EXP_S EXP_K sN B_DEN hS hD hs_dom
  have hp_hi := pole_of_nat hqd hS hq_eHi
  have hp : ((qn : Rat) / (qd : Rat)) * E ((sN : Rat) / (B_DEN : Rat)) < 1 := by
    have hm := Rat.mul_nonneg (Rat.le_of_lt hq_pos)
      (show 0 ≤ (eHi : Rat) / (EXP_S : Rat) - E ((sN : Rat) / (B_DEN : Rat)) by grind)
    grind
  have hq_eLo : qn * e < qd * EXP_S := by
    have hle := Rat.le_trans he_lo he_hi
    have h1 := (rat_div_le_iff hS_r).mp hle
    rw [Rat.div_mul_cancel (by grind)] at h1
    have h2 := Rat.natCast_le_natCast.mp h1
    have h3 := Nat.mul_le_mul_left qn h2
    exact Nat.lt_of_le_of_lt h3 hq_eHi
  have hmono := dlogPhi_mono_e hq_pos hd_nn he_lo hp
  have hden : 0 < 1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) := by
    have := pole_of_nat hqd hS hq_eLo; grind
  have hident := dlog_num_ident (dn := dn) hqd hdd hS hq_eLo
  have hint_r : ((dd * qd * EXP_S * (qd * EXP_S - qn * e) : Nat) : Rat) <
      ((qn * dn * e * (qd * EXP_S - qn * e) + dd * qd * EXP_S * qn * e : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr hineq
  have hscale_pos := Rat.mul_pos (Rat.mul_pos hdd_r (Rat.mul_pos hqd_r hqd_r)) (Rat.mul_pos hS_r hS_r)
  have hmul_gt : 1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) <
      ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) *
      (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) +
      ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) := by
    apply Classical.byContradiction; intro hnot
    have hneg : 0 ≤ -(((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) *
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) +
        ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) -
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)))) := by grind
    have hm := Rat.mul_nonneg hneg (Rat.le_of_lt hscale_pos)
    have hneg_mul : -(((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) *
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) +
        ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) -
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)))) *
        ((dd : Rat) * ((qd : Rat) * (qd : Rat)) * ((EXP_S : Rat) * (EXP_S : Rat))) =
        -((((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) *
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) +
        ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) -
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)))) *
        ((dd : Rat) * ((qd : Rat) * (qd : Rat)) * ((EXP_S : Rat) * (EXP_S : Rat)))) := by
      clear hmono he_lo he_hi hp_hi hp hq_eLo hden hident hscale_pos hq_eHi hs_dom hineq hneg hm hnot
      grind
    dsimp only at hident
    rw [hneg_mul, hident] at hm
    clear hmono he_lo he_hi hp_hi hp hq_eLo hden hident hscale_pos hq_eHi hs_dom hineq hneg hneg_mul
    grind
  have hdiv_c : (((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) /
      (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) *
      (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) =
      ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)) := Rat.div_mul_cancel (by grind)
  have hgt_e : 0 < -1 + ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) +
      (((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) /
      (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) := by
    apply Classical.byContradiction; intro hnot
    have hnn := Rat.mul_nonneg
      (show 0 ≤ -(-1 + ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) +
        (((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) /
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)))) by grind)
      (Rat.le_of_lt hden)
    have hexp : -(-1 + ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) +
        (((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) /
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat)))) *
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) =
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) -
        (((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat)) *
        (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) +
        ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) := by
      clear hmono he_lo he_hi hp_hi hp hq_eLo hden hident hscale_pos hq_eHi hs_dom hineq hmul_gt hnn hnot
      calc _ = -((-1 + ((qn : Rat) / (qd : Rat)) * ((dn : Rat) / (dd : Rat)) * ((e : Rat) / (EXP_S : Rat))) *
              (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) +
              ((((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) /
               (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))) *
               (1 - ((qn : Rat) / (qd : Rat)) * ((e : Rat) / (EXP_S : Rat))))) := by grind
        _ = _ := by rw [hdiv_c]; grind
    rw [hexp] at hnn
    clear hmono he_lo he_hi hp_hi hp hq_eLo hden hident hscale_pos hq_eHi hs_dom hineq hdiv_c hexp
    grind
  unfold dlogPhi
  clear he_lo he_hi hp_hi hp hq_eLo hden hident hscale_pos hq_eHi hs_dom hineq hmul_gt hdiv_c
  grind

/-- Exact rational table of all 40 `(delta, q)` regimes in Table 2 with certified
    Cramer-Lundberg (`thLo, thHi`) and Chernoff (`sLo, sHi`) brackets (denominator `10^9`). -/
def delayRegimes40 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (1, 10, 0, 1, 2197224575, 2197224580, 1609437910, 1609437915),
  (3, 20, 0, 1, 1734601053, 1734601058, 1203972802, 1203972807),
  (1, 5, 0, 1, 1386294359, 1386294364, 916290729, 916290734),
  (1, 4, 0, 1, 1098612286, 1098612291, 693147178, 693147183),
  (3, 10, 0, 1, 847297858, 847297863, 510825621, 510825626),
  (7, 20, 0, 1, 619039206, 619039211, 356674941, 356674946),
  (2, 5, 0, 1, 405465106, 405465111, 223143549, 223143554),
  (9, 20, 0, 1, 200670693, 200670698, 105360513, 105360518),
  (1, 10, 1, 60, 2195545360, 2195545365, 1605262611, 1605262616),
  (3, 20, 1, 60, 1732083291, 1732083296, 1199797503, 1199797508),
  (1, 5, 1, 60, 1382938754, 1382938759, 912115431, 912115436),
  (1, 4, 1, 60, 1094419542, 1094419547, 688971879, 688971884),
  (3, 10, 1, 60, 842268676, 842268681, 506650322, 506650327),
  (7, 20, 1, 60, 613174285, 613174290, 352499643, 352499648),
  (2, 5, 1, 60, 398765144, 398765149, 218968250, 218968255),
  (9, 20, 1, 60, 193136386, 193136391, 101185214, 101185219),
  (1, 10, 1, 20, 2192110764, 2192110769, 1596861105, 1596861110),
  (3, 20, 1, 20, 1726940234, 1726940239, 1191395997, 1191396002),
  (1, 5, 1, 20, 1376093061, 1376093066, 903713924, 903713929),
  (1, 4, 1, 20, 1085876991, 1085876996, 680570373, 680570378),
  (3, 10, 1, 20, 832034994, 832034999, 498248816, 498248821),
  (7, 20, 1, 20, 601255156, 601255161, 344098136, 344098141),
  (2, 5, 1, 20, 385166203, 385166208, 210566744, 210566749),
  (9, 20, 1, 20, 177863223, 177863228, 92783708, 92783713),
  (1, 10, 1, 10, 2186764109, 2186764114, 1584136107, 1584136112),
  (3, 20, 1, 10, 1718952146, 1718952151, 1178670999, 1178671004),
  (1, 5, 1, 10, 1365484282, 1365484287, 890988927, 890988932),
  (1, 4, 1, 10, 1072667883, 1072667888, 667845376, 667845381),
  (3, 10, 1, 10, 816245556, 816245561, 485523819, 485523824),
  (7, 20, 1, 10, 582905023, 582905028, 331373139, 331373144),
  (2, 5, 1, 10, 364274663, 364274668, 197841746, 197841751),
  (9, 20, 1, 10, 154449223, 154449228, 80058711, 80058716),
  (1, 10, 1, 5, 2175341336, 2175341341, 1558275532, 1558275537),
  (3, 20, 1, 5, 1701962411, 1701962416, 1152810424, 1152810429),
  (1, 5, 1, 5, 1343018929, 1343018934, 865128352, 865128357),
  (1, 4, 1, 5, 1044814802, 1044814807, 641984800, 641984805),
  (3, 10, 1, 5, 783089366, 783089371, 459663243, 459663248),
  (7, 20, 1, 5, 544527248, 544527253, 305512564, 305512569),
  (2, 5, 1, 5, 320753886, 320753891, 171981171, 171981176),
  (9, 20, 1, 5, 105861238, 105861243, 54198135, 54198140)
]

private theorem delay_regimes_40_checks :
    delayRegimes40.all checkDelayRegime = true := by
  decide +kernel

theorem delay_regime_sound (E : Rat → Rat) (hE : IsExp E)
    (row : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)
    (hchk : checkDelayRegime row = true) :
    let (qn, qd, dn, dd, thLoN, thHiN, sLoN, sHiN) := row
    let q : Rat := (qn : Rat) / (qd : Rat)
    let d : Rat := (dn : Rat) / (dd : Rat)
    let thLo : Rat := (thLoN : Rat) / (B_DEN : Rat)
    let thHi : Rat := (thHiN : Rat) / (B_DEN : Rat)
    let sLo : Rat := (sLoN : Rat) / (B_DEN : Rat)
    let sHi : Rat := (sHiN : Rat) / (B_DEN : Rat)
    0 < driftPoly q d ∧
    thLo < thHi ∧
    q * E thHi < 1 ∧
    phi E q d thLo < 1 ∧
    1 < phi E q d thHi ∧
    sLo < sHi ∧
    dlogPhi E q d sLo < 0 ∧
    0 < dlogPhi E q d sHi := by
  rcases row with ⟨qn, qd, dn, dd, thLoN, thHiN, sLoN, sHiN⟩
  dsimp only
  simp only [checkDelayRegime, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hqn, hq2⟩, hdd⟩, hthLo_pos⟩, hth_lt⟩, hsLo_pos⟩, hs_lt⟩, hdrift⟩,
    ⟨⟨⟨⟨hthLo_dom, heLo1_ge⟩, hq_eHi1⟩, harg1_dom⟩, hphi1_int⟩⟩,
    ⟨⟨⟨hthHi_dom, heLo2_ge⟩, hq_eHi2⟩, hphi2_int⟩⟩,
    ⟨⟨hsLo_dom, hq_eHi3⟩, hdlog3_int⟩⟩,
    ⟨⟨hsHi_dom, hq_eHi4⟩, hdlog4_int⟩⟩
  have hqd : 0 < qd := by omega
  have hD_r : (0 : Rat) < (B_DEN : Rat) := rat_natCast_pos (by decide)
  have h2 := phi_hi_sound hE hqn hq2 hdd hthHi_dom heLo2_ge hq_eHi2 hphi2_int
  exact ⟨drift_sound hqd hdd hdrift,
         rat_div_lt_div_of_pos (Rat.natCast_lt_natCast.mpr hth_lt) hD_r,
         h2.1,
         phi_lo_sound hE hqn hq2 hdd hthLo_dom heLo1_ge hq_eHi1 harg1_dom hphi1_int,
         h2.2,
         rat_div_lt_div_of_pos (Rat.natCast_lt_natCast.mpr hs_lt) hD_r,
         dlog_lo_sound hE hqn hq2 hdd hsLo_dom hq_eHi3 hdlog3_int,
         dlog_hi_sound hE hqn hq2 hdd hsHi_dom hq_eHi4 hdlog4_int⟩

/-- Master Bounded-Delay Certification Theorem (ALL 40 `(delta, q)` regimes in Table 2):
    For EVERY `E : Rat -> Rat` satisfying `E(x+y) = E(x) E(y)` and `1 + x <= E(x)`,
    every one of the 40 regimes satisfies exact drift safety `q < q_max(delta)`,
    strict pole safety `q * E(theta_hi) < 1`, certified Cramer-Lundberg root bracket
    `phi(theta_lo) < 1 < phi(theta_hi)`, and certified Chernoff minimizer bracket
    `dlogPhi(s_lo) < 0 < dlogPhi(s_hi)`. -/
theorem all_40_delay_regimes_certified (E : Rat → Rat) (hE : IsExp E) :
    ∀ row ∈ delayRegimes40,
      let (qn, qd, dn, dd, thLoN, thHiN, sLoN, sHiN) := row
      let q : Rat := (qn : Rat) / (qd : Rat)
      let d : Rat := (dn : Rat) / (dd : Rat)
      let thLo : Rat := (thLoN : Rat) / (B_DEN : Rat)
      let thHi : Rat := (thHiN : Rat) / (B_DEN : Rat)
      let sLo : Rat := (sLoN : Rat) / (B_DEN : Rat)
      let sHi : Rat := (sHiN : Rat) / (B_DEN : Rat)
      0 < driftPoly q d ∧
      thLo < thHi ∧
      q * E thHi < 1 ∧
      phi E q d thLo < 1 ∧
      1 < phi E q d thHi ∧
      sLo < sHi ∧
      dlogPhi E q d sLo < 0 ∧
      0 < dlogPhi E q d sHi := by
  intro row hmem
  exact delay_regime_sound E hE row (List.all_eq_true.mp delay_regimes_40_checks row hmem)

end Nakamoto2.Section11Delay
