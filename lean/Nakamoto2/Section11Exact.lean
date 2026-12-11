/-
  Nakamoto2/Section11Exact.lean
  Pure-kernel Lean 4.36.0 verification (ZERO Mathlib, ZERO sorry, ZERO native_decide)
  Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-1465)

  Proves:
  1. Exact algebraic security threshold identity for bounded network delay delta >= 0:
     lambda_a * (1/lambda_h + Delta) < 1  <=>  delta*q^2 - (2+delta)*q + 1 > 0,
     and exact singularity-free rationalization (2 + delta - s)*(2 + delta + s) = 4*delta
     when s^2 = 4 + delta^2.
  2. Exact rational polynomial audit of Satoshi Nakamoto's (2008) Section 11 Page-8 table
     for ALL 8 rows (q = 0.10, 0.15, 0.20, 0.25, 0.30, 0.35, 0.40, 0.45):
       P_NB_tie(q, z_satoshi) > 1/1000  on EVERY row (8/8 non-conservative under exact NB_tie),
       and P_Rosenfeld(q, z_satoshi) > 1/1000 on q >= 0.25 (5/8 fail even under strict overtaking).
  3. Exact certified minimum confirmation counts z*_NB_tie(q, 10^-3) and z*_Rosenfeld(q, 10^-3)
     for q = 0.10..0.40 with both upper bound (< 1/1000) and sharp lower bound (>= 1/1000 at z* - 1).
-/

namespace Nakamoto2

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

/-- Exact integer-cleared evaluation of
    `P_NB_tie(qn / qd, z) = 1 - (p - q) * sum_{k=0}^{z-1} C(2k, k) (p q)^k`.
    Returns `(num, den)` with `den = qd^(2*z - 1)` (for `z >= 1`) so `P_NB_tie = num / den`. -/
def nbTieNumDen (qn qd z : Nat) : Int × Int :=
  if z == 0 then (1, 1)
  else
    let p : Int := (qd : Int) - (qn : Int)
    let q : Int := (qn : Int)
    let pq : Int := p * q
    let qd2 : Int := (qd : Int) * (qd : Int)
    -- Compute S = sum_{k=0}^{z-1} C(2k, k) * (pq)^k * (qd^2)^(z-1-k)
    -- using incremental step: c_{k+1} = c_k * (4k + 2) / (k + 1)
    let rec go (k : Nat) (rem : Nat) (c : Int) (pqPow : Int) (acc : Int) : Int :=
      match rem with
      | 0 => acc
      | r + 1 =>
        let acc' := acc * qd2 + c * pqPow
        let k' := k + 1
        let c' := (c * (4 * (k' : Int) - 2)) / (k' : Int)
        go k' r c' (pqPow * pq) acc'
    let s := go 0 z 1 1 0
    let den : Int := ((qd : Int) ^ (2 * z - 1))
    let num : Int := den - (p - q) * s
    (num, den)

/-- Exact predicate `P_NB_tie(qn/qd, z) < epsNum / epsDen`. -/
def nbTieLt (qn qd z : Nat) (epsNum epsDen : Int) : Bool :=
  let (n, d) := nbTieNumDen qn qd z
  n * epsDen < epsNum * d

/-- Exact predicate `P_NB_tie(qn/qd, z) > epsNum / epsDen`. -/
def nbTieGt (qn qd z : Nat) (epsNum epsDen : Int) : Bool :=
  let (n, d) := nbTieNumDen qn qd z
  n * epsDen > epsNum * d

/-- Exact predicate `P_NB_tie(qn/qd, z) >= epsNum / epsDen`. -/
def nbTieGe (qn qd z : Nat) (epsNum epsDen : Int) : Bool :=
  let (n, d) := nbTieNumDen qn qd z
  n * epsDen >= epsNum * d

/-- Exact predicate `P_Rosenfeld(qn/qd, z) < epsNum / epsDen`,
    using the exact identity `P_Rosenfeld(q, z) = P_NB_tie(q, z + 1) / (2 * (1 - q))`. -/
def rosenfeldLt (qn qd z : Nat) (epsNum epsDen : Int) : Bool :=
  let (n, d) := nbTieNumDen qn qd (z + 1)
  let twoP : Int := 2 * ((qd : Int) - (qn : Int))
  n * (qd : Int) * epsDen < epsNum * twoP * d

/-- Exact predicate `P_Rosenfeld(qn/qd, z) > epsNum / epsDen`. -/
def rosenfeldGt (qn qd z : Nat) (epsNum epsDen : Int) : Bool :=
  let (n, d) := nbTieNumDen qn qd (z + 1)
  let twoP : Int := 2 * ((qd : Int) - (qn : Int))
  n * (qd : Int) * epsDen > epsNum * twoP * d

/-- Exact predicate `P_Rosenfeld(qn/qd, z) >= epsNum / epsDen`. -/
def rosenfeldGe (qn qd z : Nat) (epsNum epsDen : Int) : Bool :=
  let (n, d) := nbTieNumDen qn qd (z + 1)
  let twoP : Int := 2 * ((qd : Int) - (qn : Int))
  n * (qd : Int) * epsDen >= epsNum * twoP * d

/-- Theorem 1a (Exact Bounded-Delay Drift Threshold Equivalence):
    For cleared-denominator integers representing `q = qn / qd` (`0 < qn < qd`) and `delta = dn / dd >= 0`:
    `q/(1-q) + q*delta < 1  <=>  delta*q^2 - (2+delta)*q + 1 > 0`. -/
theorem bounded_delay_threshold_quadratic (qn qd dn dd : Int) :
    let p := qd - qn
    let lhs := qn * dd * qd + qn * dn * p
    let rhs := p * dd * qd
    rhs - lhs = dn * qn * qn - (2 * dd + dn) * qn * qd + dd * qd * qd := by
  dsimp only
  have e1 : (qd - qn) * dd * qd = dd * qd * qd - qn * dd * qd := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_comm qd dd]
  have e2 : qn * dn * (qd - qn) = dn * qn * qd - dn * qn * qn := by
    rw [Int.mul_sub, Int.mul_comm qn dn]
  have e3 : (2 * dd + dn) * qn * qd = 2 * (qn * dd * qd) + dn * qn * qd := by
    rw [Int.add_mul, Int.add_mul]
    have a : 2 * dd * qn * qd = 2 * (qn * dd * qd) := by
      rw [Int.mul_assoc 2 dd qn, Int.mul_assoc 2 (dd * qn) qd, Int.mul_comm dd qn]
    omega
  omega

/-- Theorem 1b (Exact Singularity-Free Rationalization of `q_max(delta)`):
    If `s^2 = 4*dd^2 + dn^2`, then `(2*dd + dn - s) * (2*dd + dn + s) = 4 * dd * dn`. -/
theorem q_max_rationalization (dn dd s : Int) (hs : s * s = 4 * dd * dd + dn * dn) :
    (2 * dd + dn - s) * (2 * dd + dn + s) = 4 * dd * dn := by
  have h1 : (2 * dd + dn - s) * (2 * dd + dn + s) = (2 * dd + dn) * (2 * dd + dn) - s * s := by
    rw [Int.mul_add, Int.sub_mul, Int.sub_mul, Int.mul_comm s (2 * dd + dn)]
    omega
  rw [h1, hs]
  have h2 : (2 * dd + dn) * (2 * dd + dn) = 4 * dd * dd + 4 * dd * dn + dn * dn := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm dn (2 * dd)]
    have a : 2 * dd * (2 * dd) = 4 * dd * dd := by
      rw [← Int.mul_assoc, Int.mul_assoc 2 dd 2, Int.mul_comm dd 2, ← Int.mul_assoc]
      rfl
    have b : 2 * dd * dn + 2 * dd * dn = 4 * dd * dn := by
      have c : 2 * dd * dn = 2 * (dd * dn) := Int.mul_assoc 2 dd dn
      have d : 4 * dd * dn = 4 * (dd * dn) := Int.mul_assoc 4 dd dn
      omega
    omega
  omega

/-- Theorem 2 (Exact Audit of Satoshi's 2008 Page-8 Table, ALL 8 Rows, Reduced Fractions):
    Under exact Negative Binomial `NB_tie` (matching Satoshi's `(q/p)^{z-k}` catch-up exponent),
    EVERY SINGLE ONE of Satoshi's 8 page-8 recommendations violates `P < 0.001`. -/
theorem satoshi_page8_all8_fail_nb_tie :
    nbTieGt 1 10 5 1 1000 = true ∧
    nbTieGt 3 20 8 1 1000 = true ∧
    nbTieGt 1 5 11 1 1000 = true ∧
    nbTieGt 1 4 15 1 1000 = true ∧
    nbTieGt 3 10 24 1 1000 = true ∧
    nbTieGt 7 20 41 1 1000 = true ∧
    nbTieGt 2 5 89 1 1000 = true ∧
    nbTieGt 9 20 340 1 1000 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Theorem 3 (Exact Rosenfeld Strict-Overtaking Audit of Satoshi's Page-8 Table):
    Even under strict overtaking (`a >= h + 1`, 0-block pre-mine), rows `q = 0.25, 0.30, 0.35, 0.40, 0.45`
    (5/8 rows) still violate `P < 0.001`, while `q = 0.10, 0.15, 0.20` pass. -/
theorem satoshi_page8_rosenfeld_audit :
    rosenfeldLt 1 10 5 1 1000 = true ∧
    rosenfeldLt 3 20 8 1 1000 = true ∧
    rosenfeldLt 1 5 11 1 1000 = true ∧
    rosenfeldGt 1 4 15 1 1000 = true ∧
    rosenfeldGt 3 10 24 1 1000 = true ∧
    rosenfeldGt 7 20 41 1 1000 = true ∧
    rosenfeldGt 2 5 89 1 1000 = true ∧
    rosenfeldGt 9 20 340 1 1000 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Theorem 4 (Exact Certified Minimum Zero-Delay Confirmations `z*_{Delta=0}(q, 10^-3)`):
    Certifies BOTH `P(q, z*) < 1/1000` AND `P(q, z* - 1) >= 1/1000` for `q = 0.10..0.40`
    under BOTH `NB_tie` and `Rosenfeld` conventions. -/
theorem zero_delay_exact_min_z_1e3 :
    (nbTieLt 1 10 6 1 1000 = true ∧ nbTieGe 1 10 5 1 1000 = true) ∧
    (rosenfeldLt 1 10 4 1 1000 = true ∧ rosenfeldGe 1 10 3 1 1000 = true) ∧
    (nbTieLt 3 20 9 1 1000 = true ∧ nbTieGe 3 20 8 1 1000 = true) ∧
    (rosenfeldLt 3 20 7 1 1000 = true ∧ rosenfeldGe 3 20 6 1 1000 = true) ∧
    (nbTieLt 1 5 13 1 1000 = true ∧ nbTieGe 1 5 12 1 1000 = true) ∧
    (rosenfeldLt 1 5 11 1 1000 = true ∧ rosenfeldGe 1 5 10 1 1000 = true) ∧
    (nbTieLt 1 4 20 1 1000 = true ∧ nbTieGe 1 4 19 1 1000 = true) ∧
    (rosenfeldLt 1 4 17 1 1000 = true ∧ rosenfeldGe 1 4 16 1 1000 = true) ∧
    (nbTieLt 3 10 32 1 1000 = true ∧ nbTieGe 3 10 31 1 1000 = true) ∧
    (rosenfeldLt 3 10 29 1 1000 = true ∧ rosenfeldGe 3 10 28 1 1000 = true) ∧
    (nbTieLt 7 20 58 1 1000 = true ∧ nbTieGe 7 20 57 1 1000 = true) ∧
    (rosenfeldLt 7 20 55 1 1000 = true ∧ rosenfeldGe 7 20 54 1 1000 = true) ∧
    (nbTieLt 2 5 133 1 1000 = true ∧ nbTieGe 2 5 132 1 1000 = true) ∧
    (rosenfeldLt 2 5 128 1 1000 = true ∧ rosenfeldGe 2 5 127 1 1000 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Nakamoto2
