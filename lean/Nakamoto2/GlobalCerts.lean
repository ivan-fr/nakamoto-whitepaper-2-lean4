/-
  Nakamoto2/GlobalCerts.lean
  Pure-kernel Lean 4.36.0 proofs (ZERO Mathlib, ZERO sorry, ZERO native_decide)
  Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-4165)

  Instantiates `GlobalParam.general_infinite_bellman_param` and `GlobalParam.gamma1_global_optimality`
  across ALL 17 regimes of Table 3 PLUS the sharp `gamma = 0` honesty threshold `alpha = 32939/100000`
  (18 global infinite-state Bellman proofs in pure-kernel Lean 4!):
  - 4 exact zero-gap honest-optimal Table 3 regimes: `(1/4, 1/2)` (Global.lean), `(1/6, 3/4)`, `(3/10, 1/4)`, `(8/25, 0)`
  - Sharp zero-gap honest-optimal `gamma = 0` threshold: `(32939/100000, 0)` (`rho* = 0.32939`)
  - All 5 `gamma = 1` Table 3 regimes (via universal `gamma1_global_optimality`)
  - All 8 remaining finite-core Table 3 upper bounds: `(1/3, 0)`, `(3/10, 1/2)`, `(7/20, 0)`,
    `(7/20, 1/2)`, `(2/5, 0)`, `(2/5, 1/2)`, `(9/20, 0)`, `(9/20, 1/2)`
-/

import Nakamoto2.GlobalParam
import Std

namespace Nakamoto2.GlobalCerts

open Nakamoto2.GlobalParam
open Nakamoto2.Section11Theory

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-! ### Fast Zero-GCD Unreduced Rational Arithmetic `UQ` with Exact Soundness to `Rat` -/

structure UQ where
  num : Int
  den : Nat

namespace UQ

def toRat (q : UQ) : Rat := (q.num : Rat) / (q.den : Rat)
def ofNat (n : Nat) : UQ := ⟨(n : Int), 1⟩
def neg (a : UQ) : UQ := ⟨-a.num, a.den⟩
def add (a b : UQ) : UQ :=
  if a.den == b.den then ⟨a.num + b.num, a.den⟩
  else ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩
def sub (a b : UQ) : UQ :=
  if a.den == b.den then ⟨a.num - b.num, a.den⟩
  else ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩
def mul (a b : UQ) : UQ := ⟨a.num * b.num, a.den * b.den⟩
def pow (a : UQ) : Nat → UQ
  | 0 => ⟨1, 1⟩
  | n + 1 =>
    let p := pow a n
    ⟨p.num * a.num, p.den * a.den⟩
def leB (a b : UQ) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def ltB (a b : UQ) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))
def eqB (a b : UQ) : Bool := decide (a.num * (b.den : Int) = b.num * (a.den : Int))
def maxUQ (a b : UQ) : UQ := if leB a b then b else a

theorem ofNat_toRat (n : Nat) : (ofNat n).toRat = (n : Rat) := by
  unfold toRat ofNat
  change (n : Rat) / (1 : Rat) = (n : Rat)
  rw [Rat.div_def]; grind

theorem neg_toRat (a : UQ) : (neg a).toRat = -a.toRat := by
  unfold toRat neg
  have h : ((-a.num : Int) : Rat) = -(a.num : Rat) := by
    have := Rat.intCast_sub 0 a.num; grind
  rw [h, Rat.div_def, Rat.div_def]; grind

theorem add_den_pos {a b : UQ} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (add a b).den := by
  unfold add; split
  · exact ha
  · exact Nat.mul_pos ha hb

theorem sub_den_pos {a b : UQ} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (sub a b).den := by
  unfold sub; split
  · exact ha
  · exact Nat.mul_pos ha hb

theorem mul_den_pos {a b : UQ} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (mul a b).den :=
  Nat.mul_pos ha hb

theorem pow_den_pos {a : UQ} (ha : 0 < a.den) (n : Nat) : 0 < (pow a n).den := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih ha

theorem maxUQ_den_pos {a b : UQ} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (maxUQ a b).den := by
  unfold maxUQ; split <;> assumption

theorem add_toRat {a b : UQ} (ha : 0 < a.den) (hb : 0 < b.den) :
    (add a b).toRat = a.toRat + b.toRat := by
  unfold add toRat
  have har := rat_natCast_pos ha
  have hbr := rat_natCast_pos hb
  split
  · rename_i heq
    have hd : a.den = b.den := beq_iff_eq.mp heq
    rw [hd, Rat.intCast_add, Rat.div_def, Rat.div_def, Rat.div_def]; grind
  · rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.natCast_mul]
    have hprod_ne : (a.den : Rat) * (b.den : Rat) ≠ 0 := by have := Rat.mul_pos har hbr; grind
    have hc : ((a.num : Rat) / (a.den : Rat) + (b.num : Rat) / (b.den : Rat)) *
        ((a.den : Rat) * (b.den : Rat)) =
        (a.num : Rat) * (b.den : Rat) + (b.num : Rat) * (a.den : Rat) := by
      have ha' := Rat.div_mul_cancel (a := (a.num : Rat)) (b := (a.den : Rat)) (by grind)
      have hb' := Rat.div_mul_cancel (a := (b.num : Rat)) (b := (b.den : Rat)) (by grind)
      calc _ = ((a.num : Rat) / (a.den : Rat) * (a.den : Rat)) * (b.den : Rat) +
              ((b.num : Rat) / (b.den : Rat) * (b.den : Rat)) * (a.den : Rat) := by grind
        _ = _ := by rw [ha', hb']
    calc ((a.num : Rat) * (b.den : Rat) + (b.num : Rat) * (a.den : Rat)) / ((a.den : Rat) * (b.den : Rat))
        = (((a.num : Rat) / (a.den : Rat) + (b.num : Rat) / (b.den : Rat)) * ((a.den : Rat) * (b.den : Rat))) /
          ((a.den : Rat) * (b.den : Rat)) := by rw [hc]
      _ = (a.num : Rat) / (a.den : Rat) + (b.num : Rat) / (b.den : Rat) := Rat.mul_div_cancel hprod_ne

theorem sub_toRat {a b : UQ} (ha : 0 < a.den) (hb : 0 < b.den) :
    (sub a b).toRat = a.toRat - b.toRat := by
  unfold sub toRat
  have har := rat_natCast_pos ha
  have hbr := rat_natCast_pos hb
  split
  · rename_i heq
    have hd : a.den = b.den := beq_iff_eq.mp heq
    rw [hd, Rat.intCast_sub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
  · rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.natCast_mul]
    have hprod_ne : (a.den : Rat) * (b.den : Rat) ≠ 0 := by have := Rat.mul_pos har hbr; grind
    have hc : ((a.num : Rat) / (a.den : Rat) - (b.num : Rat) / (b.den : Rat)) *
        ((a.den : Rat) * (b.den : Rat)) =
        (a.num : Rat) * (b.den : Rat) - (b.num : Rat) * (a.den : Rat) := by
      have ha' := Rat.div_mul_cancel (a := (a.num : Rat)) (b := (a.den : Rat)) (by grind)
      have hb' := Rat.div_mul_cancel (a := (b.num : Rat)) (b := (b.den : Rat)) (by grind)
      calc _ = ((a.num : Rat) / (a.den : Rat) * (a.den : Rat)) * (b.den : Rat) -
              ((b.num : Rat) / (b.den : Rat) * (b.den : Rat)) * (a.den : Rat) := by grind
        _ = _ := by rw [ha', hb']
    calc ((a.num : Rat) * (b.den : Rat) - (b.num : Rat) * (a.den : Rat)) / ((a.den : Rat) * (b.den : Rat))
        = (((a.num : Rat) / (a.den : Rat) - (b.num : Rat) / (b.den : Rat)) * ((a.den : Rat) * (b.den : Rat))) /
          ((a.den : Rat) * (b.den : Rat)) := by rw [hc]
      _ = (a.num : Rat) / (a.den : Rat) - (b.num : Rat) / (b.den : Rat) := Rat.mul_div_cancel hprod_ne

theorem mul_toRat {a b : UQ} (ha : 0 < a.den) (hb : 0 < b.den) :
    (mul a b).toRat = a.toRat * b.toRat := by
  unfold mul toRat
  have har := rat_natCast_pos ha
  have hbr := rat_natCast_pos hb
  rw [Rat.intCast_mul, Rat.natCast_mul]
  have hprod_ne : (a.den : Rat) * (b.den : Rat) ≠ 0 := by have := Rat.mul_pos har hbr; grind
  have hc : ((a.num : Rat) / (a.den : Rat)) * ((b.num : Rat) / (b.den : Rat)) *
      ((a.den : Rat) * (b.den : Rat)) = (a.num : Rat) * (b.num : Rat) := by
    calc _ = ((a.num : Rat) / (a.den : Rat) * (a.den : Rat)) *
            ((b.num : Rat) / (b.den : Rat) * (b.den : Rat)) := by grind
      _ = _ := by rw [Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)]
  rw [← hc, Rat.mul_div_cancel hprod_ne]

theorem pow_toRat {a : UQ} (ha : 0 < a.den) (n : Nat) :
    (pow a n).toRat = a.toRat ^ n := by
  induction n with
  | zero =>
    unfold pow toRat
    rw [Rat.pow_zero]; grind
  | succ n ih =>
    have hmul : (pow a (n + 1)).toRat = (mul (pow a n) a).toRat := rfl
    rw [hmul, mul_toRat (pow_den_pos ha n) ha, ih, Rat.pow_succ]

theorem leB_sound {a b : UQ} (ha : 0 < a.den) (hb : 0 < b.den) (h : leB a b = true) :
    a.toRat ≤ b.toRat := by
  simp only [leB, decide_eq_true_eq] at h
  have har := rat_natCast_pos ha
  have hbr := rat_natCast_pos hb
  have hr : ((a.num * (b.den : Int) : Int) : Rat) ≤ ((b.num * (a.den : Int) : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr h
  rw [Rat.intCast_mul, Rat.intCast_mul] at hr
  change (a.num : Rat) * (b.den : Rat) ≤ (b.num : Rat) * (a.den : Rat) at hr
  unfold toRat
  rw [rat_div_le_iff har]
  have hc : ((b.num : Rat) / (b.den : Rat)) * (a.den : Rat) * (b.den : Rat) = (b.num : Rat) * (a.den : Rat) := by
    calc _ = ((b.num : Rat) / (b.den : Rat) * (b.den : Rat)) * (a.den : Rat) := by grind
      _ = _ := by rw [Rat.div_mul_cancel (by grind)]
  apply Classical.byContradiction; intro hnot
  have := Rat.mul_pos (show 0 < (a.num : Rat) - (b.num : Rat) / (b.den : Rat) * (a.den : Rat) by grind) hbr
  grind

theorem leB_iff {a b : UQ} (ha : 0 < a.den) (hb : 0 < b.den) :
    leB a b = true ↔ a.toRat ≤ b.toRat := by
  constructor
  · exact leB_sound ha hb
  · intro h
    simp only [leB, decide_eq_true_eq]
    have har := rat_natCast_pos ha
    have hbr := rat_natCast_pos hb
    unfold toRat at h
    have h1 := (rat_div_le_iff har).mp h
    have hm := Rat.mul_nonneg (show 0 ≤ (b.num : Rat) / (b.den : Rat) * (a.den : Rat) - (a.num : Rat) by grind)
      (Rat.le_of_lt hbr)
    have hc : ((b.num : Rat) / (b.den : Rat)) * (a.den : Rat) * (b.den : Rat) = (b.num : Rat) * (a.den : Rat) := by
      calc _ = ((b.num : Rat) / (b.den : Rat) * (b.den : Rat)) * (a.den : Rat) := by grind
        _ = _ := by rw [Rat.div_mul_cancel (by grind)]
    have hr : ((a.num * (b.den : Int) : Int) : Rat) ≤ ((b.num * (a.den : Int) : Int) : Rat) := by
      rw [Rat.intCast_mul, Rat.intCast_mul]
      change (a.num : Rat) * (b.den : Rat) ≤ (b.num : Rat) * (a.den : Rat)
      grind
    exact Rat.intCast_le_intCast.mp hr

theorem maxUQ_toRat {a b : UQ} (ha : 0 < a.den) (hb : 0 < b.den) :
    (maxUQ a b).toRat = max a.toRat b.toRat := by
  unfold maxUQ
  change (if leB a b = true then b else a).toRat = if a.toRat ≤ b.toRat then b.toRat else a.toRat
  split
  · rename_i h
    have hle := (leB_iff ha hb).mp h
    split
    · rfl
    · contradiction
  · rename_i h
    have hnot : ¬ (a.toRat ≤ b.toRat) := fun hle => h ((leB_iff ha hb).mpr hle)
    split
    · contradiction
    · rfl

end UQ

/-! ### Fast Zero-GCD Bellman Certificate Checker with Complete Soundness to `GlobalParam` -/

/-- Parameters for a fast zero-GCD certificate, pre-storing exact derived rational constants
    `p = 1 - α`, `r = α / (1 - α)`, `uScale = (1 - ρ) / (1 - 2*α)`, `oneMRho = 1 - ρ`,
    `gp = γ * (1 - α)`, `ogp = (1 - γ) * (1 - α)`. -/
structure CertParams where
  α : UQ
  γ : UQ
  ρ : UQ
  k0 : UQ
  p : UQ
  r : UQ
  uScale : UQ
  oneMRho : UQ
  gp : UQ
  ogp : UQ
  M : Nat
  coreD : Nat

def uPlaneUQ (cp : CertParams) (a h : Nat) : UQ :=
  -- uScale * (p * a - α * (h + 1)) + k0
  UQ.add (UQ.mul cp.uScale (UQ.sub (UQ.mul cp.p (UQ.ofNat a)) (UQ.mul cp.α (UQ.ofNat (h + 1))))) cp.k0

def vTailUQ (cp : CertParams) (a h : Nat) : UQ :=
  -- -ρ * h + (h + 1 + k0) * r^(h - a + 1)
  UQ.add (UQ.neg (UQ.mul cp.ρ (UQ.ofNat h)))
    (UQ.mul (UQ.add (UQ.ofNat (h + 1)) cp.k0) (UQ.pow cp.r (h - a + 1)))

def vDiagUQ (cp : CertParams) (v011 : UQ) (h : Nat) : UQ :=
  -- α * U(h+1, h) + gp * (oneMRho * h + v011) + ogp * T(h, h+1)
  UQ.add (UQ.mul cp.α (uPlaneUQ cp (h + 1) h))
    (UQ.add (UQ.mul cp.gp (UQ.add (UQ.mul cp.oneMRho (UQ.ofNat h)) v011))
            (UQ.mul cp.ogp (vTailUQ cp h (h + 1))))

def stitchedUQ (cp : CertParams) (vCore : Nat → Nat → Nat → UQ) (a h f : Nat) : UQ :=
  if a ≤ cp.M ∧ h ≤ cp.M then vCore a h f
  else if a > h then uPlaneUQ cp a h
  else if a = h ∧ f ≠ 0 then UQ.maxUQ (vTailUQ cp h h) (vDiagUQ cp (vCore 0 1 1) h)
  else vTailUQ cp a h

def cellUQ (cp : CertParams) (vCore : Nat → Nat → Nat → UQ) (a h f : Nat) : Bool :=
  let V := stitchedUQ cp vCore
  let cur := V a h f
  let okAdopt := UQ.leB (UQ.neg (UQ.mul cp.ρ (UQ.ofNat h))) cur
  let okOv := if a > h then UQ.leB (UQ.add (UQ.mul cp.oneMRho (UQ.ofNat (h + 1))) (V (a - h - 1) 0 0)) cur else true
  let okW := if f ≠ 2 then
      UQ.leB (UQ.add (UQ.mul cp.α (V (a + 1) h 0)) (UQ.mul cp.p (V a (h + 1) 1))) cur
    else
      UQ.leB (UQ.add (UQ.mul cp.α (V (a + 1) h 2))
        (UQ.add (UQ.mul cp.gp (UQ.add (UQ.mul cp.oneMRho (UQ.ofNat h)) (V (a - h) 1 1)))
                (UQ.mul cp.ogp (V a (h + 1) 1)))) cur
  let okM := if f = 1 && a ≥ h && h ≥ 1 then UQ.leB (V a h 2) cur else true
  okAdopt && okOv && okW && okM

def checkCertUQ (cp : CertParams) (vCore : Nat → Nat → Nat → UQ) : Bool :=
  let one := UQ.ofNat 1
  let zero := UQ.ofNat 0
  let half : UQ := ⟨1, 2⟩
  let dom := decide (1 ≤ cp.M) && decide (0 < cp.coreD) &&
    decide (0 < cp.α.den) && decide (0 < cp.γ.den) && decide (0 < cp.ρ.den) &&
    decide (0 < cp.k0.den) && decide (0 < cp.p.den) && decide (0 < cp.r.den) &&
    decide (0 < cp.uScale.den) && decide (0 < cp.oneMRho.den) &&
    decide (0 < cp.gp.den) && decide (0 < cp.ogp.den) &&
    -- Derived constant equations
    UQ.eqB cp.p (UQ.sub one cp.α) &&
    UQ.eqB (UQ.mul cp.r cp.p) cp.α &&
    UQ.eqB cp.oneMRho (UQ.sub one cp.ρ) &&
    UQ.eqB (UQ.mul cp.uScale (UQ.sub one (UQ.mul (UQ.ofNat 2) cp.α))) cp.oneMRho &&
    UQ.eqB cp.gp (UQ.mul cp.γ cp.p) &&
    UQ.eqB cp.ogp (UQ.mul (UQ.sub one cp.γ) cp.p) &&
    -- Range inequalities
    UQ.ltB zero cp.α && UQ.ltB cp.α half &&
    UQ.leB zero cp.γ && UQ.leB cp.γ one &&
    UQ.leB cp.α cp.ρ && UQ.leB cp.ρ cp.r && UQ.leB zero cp.k0 &&
    UQ.leB (UQ.mul cp.α cp.r) cp.ρ && UQ.leB (UQ.pow cp.r 3) cp.ρ &&
    UQ.eqB (vCore 0 0 0) zero
  let edges := (List.range cp.M).all (fun i =>
    let d := i + 1
    UQ.leB (vCore d 0 0) (uPlaneUQ cp d 0) &&
    UQ.leB (vCore d 1 1) (uPlaneUQ cp d 1))
  let diags :=
    UQ.leB (vTailUQ cp (cp.M + 1) (cp.M + 1)) (uPlaneUQ cp (cp.M + 1) (cp.M + 1)) &&
    UQ.leB (UQ.sub (vTailUQ cp (cp.M + 2) (cp.M + 2)) (vTailUQ cp (cp.M + 1) (cp.M + 1))) cp.oneMRho &&
    UQ.leB (vDiagUQ cp (vCore 0 1 1) (cp.M + 1)) (uPlaneUQ cp (cp.M + 1) (cp.M + 1)) &&
    UQ.leB (UQ.sub (vDiagUQ cp (vCore 0 1 1) (cp.M + 2)) (vDiagUQ cp (vCore 0 1 1) (cp.M + 1))) cp.oneMRho
  let box := (List.range (cp.M + 2)).all (fun a =>
    (List.range (cp.M + 2)).all (fun h =>
      (List.range 3).all (fun f =>
        if f = 2 && !(h ≤ a && 1 ≤ h) then true
        else cellUQ cp vCore a h f)))
  dom && edges && diags && box

private theorem uq_eqB_sound {a b : UQ} (ha : 0 < a.den) (hb : 0 < b.den) (h : UQ.eqB a b = true) :
    a.toRat = b.toRat := by
  simp only [UQ.eqB, decide_eq_true_eq] at h
  have har := rat_natCast_pos ha
  have hbr := rat_natCast_pos hb
  have hr : ((a.num * (b.den : Int) : Int) : Rat) = ((b.num * (a.den : Int) : Int) : Rat) := by
    rw [h]
  rw [Rat.intCast_mul, Rat.intCast_mul] at hr
  change (a.num : Rat) * (b.den : Rat) = (b.num : Rat) * (a.den : Rat) at hr
  unfold UQ.toRat
  have hne : (a.den : Rat) * (b.den : Rat) ≠ 0 := by have := Rat.mul_pos har hbr; grind
  have h1 : (a.num : Rat) / (a.den : Rat) * ((a.den : Rat) * (b.den : Rat)) = (a.num : Rat) * (b.den : Rat) := by
    calc _ = ((a.num : Rat) / (a.den : Rat) * (a.den : Rat)) * (b.den : Rat) := by grind
      _ = _ := by rw [Rat.div_mul_cancel (by grind)]
  have h2 : (b.num : Rat) / (b.den : Rat) * ((a.den : Rat) * (b.den : Rat)) = (b.num : Rat) * (a.den : Rat) := by
    calc _ = ((b.num : Rat) / (b.den : Rat) * (b.den : Rat)) * (a.den : Rat) := by grind
      _ = _ := by rw [Rat.div_mul_cancel (by grind)]
  grind

private theorem uq_ltB_sound {a b : UQ} (ha : 0 < a.den) (hb : 0 < b.den) (h : UQ.ltB a b = true) :
    a.toRat < b.toRat := by
  simp only [UQ.ltB, decide_eq_true_eq] at h
  have har := rat_natCast_pos ha
  have hbr := rat_natCast_pos hb
  have hr : ((a.num * (b.den : Int) : Int) : Rat) < ((b.num * (a.den : Int) : Int) : Rat) :=
    Rat.intCast_lt_intCast.mpr h
  rw [Rat.intCast_mul, Rat.intCast_mul] at hr
  change (a.num : Rat) * (b.den : Rat) < (b.num : Rat) * (a.den : Rat) at hr
  unfold UQ.toRat
  rw [rat_div_lt_iff har]
  have hc : ((b.num : Rat) / (b.den : Rat)) * (a.den : Rat) * (b.den : Rat) = (b.num : Rat) * (a.den : Rat) := by
    calc _ = ((b.num : Rat) / (b.den : Rat) * (b.den : Rat)) * (a.den : Rat) := by grind
      _ = _ := by rw [Rat.div_mul_cancel (by grind)]
  apply Classical.byContradiction; intro hnot
  have := Rat.mul_nonneg (show 0 ≤ (a.num : Rat) - (b.num : Rat) / (b.den : Rat) * (a.den : Rat) by grind)
    (Rat.le_of_lt hbr)
  grind

/-- Complete soundness of the zero-GCD checker `checkCertUQ`:
    bridges directly into `GlobalParam.general_infinite_bellman_param`! -/
theorem cert_uq_sound (cp : CertParams) (vCore : Nat → Nat → Nat → UQ)
    (hden : ∀ a h f, (vCore a h f).den = cp.coreD)
    (hchk : checkCertUQ cp vCore = true) :
    let V := stitchedV cp.α.toRat cp.γ.toRat cp.ρ.toRat cp.k0.toRat cp.M (fun a h f => (vCore a h f).toRat)
    (∀ a h f, f < 3 → (f = 2 → a ≥ h ∧ h ≥ 1) → Cell cp.α.toRat cp.γ.toRat cp.ρ.toRat V a h f) ∧
    (∀ r w, Policy cp.α.toRat cp.γ.toRat 0 0 0 r w → r ≤ cp.ρ.toRat * w) ∧
    (∀ R W : Nat → Rat, (∀ n, Policy cp.α.toRat cp.γ.toRat 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W cp.ρ.toRat) := by
  simp only [checkCertUQ, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hdom, hedges⟩, ⟨⟨⟨hTa_b, hTs_b⟩, hDa_b⟩, hDs_b⟩⟩, hbox⟩
  rcases hdom with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hcoreD⟩, hαd⟩, hγd⟩, hρd⟩, hk0d⟩, hpd⟩, hrd⟩,
    huSd⟩, h1mρd⟩, hgpd⟩, hogpd⟩, hp_eq⟩, hr_eq⟩, h1mρ_eq⟩, huS_eq⟩, hgp_eq⟩, hogp_eq⟩,
    hα0_b⟩, hα1_b⟩, hγ0_b⟩, hγ1_b⟩, hρlo_b⟩, hρhi_b⟩, hk0_b⟩, hxr_b⟩, hr3_b⟩, hroot_b⟩
  have h1d : 0 < (UQ.ofNat 1).den := by decide
  have h0d : 0 < (UQ.ofNat 0).den := by decide
  have h2d : 0 < (UQ.ofNat 2).den := by decide
  have hhalfd : 0 < (⟨1, 2⟩ : UQ).den := by decide
  have hcd : ∀ a h f, 0 < (vCore a h f).den := fun a h f => by rw [hden]; exact hcoreD
  have hα0 : 0 < cp.α.toRat := by
    have := uq_ltB_sound h0d hαd hα0_b; rw [UQ.ofNat_toRat] at this; exact this
  have hα1 : cp.α.toRat < 1 / 2 := by
    have := uq_ltB_sound hαd hhalfd hα1_b
    have hhalf : (⟨1, 2⟩ : UQ).toRat = (1 / 2 : Rat) := by unfold UQ.toRat; grind
    rw [hhalf] at this; exact this
  have hγ0 : 0 ≤ cp.γ.toRat := by
    have := UQ.leB_sound h0d hγd hγ0_b; rw [UQ.ofNat_toRat] at this; exact this
  have hγ1 : cp.γ.toRat ≤ 1 := by
    have := UQ.leB_sound hγd h1d hγ1_b; rw [UQ.ofNat_toRat] at this; exact this
  have hp_val : cp.p.toRat = 1 - cp.α.toRat := by
    have := uq_eqB_sound hpd (UQ.sub_den_pos h1d hαd) hp_eq
    rw [UQ.sub_toRat h1d hαd, UQ.ofNat_toRat] at this; exact this
  have hr_val : cp.r.toRat = cp.α.toRat / (1 - cp.α.toRat) := by
    have := uq_eqB_sound (UQ.mul_den_pos hrd hpd) hαd hr_eq
    rw [UQ.mul_toRat hrd hpd, hp_val] at this
    have hpne : 1 - cp.α.toRat ≠ 0 := by grind
    calc cp.r.toRat = cp.r.toRat * (1 - cp.α.toRat) / (1 - cp.α.toRat) := (Rat.mul_div_cancel hpne).symm
      _ = cp.α.toRat / (1 - cp.α.toRat) := by rw [this]
  have h1mρ_val : cp.oneMRho.toRat = 1 - cp.ρ.toRat := by
    have := uq_eqB_sound h1mρd (UQ.sub_den_pos h1d hρd) h1mρ_eq
    rw [UQ.sub_toRat h1d hρd, UQ.ofNat_toRat] at this; exact this
  have huS_val : cp.uScale.toRat = (1 - cp.ρ.toRat) / (1 - 2 * cp.α.toRat) := by
    have h12d := UQ.sub_den_pos h1d (UQ.mul_den_pos h2d hαd)
    have := uq_eqB_sound (UQ.mul_den_pos huSd h12d) h1mρd huS_eq
    rw [UQ.mul_toRat huSd h12d, UQ.sub_toRat h1d (UQ.mul_den_pos h2d hαd),
        UQ.mul_toRat h2d hαd, UQ.ofNat_toRat, UQ.ofNat_toRat, h1mρ_val] at this
    have h12ne : 1 - 2 * cp.α.toRat ≠ 0 := by grind
    change cp.uScale.toRat * (1 - 2 * cp.α.toRat) = 1 - cp.ρ.toRat at this
    calc cp.uScale.toRat = cp.uScale.toRat * (1 - 2 * cp.α.toRat) / (1 - 2 * cp.α.toRat) :=
          (Rat.mul_div_cancel h12ne).symm
      _ = (1 - cp.ρ.toRat) / (1 - 2 * cp.α.toRat) := by rw [this]
  have hgp_val : cp.gp.toRat = cp.γ.toRat * (1 - cp.α.toRat) := by
    have := uq_eqB_sound hgpd (UQ.mul_den_pos hγd hpd) hgp_eq
    rw [UQ.mul_toRat hγd hpd, hp_val] at this; exact this
  have hogp_val : cp.ogp.toRat = (1 - cp.γ.toRat) * (1 - cp.α.toRat) := by
    have := uq_eqB_sound hogpd (UQ.mul_den_pos (UQ.sub_den_pos h1d hγd) hpd) hogp_eq
    rw [UQ.mul_toRat (UQ.sub_den_pos h1d hγd) hpd, UQ.sub_toRat h1d hγd, UQ.ofNat_toRat, hp_val] at this
    exact this
  have hρ_lo : cp.α.toRat ≤ cp.ρ.toRat := UQ.leB_sound hαd hρd hρlo_b
  have hρ_hi : cp.ρ.toRat ≤ cp.α.toRat / (1 - cp.α.toRat) := by
    have := UQ.leB_sound hρd hrd hρhi_b; rw [hr_val] at this; exact this
  have hk0 : 0 ≤ cp.k0.toRat := by
    have := UQ.leB_sound h0d hk0d hk0_b; rw [UQ.ofNat_toRat] at this; exact this
  have hxr : cp.α.toRat * (cp.α.toRat / (1 - cp.α.toRat)) ≤ cp.ρ.toRat := by
    have := UQ.leB_sound (UQ.mul_den_pos hαd hrd) hρd hxr_b
    rw [UQ.mul_toRat hαd hrd, hr_val] at this; exact this
  have hr3 : (cp.α.toRat / (1 - cp.α.toRat)) ^ 3 ≤ cp.ρ.toRat := by
    have := UQ.leB_sound (UQ.pow_den_pos hrd 3) hρd hr3_b
    rw [UQ.pow_toRat hrd 3, hr_val] at this; exact this
  have hroot : (vCore 0 0 0).toRat = 0 := by
    have := uq_eqB_sound (hcd 0 0 0) h0d hroot_b
    rw [UQ.ofNat_toRat] at this
    exact this
  -- Denominator positivity and `toRat` equalities for `uPlaneUQ`, `vTailUQ`, `vDiagUQ`, `stitchedUQ`:
  have hofD : ∀ n, 0 < (UQ.ofNat n).den := fun _ => Nat.zero_lt_one
  have hu_den : ∀ a h, 0 < (uPlaneUQ cp a h).den := fun a h =>
    UQ.add_den_pos (UQ.mul_den_pos huSd (UQ.sub_den_pos (UQ.mul_den_pos hpd (hofD a))
      (UQ.mul_den_pos hαd (hofD (h + 1))))) hk0d
  have hu_rat : ∀ a h, (uPlaneUQ cp a h).toRat = uPlane cp.α.toRat cp.ρ.toRat cp.k0.toRat a h := by
    intro a h
    unfold uPlaneUQ uPlane
    rw [UQ.add_toRat (UQ.mul_den_pos huSd (UQ.sub_den_pos (UQ.mul_den_pos hpd (hofD a)) (UQ.mul_den_pos hαd (hofD (h + 1))))) hk0d,
        UQ.mul_toRat huSd (UQ.sub_den_pos (UQ.mul_den_pos hpd (hofD a)) (UQ.mul_den_pos hαd (hofD (h + 1)))),
        UQ.sub_toRat (UQ.mul_den_pos hpd (hofD a)) (UQ.mul_den_pos hαd (hofD (h + 1))),
        UQ.mul_toRat hpd (hofD a), UQ.mul_toRat hαd (hofD (h + 1)),
        UQ.ofNat_toRat, UQ.ofNat_toRat, huS_val, hp_val, Rat.natCast_add, Rat.div_def, Rat.div_def]
    grind
  have ht_den : ∀ a h, 0 < (vTailUQ cp a h).den := fun a h =>
    UQ.add_den_pos (UQ.mul_den_pos hρd (hofD h))
      (UQ.mul_den_pos (UQ.add_den_pos (hofD (h + 1)) hk0d) (UQ.pow_den_pos hrd (h - a + 1)))
  have ht_rat : ∀ a h, (vTailUQ cp a h).toRat = vTail cp.α.toRat cp.ρ.toRat cp.k0.toRat a h := by
    intro a h
    unfold vTailUQ vTail
    have d1 : 0 < (UQ.neg (UQ.mul cp.ρ (UQ.ofNat h))).den := UQ.mul_den_pos hρd (hofD h)
    have d2 : 0 < (UQ.mul (UQ.add (UQ.ofNat (h + 1)) cp.k0) (UQ.pow cp.r (h - a + 1))).den :=
      UQ.mul_den_pos (UQ.add_den_pos (hofD (h + 1)) hk0d) (UQ.pow_den_pos hrd (h - a + 1))
    rw [UQ.add_toRat d1 d2, UQ.neg_toRat, UQ.mul_toRat hρd (hofD h),
        UQ.mul_toRat (UQ.add_den_pos (hofD (h + 1)) hk0d) (UQ.pow_den_pos hrd (h - a + 1)),
        UQ.add_toRat (hofD (h + 1)) hk0d, UQ.pow_toRat hrd (h - a + 1),
        UQ.ofNat_toRat, UQ.ofNat_toRat, hr_val, Rat.natCast_add]
    grind
  have hd_den : ∀ h, 0 < (vDiagUQ cp (vCore 0 1 1) h).den := fun h =>
    UQ.add_den_pos (UQ.mul_den_pos hαd (hu_den (h + 1) h))
      (UQ.add_den_pos (UQ.mul_den_pos hgpd (UQ.add_den_pos (UQ.mul_den_pos h1mρd (hofD h)) (hcd 0 1 1)))
        (UQ.mul_den_pos hogpd (ht_den h (h + 1))))
  have hd_rat : ∀ h, (vDiagUQ cp (vCore 0 1 1) h).toRat =
      vDiag cp.α.toRat cp.γ.toRat cp.ρ.toRat cp.k0.toRat (vCore 0 1 1).toRat h := by
    intro h
    unfold vDiagUQ vDiag
    rw [UQ.add_toRat (UQ.mul_den_pos hαd (hu_den (h + 1) h))
          (UQ.add_den_pos (UQ.mul_den_pos hgpd (UQ.add_den_pos (UQ.mul_den_pos h1mρd (hofD h)) (hcd 0 1 1)))
            (UQ.mul_den_pos hogpd (ht_den h (h + 1)))),
        UQ.mul_toRat hαd (hu_den (h + 1) h),
        UQ.add_toRat (UQ.mul_den_pos hgpd (UQ.add_den_pos (UQ.mul_den_pos h1mρd (hofD h)) (hcd 0 1 1)))
          (UQ.mul_den_pos hogpd (ht_den h (h + 1))),
        UQ.mul_toRat hgpd (UQ.add_den_pos (UQ.mul_den_pos h1mρd (hofD h)) (hcd 0 1 1)),
        UQ.add_toRat (UQ.mul_den_pos h1mρd (hofD h)) (hcd 0 1 1),
        UQ.mul_toRat h1mρd (hofD h), UQ.ofNat_toRat,
        UQ.mul_toRat hogpd (ht_den h (h + 1)),
        hu_rat, ht_rat, h1mρ_val, hgp_val, hogp_val]
    grind
  have hs_den : ∀ a h f, 0 < (stitchedUQ cp vCore a h f).den := by
    intro a h f; unfold stitchedUQ
    split
    · exact hcd a h f
    · split
      · exact hu_den a h
      · split
        · exact UQ.maxUQ_den_pos (ht_den h h) (hd_den h)
        · exact ht_den a h
  have hs_rat : ∀ a h f, (stitchedUQ cp vCore a h f).toRat =
      stitchedV cp.α.toRat cp.γ.toRat cp.ρ.toRat cp.k0.toRat cp.M (fun a h f => (vCore a h f).toRat) a h f := by
    intro a h f; unfold stitchedUQ stitchedV
    split
    · rfl
    · split
      · exact hu_rat a h
      · split
        · rw [UQ.maxUQ_toRat (ht_den h h) (hd_den h), ht_rat, hd_rat]
        · exact ht_rat a h
  apply general_infinite_bellman_param cp.α.toRat cp.γ.toRat cp.ρ.toRat cp.k0.toRat cp.M
    (fun a h f => (vCore a h f).toRat) hM hα0 hα1 hγ0 hγ1 hρ_lo hρ_hi hk0 hxr hr3 hroot
  · intro d hd1 hdM
    have hmem : d - 1 ∈ List.range cp.M := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp hedges (d - 1) hmem
    simp only [Bool.and_eq_true] at h
    have heq : d - 1 + 1 = d := by omega
    rw [heq] at h
    have h0 := UQ.leB_sound (hcd d 0 0) (hu_den d 0) h.1
    have h1 := UQ.leB_sound (hcd d 1 1) (hu_den d 1) h.2
    rw [hu_rat] at h0 h1; exact ⟨h0, h1⟩
  · have h := UQ.leB_sound (ht_den _ _) (hu_den _ _) hTa_b; rw [ht_rat, hu_rat] at h; exact h
  · have h := UQ.leB_sound (UQ.sub_den_pos (ht_den _ _) (ht_den _ _)) h1mρd hTs_b
    rw [UQ.sub_toRat (ht_den _ _) (ht_den _ _), ht_rat, ht_rat, h1mρ_val] at h; exact h
  · have h := UQ.leB_sound (hd_den _) (hu_den _ _) hDa_b; rw [hd_rat, hu_rat] at h; exact h
  · have h := UQ.leB_sound (UQ.sub_den_pos (hd_den _) (hd_den _)) h1mρd hDs_b
    rw [UQ.sub_toRat (hd_den _) (hd_den _), hd_rat, hd_rat, h1mρ_val] at h; exact h
  · intro a h f ha hh hf hval
    have h1 := List.all_eq_true.mp hbox a (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 h (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 f (List.mem_range.mpr hf)
    have hcell : cellUQ cp vCore a h f = true := by
      split at h3
      · rename_i hbad
        rcases hbad with ⟨hf2, hnb⟩
        have hv := hval hf2
        simp [hv.1, hv.2] at hnb
      · exact h3
    simp only [cellUQ, Bool.and_eq_true] at hcell
    rcases hcell with ⟨⟨⟨hAd, hOv⟩, hW⟩, hM_b⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have d_ad : 0 < (UQ.neg (UQ.mul cp.ρ (UQ.ofNat h))).den := UQ.mul_den_pos hρd (hofD h)
      have := UQ.leB_sound d_ad (hs_den a h f) hAd
      rw [UQ.neg_toRat, UQ.mul_toRat hρd (hofD h), UQ.ofNat_toRat, hs_rat] at this; exact this
    · intro hgt
      simp only [hgt, ↓reduceIte] at hOv
      have := UQ.leB_sound (UQ.add_den_pos (UQ.mul_den_pos h1mρd (hofD (h + 1))) (hs_den (a - h - 1) 0 0)) (hs_den a h f) hOv
      rw [UQ.add_toRat (UQ.mul_den_pos h1mρd (hofD (h + 1))) (hs_den (a - h - 1) 0 0),
          UQ.mul_toRat h1mρd (hofD (h + 1)), UQ.ofNat_toRat, h1mρ_val, Rat.natCast_add, hs_rat, hs_rat] at this
      exact this
    · intro hne2
      split at hW
      · have := UQ.leB_sound (UQ.add_den_pos (UQ.mul_den_pos hαd (hs_den (a + 1) h 0))
          (UQ.mul_den_pos hpd (hs_den a (h + 1) 1))) (hs_den a h f) hW
        rw [UQ.add_toRat (UQ.mul_den_pos hαd (hs_den (a + 1) h 0)) (UQ.mul_den_pos hpd (hs_den a (h + 1) 1)),
            UQ.mul_toRat hαd (hs_den (a + 1) h 0), UQ.mul_toRat hpd (hs_den a (h + 1) 1),
            hp_val, hs_rat, hs_rat, hs_rat] at this
        exact this
      · contradiction
    · intro hf2
      split at hW
      · contradiction
      · have d1 := UQ.mul_den_pos hαd (hs_den (a + 1) h 2)
        have d2 := UQ.mul_den_pos hgpd (UQ.add_den_pos (UQ.mul_den_pos h1mρd (hofD h)) (hs_den (a - h) 1 1))
        have d3 := UQ.mul_den_pos hogpd (hs_den a (h + 1) 1)
        have := UQ.leB_sound (UQ.add_den_pos d1 (UQ.add_den_pos d2 d3)) (hs_den a h f) hW
        rw [UQ.add_toRat d1 (UQ.add_den_pos d2 d3), UQ.mul_toRat hαd (hs_den (a + 1) h 2),
            UQ.add_toRat d2 d3, UQ.mul_toRat hgpd (UQ.add_den_pos (UQ.mul_den_pos h1mρd (hofD h)) (hs_den (a - h) 1 1)),
            UQ.add_toRat (UQ.mul_den_pos h1mρd (hofD h)) (hs_den (a - h) 1 1),
            UQ.mul_toRat h1mρd (hofD h), UQ.ofNat_toRat,
            UQ.mul_toRat hogpd (hs_den a (h + 1) 1),
            h1mρ_val, hgp_val, hogp_val, hs_rat, hs_rat, hs_rat, hs_rat] at this
        rw [Rat.add_assoc]
        exact this
    · intro hf1 hge hpos
      split at hM_b
      · have := UQ.leB_sound (hs_den a h 2) (hs_den a h f) hM_b
        rw [hs_rat, hs_rat] at this; exact this
      · rename_i hneg; exfalso; apply hneg; simp [hf1, hge, hpos]

private def cert_1_6_3_4Den : Nat := 24
private def cert_1_6_3_4Num (a h f : Nat) : Int :=
  match a with
  | 0 => match h with
    | 0 => 0
    | 1 => if f == 2 then 0 else -4
    | 2 => if f == 2 then 0 else -8
    | 3 => if f == 2 then 0 else -12
    | 4 => if f == 2 then 0 else -16
    | _ => 0
  | 1 => match h with
    | 0 => if f == 2 then 0 else 20
    | 1 => match f with | 0 => 0 | 1 => 15 | _ => 15
    | 2 => if f == 2 then 0 else -8
    | 3 => if f == 2 then 0 else -12
    | 4 => if f == 2 then 0 else -16
    | _ => 0
  | 2 => match h with
    | 0 => if f == 2 then 0 else 45
    | 1 => 40
    | 2 => match f with | 0 => 0 | 1 => 30 | _ => 30
    | 3 => if f == 2 then 0 else -12
    | 4 => if f == 2 then 0 else -16
    | _ => 0
  | 3 => match h with
    | 0 => if f == 2 then 0 else 70
    | 1 => 65
    | 2 => 60
    | 3 => match f with | 0 => 2 | 1 => 46 | _ => 46
    | 4 => if f == 2 then 0 else -14
    | _ => 0
  | 4 => match h with
    | 0 => if f == 2 then 0 else 95
    | 1 => 90
    | 2 => 85
    | 3 => 80
    | 4 => match f with | 0 => 5 | 1 => 62 | _ => 62
    | _ => 0
  | _ => 0
private def cert_1_6_3_4CoreUQ (a h f : Nat) : UQ := ⟨cert_1_6_3_4Num a h f, cert_1_6_3_4Den⟩

private def cert_1_6_3_4Params : CertParams :=
  ⟨⟨1, 6⟩, ⟨3, 4⟩, ⟨1, 6⟩, ⟨0, 1⟩,
   ⟨5, 6⟩, ⟨1, 5⟩, ⟨5, 4⟩, ⟨5, 6⟩,
   ⟨5, 8⟩, ⟨5, 24⟩, 4, 24⟩

private theorem cert_1_6_3_4_chk : checkCertUQ cert_1_6_3_4Params cert_1_6_3_4CoreUQ = true := by decide +kernel

/-- Exact zero-gap honest optimality at (1/6, 3/4): global infinite-state optimality, finite policy bound, and sharp UpperRate. -/
theorem cert_1_6_3_4_global :
    (∀ r w, Policy (1 / 6 : Rat) (3 / 4 : Rat) 0 0 0 r w → r ≤ (1 / 6 : Rat) * w) ∧
    (∀ b : Rat, (∀ R W : Nat → Rat, (∀ n, Policy (1 / 6 : Rat) (3 / 4 : Rat) 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W b) ↔ (1 / 6 : Rat) ≤ b) := by
  have h := (cert_uq_sound cert_1_6_3_4Params cert_1_6_3_4CoreUQ (fun _ _ _ => rfl) cert_1_6_3_4_chk).2.1
  have hα : cert_1_6_3_4Params.α.toRat = (1 / 6 : Rat) := by decide +kernel
  have hγ : cert_1_6_3_4Params.γ.toRat = (3 / 4 : Rat) := by decide +kernel
  have hρ : cert_1_6_3_4Params.ρ.toRat = (1 / 6 : Rat) := by decide +kernel
  rw [hα, hγ, hρ] at h
  exact ⟨h, sharp_honest_rate_param h⟩

private def cert_3_10_1_4Den : Nat := 400
private def cert_3_10_1_4Num (a h f : Nat) : Int :=
  match a with
  | 0 => match h with
    | 0 => 0
    | 1 => if f == 2 then 0 else -120
    | 2 => if f == 2 then 0 else -240
    | 3 => if f == 2 then 0 else -360
    | 4 => if f == 2 then 0 else -480
    | 5 => if f == 2 then 0 else -600
    | 6 => if f == 2 then 0 else -720
    | _ => 0
  | 1 => match h with
    | 0 => if f == 2 then 0 else 280
    | 1 => match f with | 0 => 0 | 1 => 70 | _ => 70
    | 2 => if f == 2 then 0 else -240
    | 3 => if f == 2 then 0 else -360
    | 4 => if f == 2 then 0 else -480
    | 5 => if f == 2 then 0 else -600
    | 6 => if f == 2 then 0 else -720
    | _ => 0
  | 2 => match h with
    | 0 => if f == 2 then 0 else 770
    | 1 => 560
    | 2 => match f with | 0 => 35 | 1 => 166 | _ => 166
    | 3 => if f == 2 then 0 else -311
    | 4 => if f == 2 then 0 else -480
    | 5 => if f == 2 then 0 else -600
    | 6 => if f == 2 then 0 else -720
    | _ => 0
  | 3 => match h with
    | 0 => if f == 2 then 0 else 1260
    | 1 => 1050
    | 2 => 840
    | 3 => match f with | 0 => 83 | 1 => 272 | _ => 272
    | 4 => if f == 2 then 0 else -362
    | 5 => if f == 2 then 0 else -600
    | 6 => if f == 2 then 0 else -720
    | _ => 0
  | 4 => match h with
    | 0 => if f == 2 then 0 else 1750
    | 1 => 1540
    | 2 => 1330
    | 3 => 1120
    | 4 => match f with | 0 => 192 | 1 => 424 | _ => 424
    | 5 => if f == 2 then 0 else -327
    | 6 => if f == 2 then 0 else -598
    | _ => 0
  | 5 => match h with
    | 0 => if f == 2 then 0 else 2240
    | 1 => 2030
    | 2 => 1820
    | 3 => 1610
    | 4 => 1400
    | 5 => match f with | 0 => 303 | 1 => 577 | _ => 577
    | 6 => if f == 2 then 0 else -288
    | _ => 0
  | 6 => match h with
    | 0 => if f == 2 then 0 else 2730
    | 1 => 2520
    | 2 => 2310
    | 3 => 2100
    | 4 => 1890
    | 5 => 1680
    | 6 => match f with | 0 => 412 | 1 => 729 | _ => 729
    | _ => 0
  | _ => 0
private def cert_3_10_1_4CoreUQ (a h f : Nat) : UQ := ⟨cert_3_10_1_4Num a h f, cert_3_10_1_4Den⟩

private def cert_3_10_1_4Params : CertParams :=
  ⟨⟨3, 10⟩, ⟨1, 4⟩, ⟨3, 10⟩, ⟨0, 1⟩,
   ⟨7, 10⟩, ⟨3, 7⟩, ⟨7, 4⟩, ⟨7, 10⟩,
   ⟨7, 40⟩, ⟨21, 40⟩, 6, 400⟩

private theorem cert_3_10_1_4_chk : checkCertUQ cert_3_10_1_4Params cert_3_10_1_4CoreUQ = true := by decide +kernel

/-- Exact zero-gap honest optimality at (3/10, 1/4): global infinite-state optimality, finite policy bound, and sharp UpperRate. -/
theorem cert_3_10_1_4_global :
    (∀ r w, Policy (3 / 10 : Rat) (1 / 4 : Rat) 0 0 0 r w → r ≤ (3 / 10 : Rat) * w) ∧
    (∀ b : Rat, (∀ R W : Nat → Rat, (∀ n, Policy (3 / 10 : Rat) (1 / 4 : Rat) 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W b) ↔ (3 / 10 : Rat) ≤ b) := by
  have h := (cert_uq_sound cert_3_10_1_4Params cert_3_10_1_4CoreUQ (fun _ _ _ => rfl) cert_3_10_1_4_chk).2.1
  have hα : cert_3_10_1_4Params.α.toRat = (3 / 10 : Rat) := by decide +kernel
  have hγ : cert_3_10_1_4Params.γ.toRat = (1 / 4 : Rat) := by decide +kernel
  have hρ : cert_3_10_1_4Params.ρ.toRat = (3 / 10 : Rat) := by decide +kernel
  rw [hα, hγ, hρ] at h
  exact ⟨h, sharp_honest_rate_param h⟩

private def cert_8_25_0Den : Nat := 225000
private def cert_8_25_0Num (a h f : Nat) : Int :=
  match a with
  | 0 => match h with
    | 0 => 0
    | 1 => if f == 2 then 0 else -72000
    | 2 => if f == 2 then 0 else -144000
    | 3 => if f == 2 then 0 else -216000
    | 4 => if f == 2 then 0 else -288000
    | _ => 0
  | 1 => match h with
    | 0 => if f == 2 then 0 else 153000
    | 1 => match f with | 0 => 13923 | 1 => 17000 | _ => 17000
    | 2 => if f == 2 then 0 else -123525
    | 3 => if f == 2 then 0 else -216000
    | 4 => if f == 2 then 0 else -288000
    | _ => 0
  | 2 => match h with
    | 0 => if f == 2 then 0 else 442000
    | 1 => 306000
    | 2 => 72450
    | 3 => if f == 2 then 0 else -109575
    | 4 => if f == 2 then 0 else -226575
    | _ => 0
  | 3 => match h with
    | 0 => if f == 2 then 0 else 731000
    | 1 => 595000
    | 2 => 459000
    | 3 => 138825
    | 4 => if f == 2 then 0 else -83925
    | _ => 0
  | 4 => match h with
    | 0 => if f == 2 then 0 else 1020000
    | 1 => 884000
    | 2 => 748000
    | 3 => 612000
    | 4 => 203400
    | _ => 0
  | _ => 0
private def cert_8_25_0CoreUQ (a h f : Nat) : UQ := ⟨cert_8_25_0Num a h f, cert_8_25_0Den⟩

private def cert_8_25_0Params : CertParams :=
  ⟨⟨8, 25⟩, ⟨0, 1⟩, ⟨8, 25⟩, ⟨0, 1⟩,
   ⟨17, 25⟩, ⟨8, 17⟩, ⟨17, 9⟩, ⟨17, 25⟩,
   ⟨0, 1⟩, ⟨17, 25⟩, 4, 225000⟩

private theorem cert_8_25_0_chk : checkCertUQ cert_8_25_0Params cert_8_25_0CoreUQ = true := by decide +kernel

/-- Exact zero-gap honest optimality at (8/25, 0): global infinite-state optimality, finite policy bound, and sharp UpperRate. -/
theorem cert_8_25_0_global :
    (∀ r w, Policy (8 / 25 : Rat) (0 : Rat) 0 0 0 r w → r ≤ (8 / 25 : Rat) * w) ∧
    (∀ b : Rat, (∀ R W : Nat → Rat, (∀ n, Policy (8 / 25 : Rat) (0 : Rat) 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W b) ↔ (8 / 25 : Rat) ≤ b) := by
  have h := (cert_uq_sound cert_8_25_0Params cert_8_25_0CoreUQ (fun _ _ _ => rfl) cert_8_25_0_chk).2.1
  have hα : cert_8_25_0Params.α.toRat = (8 / 25 : Rat) := by decide +kernel
  have hγ : cert_8_25_0Params.γ.toRat = (0 : Rat) := by decide +kernel
  have hρ : cert_8_25_0Params.ρ.toRat = (8 / 25 : Rat) := by decide +kernel
  rw [hα, hγ, hρ] at h
  exact ⟨h, sharp_honest_rate_param h⟩

private def cert_32939_100000_0Den : Nat := 170610000000000000
private def cert_32939_100000_0Num (a h f : Nat) : Int :=
  match a with
  | 0 => match h with
    | 0 => 0
    | 1 => if f == 2 then 0 else -56197227900000000
    | 2 => if f == 2 then 0 else -112394455800000000
    | 3 => if f == 2 then 0 else -168591683700000000
    | 4 => if f == 2 then 0 else -224788911600000000
    | 5 => if f == 2 then 0 else -280986139500000000
    | 6 => if f == 2 then 0 else -337183367400000000
    | 7 => if f == 2 then 0 else -393380595300000000
    | 8 => if f == 2 then 0 else -449577823200000000
    | 9 => if f == 2 then 0 else -505775051100000000
    | 10 => if f == 2 then 0 else -561972279000000000
    | 11 => if f == 2 then 0 else -618169506900000000
    | 12 => if f == 2 then 0 else -674366734800000000
    | 13 => if f == 2 then 0 else -730563962700000000
    | 14 => if f == 2 then 0 else -786761190600000000
    | _ => 0
  | 1 => match h with
    | 0 => if f == 2 then 0 else 114412772100000000
    | 1 => match f with | 0 => 3965492906983113 | 1 => 3966658150000000 | _ => 3966658150000000
    | 2 => if f == 2 then 0 else -106481193386700000
    | 3 => if f == 2 then 0 else -168591683700000000
    | 4 => if f == 2 then 0 else -224788911600000000
    | 5 => if f == 2 then 0 else -280986139500000000
    | 6 => if f == 2 then 0 else -337183367400000000
    | 7 => if f == 2 then 0 else -393380595300000000
    | 8 => if f == 2 then 0 else -449577823200000000
    | 9 => if f == 2 then 0 else -505775051100000000
    | 10 => if f == 2 then 0 else -561972279000000000
    | 11 => if f == 2 then 0 else -618169506900000000
    | 12 => if f == 2 then 0 else -674366734800000000
    | 13 => if f == 2 then 0 else -730563962700000000
    | 14 => if f == 2 then 0 else -786761190600000000
    | _ => 0
  | 2 => match h with
    | 0 => if f == 2 then 0 else 339271658150000000
    | 1 => 228825544200000000
    | 2 => 19970475455700000
    | 3 => if f == 2 then 0 else -138812117664000000
    | 4 => if f == 2 then 0 else -224788911600000000
    | 5 => if f == 2 then 0 else -280986139500000000
    | 6 => if f == 2 then 0 else -337183367400000000
    | 7 => if f == 2 then 0 else -393380595300000000
    | 8 => if f == 2 then 0 else -449577823200000000
    | 9 => if f == 2 then 0 else -505775051100000000
    | 10 => if f == 2 then 0 else -561972279000000000
    | 11 => if f == 2 then 0 else -618169506900000000
    | 12 => if f == 2 then 0 else -674366734800000000
    | 13 => if f == 2 then 0 else -730563962700000000
    | 14 => if f == 2 then 0 else -786761190600000000
    | _ => 0
  | 3 => match h with
    | 0 => if f == 2 then 0 else 564130544200000000
    | 1 => 453684430250000000
    | 2 => 343238316300000000
    | 3 => 36229311594300000
    | 4 => if f == 2 then 0 else -170764501003800000
    | 5 => if f == 2 then 0 else -280986139500000000
    | 6 => if f == 2 then 0 else -337183367400000000
    | 7 => if f == 2 then 0 else -393380595300000000
    | 8 => if f == 2 then 0 else -449577823200000000
    | 9 => if f == 2 then 0 else -505775051100000000
    | 10 => if f == 2 then 0 else -561972279000000000
    | 11 => if f == 2 then 0 else -618169506900000000
    | 12 => if f == 2 then 0 else -674366734800000000
    | 13 => if f == 2 then 0 else -730563962700000000
    | 14 => if f == 2 then 0 else -786761190600000000
    | _ => 0
  | 4 => match h with
    | 0 => if f == 2 then 0 else 788989430250000000
    | 1 => 678543316300000000
    | 2 => 568097202350000000
    | 3 => 457651088400000000
    | 4 => 53637369868500000
    | 5 => if f == 2 then 0 else -201003185374200000
    | 6 => if f == 2 then 0 else -337183367400000000
    | 7 => if f == 2 then 0 else -393380595300000000
    | 8 => if f == 2 then 0 else -449577823200000000
    | 9 => if f == 2 then 0 else -505775051100000000
    | 10 => if f == 2 then 0 else -561972279000000000
    | 11 => if f == 2 then 0 else -618169506900000000
    | 12 => if f == 2 then 0 else -674366734800000000
    | 13 => if f == 2 then 0 else -730563962700000000
    | 14 => if f == 2 then 0 else -786761190600000000
    | _ => 0
  | 5 => match h with
    | 0 => if f == 2 then 0 else 1013848316300000000
    | 1 => 903402202350000000
    | 2 => 792956088400000000
    | 3 => 682509974450000000
    | 4 => 572063860500000000
    | 5 => 76248067490100000
    | 6 => if f == 2 then 0 else -223483801401300000
    | 7 => if f == 2 then 0 else -382160761339500000
    | 8 => if f == 2 then 0 else -449577823200000000
    | 9 => if f == 2 then 0 else -505775051100000000
    | 10 => if f == 2 then 0 else -561972279000000000
    | 11 => if f == 2 then 0 else -618169506900000000
    | 12 => if f == 2 then 0 else -674366734800000000
    | 13 => if f == 2 then 0 else -730563962700000000
    | 14 => if f == 2 then 0 else -786761190600000000
    | _ => 0
  | 6 => match h with
    | 0 => if f == 2 then 0 else 1238707202350000000
    | 1 => 1128261088400000000
    | 2 => 1017814974450000000
    | 3 => 907368860500000000
    | 4 => 796922746550000000
    | 5 => 686476632600000000
    | 6 => 99568977007500000
    | 7 => if f == 2 then 0 else -244905362677800000
    | 8 => if f == 2 then 0 else -426231073092000000
    | 9 => if f == 2 then 0 else -505775051100000000
    | 10 => if f == 2 then 0 else -561972279000000000
    | 11 => if f == 2 then 0 else -618169506900000000
    | 12 => if f == 2 then 0 else -674366734800000000
    | 13 => if f == 2 then 0 else -730563962700000000
    | 14 => if f == 2 then 0 else -786761190600000000
    | _ => 0
  | 7 => match h with
    | 0 => if f == 2 then 0 else 1463566088400000000
    | 1 => 1353119974450000000
    | 2 => 1242673860500000000
    | 3 => 1132227746550000000
    | 4 => 1021781632600000000
    | 5 => 911335518650000000
    | 6 => 800889404700000000
    | 7 => 124258345922700000
    | 8 => if f == 2 then 0 else -264286305515100000
    | 9 => if f == 2 then 0 else -468779920692600000
    | 10 => if f == 2 then 0 else -561972279000000000
    | 11 => if f == 2 then 0 else -618169506900000000
    | 12 => if f == 2 then 0 else -674366734800000000
    | 13 => if f == 2 then 0 else -730563962700000000
    | 14 => if f == 2 then 0 else -786761190600000000
    | _ => 0
  | 8 => match h with
    | 0 => if f == 2 then 0 else 1688424974450000000
    | 1 => 1577978860500000000
    | 2 => 1467532746550000000
    | 3 => 1357086632600000000
    | 4 => 1246640518650000000
    | 5 => 1136194404700000000
    | 6 => 1025748290750000000
    | 7 => 915302176800000000
    | 8 => 152045284406400000
    | 9 => if f == 2 then 0 else -279048214632000000
    | 10 => if f == 2 then 0 else -507884863836900000
    | 11 => if f == 2 then 0 else -618169506900000000
    | 12 => if f == 2 then 0 else -674366734800000000
    | 13 => if f == 2 then 0 else -730563962700000000
    | 14 => if f == 2 then 0 else -786761190600000000
    | _ => 0
  | 9 => match h with
    | 0 => if f == 2 then 0 else 1913283860500000000
    | 1 => 1802837746550000000
    | 2 => 1692391632600000000
    | 3 => 1581945518650000000
    | 4 => 1471499404700000000
    | 5 => 1361053290750000000
    | 6 => 1250607176800000000
    | 7 => 1140161062850000000
    | 8 => 1029714948900000000
    | 9 => 186843720640500000
    | 10 => if f == 2 then 0 else -283354721542200000
    | 11 => if f == 2 then 0 else -537342024743700000
    | 12 => if f == 2 then 0 else -668842388118300000
    | 13 => if f == 2 then 0 else -730563962700000000
    | 14 => if f == 2 then 0 else -786761190600000000
    | _ => 0
  | 10 => match h with
    | 0 => if f == 2 then 0 else 2138142746550000000
    | 1 => 2027696632600000000
    | 2 => 1917250518650000000
    | 3 => 1806804404700000000
    | 4 => 1696358290750000000
    | 5 => 1585912176800000000
    | 6 => 1475466062850000000
    | 7 => 1365019948900000000
    | 8 => 1254573834950000000
    | 9 => 1144127721000000000
    | 10 => 233741804425800000
    | 11 => if f == 2 then 0 else -269618480505000000
    | 12 => if f == 2 then 0 else -543182520285900000
    | 13 => if f == 2 then 0 else -689202043751100000
    | 14 => if f == 2 then 0 else -765578317831800000
    | _ => 0
  | 11 => match h with
    | 0 => if f == 2 then 0 else 2363001632600000000
    | 1 => 2252555518650000000
    | 2 => 2142109404700000000
    | 3 => 2031663290750000000
    | 4 => 1921217176800000000
    | 5 => 1810771062850000000
    | 6 => 1700324948900000000
    | 7 => 1589878834950000000
    | 8 => 1479432721000000000
    | 9 => 1368986607050000000
    | 10 => 1258540493100000000
    | 11 => 287334612668400000
    | 12 => if f == 2 then 0 else -245899203462000000
    | 13 => if f == 2 then 0 else -533706455307300000
    | 14 => if f == 2 then 0 else -686080662144900000
    | _ => 0
  | 12 => match h with
    | 0 => if f == 2 then 0 else 2587860518650000000
    | 1 => 2477414404700000000
    | 2 => 2366968290750000000
    | 3 => 2256522176800000000
    | 4 => 2146076062850000000
    | 5 => 2035629948900000000
    | 6 => 1925183834950000000
    | 7 => 1814737721000000000
    | 8 => 1704291607050000000
    | 9 => 1593845493100000000
    | 10 => 1483399379150000000
    | 11 => 1372953265200000000
    | 12 => 340051858921500000
    | 13 => if f == 2 then 0 else -223485545035500000
    | 14 => if f == 2 then 0 else -525577042356300000
    | _ => 0
  | 13 => match h with
    | 0 => if f == 2 then 0 else 2812719404700000000
    | 1 => 2702273290750000000
    | 2 => 2591827176800000000
    | 3 => 2481381062850000000
    | 4 => 2370934948900000000
    | 5 => 2260488834950000000
    | 6 => 2150042721000000000
    | 7 => 2039596607050000000
    | 8 => 1929150493100000000
    | 9 => 1818704379150000000
    | 10 => 1708258265200000000
    | 11 => 1597812151250000000
    | 12 => 1487366037300000000
    | 13 => 391547024038500000
    | 14 => if f == 2 then 0 else -202894230026400000
    | _ => 0
  | 14 => match h with
    | 0 => if f == 2 then 0 else 3037578290750000000
    | 1 => 2927132176800000000
    | 2 => 2816686062850000000
    | 3 => 2706239948900000000
    | 4 => 2595793834950000000
    | 5 => 2485347721000000000
    | 6 => 2374901607050000000
    | 7 => 2264455493100000000
    | 8 => 2154009379150000000
    | 9 => 2043563265200000000
    | 10 => 1933117151250000000
    | 11 => 1822671037300000000
    | 12 => 1712224923350000000
    | 13 => 1601778809400000000
    | 14 => 441646976403600000
    | _ => 0
  | _ => 0
private def cert_32939_100000_0CoreUQ (a h f : Nat) : UQ := ⟨cert_32939_100000_0Num a h f, cert_32939_100000_0Den⟩

private def cert_32939_100000_0Params : CertParams :=
  ⟨⟨32939, 100000⟩, ⟨0, 1⟩, ⟨32939, 100000⟩, ⟨0, 1⟩,
   ⟨67061, 100000⟩, ⟨32939, 67061⟩, ⟨67061, 34122⟩, ⟨67061, 100000⟩,
   ⟨0, 1⟩, ⟨67061, 100000⟩, 14, 170610000000000000⟩

private theorem cert_32939_100000_0_chk : checkCertUQ cert_32939_100000_0Params cert_32939_100000_0CoreUQ = true := by decide +kernel

/-- Sharp zero-gap honest optimality at (32939/100000, 0): global infinite-state optimality, finite policy bound, and sharp UpperRate. -/
theorem cert_32939_100000_0_global :
    (∀ r w, Policy (32939 / 100000 : Rat) (0 : Rat) 0 0 0 r w → r ≤ (32939 / 100000 : Rat) * w) ∧
    (∀ b : Rat, (∀ R W : Nat → Rat, (∀ n, Policy (32939 / 100000 : Rat) (0 : Rat) 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W b) ↔ (32939 / 100000 : Rat) ≤ b) := by
  have h := (cert_uq_sound cert_32939_100000_0Params cert_32939_100000_0CoreUQ (fun _ _ _ => rfl) cert_32939_100000_0_chk).2.1
  have hα : cert_32939_100000_0Params.α.toRat = (32939 / 100000 : Rat) := by decide +kernel
  have hγ : cert_32939_100000_0Params.γ.toRat = (0 : Rat) := by decide +kernel
  have hρ : cert_32939_100000_0Params.ρ.toRat = (32939 / 100000 : Rat) := by decide +kernel
  rw [hα, hγ, hρ] at h
  exact ⟨h, sharp_honest_rate_param h⟩

private def cert_1_3_0_1Den : Nat := 295147905179352825856000000000000
private def cert_1_3_0_1Num (a h f : Nat) : Int :=
  match a with
  | 0 => match h with
    | 0 => 0
    | 1 => if f == 2 then 0 else -99482164115219064712779450548224
    | 2 => if f == 2 then 0 else -198964328230438129425558901096448
    | 3 => if f == 2 then 0 else -298446492345657194138338351644672
    | 4 => if f == 2 then 0 else -397928656460876258851117802192896
    | 5 => if f == 2 then 0 else -497410820576095323563897252741120
    | 6 => if f == 2 then 0 else -596892984691314388276676703289344
    | 7 => if f == 2 then 0 else -696375148806533452989456153837568
    | 8 => if f == 2 then 0 else -795857312921752517702235604385792
    | 9 => if f == 2 then 0 else -895339477036971582415015054934016
    | 10 => if f == 2 then 0 else -994821641152190647127794505482240
    | 11 => if f == 2 then 0 else -1094303805267409711840573956030464
    | 12 => if f == 2 then 0 else -1193785969382628776553353406578688
    | 13 => if f == 2 then 0 else -1293268133497847841266132857126912
    | 14 => if f == 2 then 0 else -1392750297613066905978912307675136
    | 15 => if f == 2 then 0 else -1492232461728285970691691758223360
    | 16 => if f == 2 then 0 else -1591714625843505035404471208771584
    | _ => 0
  | 1 => match h with
    | 0 => if f == 2 then 0 else 198964328228053924415000000000000
    | 1 => match f with | 0 => 4933346433209728317812500000000 | 1 => 4933346433209728317875000000000 | _ => 4933346433209728317812500000000
    | 2 => if f == 2 then 0 else -188265721414319168666625000000000
    | 3 => if f == 2 then 0 else -298446492345657194138250000000000
    | 4 => if f == 2 then 0 else -397928656460876258851062500000000
    | 5 => if f == 2 then 0 else -497410820576095323563897216796875
    | 6 => if f == 2 then 0 else -596892984691314388276625000000000
    | 7 => if f == 2 then 0 else -696375148806533452989456054687500
    | 8 => if f == 2 then 0 else -795857312921752517702235595703125
    | 9 => if f == 2 then 0 else -895339477036971582414937500000000
    | 10 => if f == 2 then 0 else -994821641152190647127794433593750
    | 11 => if f == 2 then 0 else -1094303805267409711840500000000000
    | 12 => if f == 2 then 0 else -1193785969382628776553312500000000
    | 13 => if f == 2 then 0 else -1293268133497847841266132812500000
    | 14 => if f == 2 then 0 else -1392750297613066905978875000000000
    | 15 => if f == 2 then 0 else -1492232461728285970691691650390625
    | 16 => if f == 2 then 0 else -1591714625843505035404471191406250
    | _ => 0
  | 2 => match h with
    | 0 => if f == 2 then 0 else 587026291817742316609000000000000
    | 1 => 391331482128267522286441162109375
    | 2 => match f with | 0 => 32095820448356882276500000000000 | 1 => 32095820448356882276562500000000 | _ => 32095820448356882276500000000000
    | 3 => if f == 2 then 0 else -245354880923665318300250000000000
    | 4 => if f == 2 then 0 else -397928656460876258851062500000000
    | 5 => if f == 2 then 0 else -497410820576095323563897216796875
    | 6 => if f == 2 then 0 else -596892984691314388276625000000000
    | 7 => if f == 2 then 0 else -696375148806533452989456054687500
    | 8 => if f == 2 then 0 else -795857312921752517702235595703125
    | 9 => if f == 2 then 0 else -895339477036971582414937500000000
    | 10 => if f == 2 then 0 else -994821641152190647127794433593750
    | 11 => if f == 2 then 0 else -1094303805267409711840500000000000
    | 12 => if f == 2 then 0 else -1193785969382628776553312500000000
    | 13 => if f == 2 then 0 else -1293268133497847841266132812500000
    | 14 => if f == 2 then 0 else -1392750297613066905978875000000000
    | 15 => if f == 2 then 0 else -1492232461728285970691691650390625
    | 16 => if f == 2 then 0 else -1591714625843505035404471191406250
    | _ => 0
  | 3 => match h with
    | 0 => if f == 2 then 0 else 978415911196691905254000000000000
    | 1 => match f with | 0 => 782698332410028091706250000000000 | 1 => 782698332410028091706312500000000 | _ => 782698332410028091706250000000000
    | 2 => match f with | 0 => 586997223192401283429750000000000 | 1 => 586997223192401283429812500000000 | _ => 586997223192401283429750000000000
    | 3 => match f with | 0 => 59792670150756562801250000000000 | 1 => 59792670150756562801312500000000 | _ => 59792670150756562801250000000000
    | 4 => if f == 2 then 0 else -301642476902132678084687500000000
    | 5 => if f == 2 then 0 else -497410820576095323563897216796875
    | 6 => if f == 2 then 0 else -596892984691314388276625000000000
    | 7 => if f == 2 then 0 else -696375148806533452989456054687500
    | 8 => if f == 2 then 0 else -795857312921752517702235595703125
    | 9 => if f == 2 then 0 else -895339477036971582414937500000000
    | 10 => if f == 2 then 0 else -994821641152190647127794433593750
    | 11 => if f == 2 then 0 else -1094303805267409711840500000000000
    | 12 => if f == 2 then 0 else -1193785969382628776553312500000000
    | 13 => if f == 2 then 0 else -1293268133497847841266132812500000
    | 14 => if f == 2 then 0 else -1392750297613066905978875000000000
    | 15 => if f == 2 then 0 else -1492232461728285970691691650390625
    | 16 => if f == 2 then 0 else -1591714625843505035404471191406250
    | _ => 0
  | 4 => match h with
    | 0 => if f == 2 then 0 else 1369851068770019532349250000000000
    | 1 => match f with | 0 => 1174100550845281708258937500000000 | 1 => 1174100550845281708259000000000000 | _ => 1174100550845281708258937500000000
    | 2 => match f with | 0 => 978371947884351870291812500000000 | 1 => 978371947884351870291875000000000 | _ => 978371947884351870291812500000000
    | 3 => match f with | 0 => 782662964256535044572937500000000 | 1 => 782662964256535044573000000000000 | _ => 782662964256535044572937500000000
    | 4 => match f with | 0 => 89894210445792612873500000000000 | 1 => 89894210445792612873562500000000 | _ => 89894210445792612873500000000000
    | 5 => if f == 2 then 0 else -354323036991645483547937500000000
    | 6 => if f == 2 then 0 else -595700197877978810895750000000000
    | 7 => if f == 2 then 0 else -696375148806533452989456054687500
    | 8 => if f == 2 then 0 else -795857312921752517702235595703125
    | 9 => if f == 2 then 0 else -895339477036971582414937500000000
    | 10 => if f == 2 then 0 else -994821641152190647127794433593750
    | 11 => if f == 2 then 0 else -1094303805267409711840500000000000
    | 12 => if f == 2 then 0 else -1193785969382628776553312500000000
    | 13 => if f == 2 then 0 else -1293268133497847841266132812500000
    | 14 => if f == 2 then 0 else -1392750297613066905978875000000000
    | 15 => if f == 2 then 0 else -1492232461728285970691691650390625
    | 16 => if f == 2 then 0 else -1591714625843505035404471191406250
    | _ => 0
  | 5 => match h with
    | 0 => if f == 2 then 0 else 1761352104619495180529562500000000
    | 1 => match f with | 0 => 1565557756767141384192812500000000 | 1 => 1565557756767141384192875000000000 | _ => 1565557756767141384192812500000000
    | 2 => match f with | 0 => 1369789915139985521729250000000000 | 1 => 1369789915139985521729312500000000 | _ => 1369789915139985521729250000000000
    | 3 => match f with | 0 => 1174047610705325053412375000000000 | 1 => 1174047610705325053412437500000000 | _ => 1174047610705325053412375000000000
    | 4 => 978328705320668805716102783203125
    | 5 => match f with | 0 => 128431284781021171147562500000000 | 1 => 128431284781021171147625000000000 | _ => 128431284781021171147562500000000
    | 6 => if f == 2 then 0 else -394350296020869526708437500000000
    | 7 => if f == 2 then 0 else -675186841943647678265687500000000
    | 8 => if f == 2 then 0 else -795857312921752517702235595703125
    | 9 => if f == 2 then 0 else -895339477036971582414937500000000
    | 10 => if f == 2 then 0 else -994821641152190647127794433593750
    | 11 => if f == 2 then 0 else -1094303805267409711840500000000000
    | 12 => if f == 2 then 0 else -1193785969382628776553312500000000
    | 13 => if f == 2 then 0 else -1293268133497847841266132812500000
    | 14 => if f == 2 then 0 else -1392750297613066905978875000000000
    | 15 => if f == 2 then 0 else -1492232461728285970691691650390625
    | 16 => if f == 2 then 0 else -1591714625843505035404471191406250
    | _ => 0
  | 6 => match h with
    | 0 => if f == 2 then 0 else 2152940800324202773202687500000000
    | 1 => match f with | 0 => 1957093440021453109119625000000000 | 1 => 1957093440021453109119687500000000 | _ => 1957093440021453109119625000000000
    | 2 => match f with | 0 => 1761274524009306458362687500000000 | 1 => 1761274524009306458362750000000000 | _ => 1761274524009306458362687500000000
    | 3 => match f with | 0 => 1565485421474637548804687500000000 | 1 => 1565485421474637548804750000000000 | _ => 1565485421474637548804687500000000
    | 4 => match f with | 0 => 1369725969655874166418187500000000 | 1 => 1369725969655874166418250000000000 | _ => 1369725969655874166418187500000000
    | 5 => match f with | 0 => 1173994446384802566859375000000000 | 1 => 1173994446384802566859437500000000 | _ => 1173994446384802566859375000000000
    | 6 => match f with | 0 => 167322795824686776405812500000000 | 1 => 167322795824686776405875000000000 | _ => 167322795824686776405812500000000
    | 7 => if f == 2 then 0 else -433845899987437999392687500000000
    | 8 => if f == 2 then 0 else -754274744712324867778312500000000
    | 9 => if f == 2 then 0 else -895339477036971582414937500000000
    | 10 => if f == 2 then 0 else -994821641152190647127794433593750
    | 11 => if f == 2 then 0 else -1094303805267409711840500000000000
    | 12 => if f == 2 then 0 else -1193785969382628776553312500000000
    | 13 => if f == 2 then 0 else -1293268133497847841266132812500000
    | 14 => if f == 2 then 0 else -1392750297613066905978875000000000
    | 15 => if f == 2 then 0 else -1492232461728285970691691650390625
    | 16 => if f == 2 then 0 else -1591714625843505035404471191406250
    | _ => 0
  | 7 => match h with
    | 0 => if f == 2 then 0 else 2544635520929702101368500000000000
    | 1 => match f with | 0 => 2348731272045746410633250000000000 | 1 => 2348731272045746410633312500000000 | _ => 2348731272045746410633250000000000
    | 2 => match f with | 0 => 2152852729078644277478375000000000 | 1 => 2152852729078644277478437500000000 | _ => 2152852729078644277478375000000000
    | 3 => match f with | 0 => 1957004325112164313577375000000000 | 1 => 1957004325112164313577437500000000 | _ => 1957004325112164313577375000000000
    | 4 => match f with | 0 => 1761189016198017365535562500000000 | 1 => 1761189016198017365535625000000000 | _ => 1761189016198017365535562500000000
    | 5 => match f with | 0 => 1565407933716827665670375000000000 | 1 => 1565407933716827665670437500000000 | _ => 1565407933716827665670375000000000
    | 6 => 1369660187448936328002543945312500
    | 7 => match f with | 0 => 207011789462335737378437500000000 | 1 => 207011789462335737378500000000000 | _ => 207011789462335737378437500000000
    | 8 => if f == 2 then 0 else -472145280063031438505312500000000
    | 9 => if f == 2 then 0 else -832465479562770782112375000000000
    | 10 => if f == 2 then 0 else -994821641152190647127794433593750
    | 11 => if f == 2 then 0 else -1094303805267409711840500000000000
    | 12 => if f == 2 then 0 else -1193785969382628776553312500000000
    | 13 => if f == 2 then 0 else -1293268133497847841266132812500000
    | 14 => if f == 2 then 0 else -1392750297613066905978875000000000
    | 15 => if f == 2 then 0 else -1492232461728285970691691650390625
    | 16 => if f == 2 then 0 else -1591714625843505035404471191406250
    | _ => 0
  | 8 => match h with
    | 0 => if f == 2 then 0 else 2936444018697613482838687500000000
    | 1 => match f with | 0 => 2740488357979950676942750000000000 | 1 => 2740488357979950676942812500000000 | _ => 2740488357979950676942750000000000
    | 2 => match f with | 0 => 2544549537011604205280062500000000 | 1 => 2544549537011604205280125000000000 | _ => 2544549537011604205280062500000000
    | 3 => match f with | 0 => 2348634942940458209660687500000000 | 1 => 2348634942940458209660750000000000 | _ => 2348634942940458209660687500000000
    | 4 => match f with | 0 => 2152751181160396765265687500000000 | 1 => 2152751181160396765265750000000000 | _ => 2152751181160396765265687500000000
    | 5 => match f with | 0 => 1956903426252610341005875000000000 | 1 => 1956903426252610341005937500000000 | _ => 1956903426252610341005875000000000
    | 6 => match f with | 0 => 1761094807368923980403000000000000 | 1 => 1761094807368923980403062500000000 | _ => 1761094807368923980403000000000000
    | 7 => 1565325928513070089145764404296875
    | 8 => match f with | 0 => 248495118936447248708562500000000 | 1 => 248495118936447248708625000000000 | _ => 248495118936447248708562500000000
    | 9 => if f == 2 then 0 else -507753156383931052081750000000000
    | 10 => if f == 2 then 0 else -908637586597196327294187500000000
    | 11 => if f == 2 then 0 else -1094303805267409711840500000000000
    | 12 => if f == 2 then 0 else -1193785969382628776553312500000000
    | 13 => if f == 2 then 0 else -1293268133497847841266132812500000
    | 14 => if f == 2 then 0 else -1392750297613066905978875000000000
    | 15 => if f == 2 then 0 else -1492232461728285970691691650390625
    | 16 => if f == 2 then 0 else -1591714625843505035404471191406250
    | _ => 0
  | 9 => match h with
    | 0 => if f == 2 then 0 else 3328355340132939094630187500000000
    | 1 => match f with | 0 => 3132365999916643620267875000000000 | 1 => 3132365999916643620267937500000000 | _ => 3132365999916643620267875000000000
    | 2 => match f with | 0 => 2936378725153896196518500000000000 | 1 => 2936378725153896196518562500000000 | _ => 2936378725153896196518500000000000
    | 3 => match f with | 0 => 2740402466500581098450375000000000 | 1 => 2740402466500581098450437500000000 | _ => 2740402466500581098450375000000000
    | 4 => match f with | 0 => 2544446690975969613785062500000000 | 1 => 2544446690975969613785125000000000 | _ => 2544446690975969613785062500000000
    | 5 => match f with | 0 => 2348520664019983062211312500000000 | 1 => 2348520664019983062211375000000000 | _ => 2348520664019983062211312500000000
    | 6 => match f with | 0 => 2152632565080631762917250000000000 | 1 => 2152632565080631762917312500000000 | _ => 2152632565080631762917250000000000
    | 7 => match f with | 0 => 1956788518034772886002812500000000 | 1 => 1956788518034772886002875000000000 | _ => 1956788518034772886002812500000000
    | 8 => match f with | 0 => 1760991669577203850289062500000000 | 1 => 1760991669577203850289125000000000 | _ => 1760991669577203850289062500000000
    | 9 => match f with | 0 => 294015704042599498342937500000000 | 1 => 294015704042599498343000000000000 | _ => 294015704042599498342937500000000
    | 10 => if f == 2 then 0 else -537305149256769558201812500000000
    | 11 => if f == 2 then 0 else -980267781045576041883812500000000
    | 12 => if f == 2 then 0 else -1193785969382628776553312500000000
    | 13 => if f == 2 then 0 else -1293268133497847841266132812500000
    | 14 => if f == 2 then 0 else -1392750297613066905978875000000000
    | 15 => if f == 2 then 0 else -1492232461728285970691691650390625
    | 16 => if f == 2 then 0 else -1591714625843505035404471191406250
    | _ => 0
  | 10 => match h with
    | 0 => if f == 2 then 0 else 3720334020565530043354500000000000
    | 1 => match f with | 0 => 3524340549442138467766250000000000 | 1 => 3524340549442138467766312500000000 | _ => 3524340549442138467766250000000000
    | 2 => match f with | 0 => 3328331242460526392654375000000000 | 1 => 3328331242460526392654437500000000 | _ => 3328331242460526392654375000000000
    | 3 => match f with | 0 => 3132314017549804067780687500000000 | 1 => 3132314017549804067780750000000000 | _ => 3132314017549804067780687500000000
    | 4 => match f with | 0 => 2936298744887942716932187500000000 | 1 => 2936298744887942716932250000000000 | _ => 2936298744887942716932187500000000
    | 5 => match f with | 0 => 2740296861898685660799187500000000 | 1 => 2740296861898685660799250000000000 | _ => 2740296861898685660799187500000000
    | 6 => match f with | 0 => 2544320659172349516745875000000000 | 1 => 2544320659172349516745937500000000 | _ => 2544320659172349516745875000000000
    | 7 => match f with | 0 => 2348382214949910957430062500000000 | 1 => 2348382214949910957430125000000000 | _ => 2348382214949910957430062500000000
    | 8 => match f with | 0 => 2152492018061222092162312500000000 | 1 => 2152492018061222092162375000000000 | _ => 2152492018061222092162312500000000
    | 9 => 1956657410641337611432205566406250
    | 10 => match f with | 0 => 348620114320843409161937500000000 | 1 => 348620114320843409162000000000000 | _ => 348620114320843409161937500000000
    | 11 => if f == 2 then 0 else -553231404371470572544937500000000
    | 12 => if f == 2 then 0 else -1039185331365483923201750000000000
    | 13 => if f == 2 then 0 else -1285788111068241697949375000000000
    | 14 => if f == 2 then 0 else -1392750297613066905978875000000000
    | 15 => if f == 2 then 0 else -1492232461728285970691691650390625
    | 16 => if f == 2 then 0 else -1591714625843505035404471191406250
    | _ => 0
  | 11 => match h with
    | 0 => if f == 2 then 0 else 4112320962812313194530625000000000
    | 1 => match f with | 0 => 3916359163405362617989625000000000 | 1 => 3916359163405362617989687500000000 | _ => 3916359163405362617989625000000000
    | 2 => match f with | 0 => 3720365692281971042401375000000000 | 1 => 3720365692281971042401437500000000 | _ => 3720365692281971042401375000000000
    | 3 => match f with | 0 => 3524344562873526769477312500000000 | 1 => 3524344562873526769477375000000000 | _ => 3524344562873526769477312500000000
    | 4 => match f with | 0 => 3328302510866456829197937500000000 | 1 => 3328302510866456829198000000000000 | _ => 3328302510866456829197937500000000
    | 5 => match f with | 0 => 3132249267351357948905500000000000 | 1 => 3132249267351357948905562500000000 | _ => 3132249267351357948905500000000000
    | 6 => match f with | 0 => 2936197547617226635377250000000000 | 1 => 2936197547617226635377312500000000 | _ => 2936197547617226635377250000000000
    | 7 => match f with | 0 => 2740162608727288687965250000000000 | 1 => 2740162608727288687965312500000000 | _ => 2740162608727288687965250000000000
    | 8 => match f with | 0 => 2544161232900991053622250000000000 | 1 => 2544161232900991053622312500000000 | _ => 2544161232900991053622250000000000
    | 9 => match f with | 0 => 2348210040765484931020500000000000 | 1 => 2348210040765484931020562500000000 | _ => 2348210040765484931020500000000000
    | 10 => match f with | 0 => 2152323151705471372575500000000000 | 1 => 2152323151705471372575562500000000 | _ => 2152323151705471372575500000000000
    | 11 => match f with | 0 => 418676449616556128768562500000000 | 1 => 418676449616556128768625000000000 | _ => 418676449616556128768562500000000
    | 12 => if f == 2 then 0 else -545979771959968373706625000000000
    | 13 => if f == 2 then 0 else -1071863737978591281890500000000000
    | 14 => if f == 2 then 0 else -1351223068567410281116062500000000
    | 15 => if f == 2 then 0 else -1492232461728285970691691650390625
    | 16 => if f == 2 then 0 else -1591714625843505035404471191406250
    | _ => 0
  | 12 => match h with
    | 0 => if f == 2 then 0 else 4504244561626214347612375000000000
    | 1 => match f with | 0 => 4308346105652145769165750000000000 | 1 => 4308346105652145769165812500000000 | _ => 4308346105652145769165750000000000
    | 2 => match f with | 0 => 4112407951098859588249187500000000 | 1 => 4112407951098859588249250000000000 | _ => 4112407951098859588249187500000000
    | 3 => match f with | 0 => 3916428666887666650035687500000000 | 1 => 3916428666887666650035750000000000 | _ => 3916428666887666650035687500000000
    | 4 => match f with | 0 => 3720408997896654589782562500000000 | 1 => 3720408997896654589782625000000000 | _ => 3720408997896654589782562500000000
    | 5 => match f with | 0 => 3524352706819620575961687500000000 | 1 => 3524352706819620575961750000000000 | _ => 3524352706819620575961687500000000
    | 6 => match f with | 0 => 3328267425397102530200875000000000 | 1 => 3328267425397102530200937500000000 | _ => 3328267425397102530200875000000000
    | 7 => match f with | 0 => 3132165360379883956650875000000000 | 1 => 3132165360379883956650937500000000 | _ => 3132165360379883956650875000000000
    | 8 => match f with | 0 => 2936063617172003298825437500000000 | 1 => 2936063617172003298825500000000000 | _ => 2936063617172003298825437500000000
    | 9 => match f with | 0 => 2739983818885512047910125000000000 | 1 => 2739983818885512047910187500000000 | _ => 2739983818885512047910125000000000
    | 10 => match f with | 0 => 2543950639632530780710000000000000 | 1 => 2543950639632530780710062500000000 | _ => 2543950639632530780710000000000000
    | 11 => match f with | 0 => 2347988892769605133718687500000000 | 1 => 2347988892769605133718750000000000 | _ => 2347988892769605133718687500000000
    | 12 => match f with | 0 => 505788160077277442660937500000000 | 1 => 505788160077277442661000000000000 | _ => 505788160077277442660937500000000
    | 13 => if f == 2 then 0 else -513145076800953283439625000000000
    | 14 => if f == 2 then 0 else -1069204282245658901964937500000000
    | 15 => if f == 2 then 0 else -1368206330210363654154187500000000
    | 16 => if f == 2 then 0 else -1526236526652137174468000000000000
    | _ => 0
  | 13 => match h with
    | 0 => if f == 2 then 0 else 4896041473574351504505375000000000
    | 1 => match f with | 0 => 4700222414758718130998500000000000 | 1 => 4700222414758718130998562500000000 | _ => 4700222414758718130998500000000000
    | 2 => match f with | 0 => 4504366519521245464675937500000000 | 1 => 4504366519521245464676000000000000 | _ => 4504366519521245464675937500000000
    | 3 => 4308468004869690770541687500000000
    | 4 => match f with | 0 => 4112521580050722617423937500000000 | 1 => 4112521580050722617424000000000000 | _ => 4112521580050722617423937500000000
    | 5 => match f with | 0 => 3916523269664656667483062500000000 | 1 => 3916523269664656667483125000000000 | _ => 3916523269664656667483062500000000
    | 6 => match f with | 0 => 3720471555431539677300625000000000 | 1 => 3720471555431539677300687500000000 | _ => 3720471555431539677300625000000000
    | 7 => match f with | 0 => 3524368846795645272301500000000000 | 1 => 3524368846795645272301562500000000 | _ => 3524368846795645272301500000000000
    | 8 => match f with | 0 => 3328223213744985800655750000000000 | 1 => 3328223213744985800655812500000000 | _ => 3328223213744985800655750000000000
    | 9 => match f with | 0 => 3132050177391474582310000000000000 | 1 => 3132050177391474582310062500000000 | _ => 3132050177391474582310000000000000
    | 10 => match f with | 0 => 2935874133358382074692250000000000 | 1 => 2935874133358382074692312500000000 | _ => 2935874133358382074692250000000000
    | 11 => match f with | 0 => 2739728667401032674672625000000000 | 1 => 2739728667401032674672687500000000 | _ => 2739728667401032674672625000000000
    | 12 => 2543654633833738894861867187500000
    | 13 => match f with | 0 => 598973334088457953610750000000000 | 1 => 598973334088457953610812500000000 | _ => 598973334088457953610750000000000
    | 14 => if f == 2 then 0 else -471200186316249397586562500000000
    | 15 => if f == 2 then 0 else -1052145937326816613526812500000000
    | 16 => if f == 2 then 0 else -1362490863778387091723562500000000
    | _ => 0
  | 14 => match h with
    | 0 => if f == 2 then 0 else 5287679591205618251518875000000000
    | 1 => match f with | 0 => 5091934205233663463643500000000000 | 1 => 5091934205233663463643562500000000 | _ => 5091934205233663463643500000000000
    | 2 => match f with | 0 => 4896163548824354852944437500000000 | 1 => 4896163548824354852944500000000000 | _ => 4896163548824354852944437500000000
    | 3 => match f with | 0 => 4700360854507627076776937500000000 | 1 => 4700360854507627076777000000000000 | _ => 4700360854507627076776937500000000
    | 4 => match f with | 0 => 4504518200822854517305437500000000 | 1 => 4504518200822854517305500000000000 | _ => 4504518200822854517305437500000000
    | 5 => match f with | 0 => 4308626698130890647847812500000000 | 1 => 4308626698130890647847875000000000 | _ => 4308626698130890647847812500000000
    | 6 => match f with | 0 => 4112676972703328487298500000000000 | 1 => 4112676972703328487298562500000000 | _ => 4112676972703328487298500000000000
    | 7 => 3916660112896964215592687500000000
    | 8 => match f with | 0 => 3720569286452008237346937500000000 | 1 => 3720569286452008237347000000000000 | _ => 3720569286452008237346937500000000
    | 9 => match f with | 0 => 3524402265457659597545125000000000 | 1 => 3524402265457659597545187500000000 | _ => 3524402265457659597545125000000000
    | 10 => match f with | 0 => 3328165065273080874731125000000000 | 1 => 3328165065273080874731187500000000 | _ => 3328165065273080874731125000000000
    | 11 => match f with | 0 => 3131876734535620234293937500000000 | 1 => 3131876734535620234294000000000000 | _ => 3131876734535620234293937500000000
    | 12 => match f with | 0 => 2935574869240043792132937500000000 | 1 => 2935574869240043792133000000000000 | _ => 2935574869240043792132937500000000
    | 13 => match f with | 0 => 2739320374897872656005125000000000 | 1 => 2739320374897872656005187500000000 | _ => 2739320374897872656005125000000000
    | 14 => match f with | 0 => 690691315704885034293812500000000 | 1 => 690691315704885034293875000000000 | _ => 690691315704885034293812500000000
    | 15 => if f == 2 then 0 else -431456084423675657133562500000000
    | 16 => if f == 2 then 0 else -1037428738896560612044250000000000
    | _ => 0
  | 15 => match h with
    | 0 => if f == 2 then 0 else 5679170363149527827269375000000000
    | 1 => match f with | 0 => 5483475518052280685041312500000000 | 1 => 5483475518052280685041375000000000 | _ => 5483475518052280685041312500000000
    | 2 => match f with | 0 => 5287768937457810405279062500000000 | 1 => 5287768937457810405279125000000000 | _ => 5287768937457810405279062500000000
    | 3 => match f with | 0 => 5092046161877172195719562500000000 | 1 => 5092046161877172195719625000000000 | _ => 5092046161877172195719562500000000
    | 4 => match f with | 0 => 4896301206206782256220437500000000 | 1 => 4896301206206782256220500000000000 | _ => 4896301206206782256220437500000000
    | 5 => match f with | 0 => 4700526148986014968946062500000000 | 1 => 4700526148986014968946125000000000 | _ => 4700526148986014968946062500000000
    | 6 => match f with | 0 => 4504710692316057030710125000000000 | 1 => 4504710692316057030710187500000000 | _ => 4504710692316057030710125000000000
    | 7 => match f with | 0 => 4308841765786876172083937500000000 | 1 => 4308841765786876172084000000000000 | _ => 4308841765786876172083937500000000
    | 8 => match f with | 0 => 4112903328440705516950437500000000 | 1 => 4112903328440705516950500000000000 | _ => 4112903328440705516950437500000000
    | 9 => match f with | 0 => 3916876665826817043173000000000000 | 1 => 3916876665826817043173062500000000 | _ => 3916876665826817043173000000000000
    | 10 => match f with | 0 => 3720741726748002155605312500000000 | 1 => 3720741726748002155605375000000000 | _ => 3720741726748002155605312500000000
    | 11 => match f with | 0 => 3524480465126773118615625000000000 | 1 => 3524480465126773118615687500000000 | _ => 3524480465126773118615625000000000
    | 12 => 3328083857924386064388250000000000
    | 13 => match f with | 0 => 3131565439698956794646750000000000 | 1 => 3131565439698956794646812500000000 | _ => 3131565439698956794646750000000000
    | 14 => 2934986115962006417148308349609375
    | 15 => 780489224522094252687812500000000
    | 16 => if f == 2 then 0 else -394592091729928710114125000000000
    | _ => 0
  | 16 => match h with
    | 0 => if f == 2 then 0 else 6070560053344022111725187500000000
    | 1 => match f with | 0 => 5874888679241221244565562500000000 | 1 => 5874888679241221244565625000000000 | _ => 5874888679241221244565562500000000
    | 2 => match f with | 0 => 5679214488619086824397687500000000 | 1 => 5679214488619086824397750000000000 | _ => 5679214488619086824397687500000000
    | 3 => match f with | 0 => 5483536073217952074717500000000000 | 1 => 5483536073217952074717562500000000 | _ => 5483536073217952074717500000000000
    | 4 => match f with | 0 => 5287851320648316830768875000000000 | 1 => 5287851320648316830768937500000000 | _ => 5287851320648316830768875000000000
    | 5 => match f with | 0 => 5092157062325930845417562500000000 | 1 => 5092157062325930845417625000000000 | _ => 5092157062325930845417562500000000
    | 6 => match f with | 0 => 4896448545374418747962125000000000 | 1 => 4896448545374418747962187500000000 | _ => 4896448545374418747962125000000000
    | 7 => match f with | 0 => 4700718640479217482350625000000000 | 1 => 4700718640479217482350687500000000 | _ => 4700718640479217482350625000000000
    | 8 => match f with | 0 => 4504956653668482464504937500000000 | 1 => 4504956653668482464505000000000000 | _ => 4504956653668482464504937500000000
    | 9 => match f with | 0 => 4309146543984446818308062500000000 | 1 => 4309146543984446818308125000000000 | _ => 4309146543984446818308062500000000
    | 10 => match f with | 0 => 4113264249990460229584312500000000 | 1 => 4113264249990460229584375000000000 | _ => 4113264249990460229584312500000000
    | 11 => match f with | 0 => 3917273679531547227070375000000000 | 1 => 3917273679531547227070437500000000 | _ => 3917273679531547227070375000000000
    | 12 => match f with | 0 => 3721120694375244603871000000000000 | 1 => 3721120694375244603871062500000000 | _ => 3721120694375244603871000000000000
    | 13 => match f with | 0 => 3524724087172857549643625000000000 | 1 => 3524724087172857549643687500000000 | _ => 3524724087172857549643625000000000
    | 14 => match f with | 0 => 3327962046901343848874125000000000 | 1 => 3327962046901343848874187500000000 | _ => 3327962046901343848874125000000000
    | 15 => 3130651857026140178291528808593750
    | 16 => match f with | 0 => 869218394812271921460437500000000 | 1 => 869218394812271921460500000000000 | _ => 869218394812271921460437500000000
    | _ => 0
  | _ => 0
private def cert_1_3_0_1CoreUQ (a h f : Nat) : UQ := ⟨cert_1_3_0_1Num a h f, cert_1_3_0_1Den⟩

private def cert_1_3_0_1Params : CertParams :=
  ⟨⟨1, 3⟩, ⟨0, 1⟩, ⟨337058682679, 1000000000000⟩, ⟨39466771465677826543, 2361183241434822606848⟩,
   ⟨2, 3⟩, ⟨1, 2⟩, ⟨1988823951963, 1000000000000⟩, ⟨662941317321, 1000000000000⟩,
   ⟨0, 1⟩, ⟨2, 3⟩, 16, 295147905179352825856000000000000⟩

private theorem cert_1_3_0_1_chk : checkCertUQ cert_1_3_0_1Params cert_1_3_0_1CoreUQ = true := by decide +kernel

/-- Global upper bound at (1/3, 0): global infinite-state upper bound and asymptotic UpperRate. -/
theorem cert_1_3_0_1_global :
    (∀ r w, Policy (1 / 3 : Rat) (0 : Rat) 0 0 0 r w → r ≤ (337058682679 / 1000000000000 : Rat) * w) ∧
    (∀ R W : Nat → Rat, (∀ n, Policy (1 / 3 : Rat) (0 : Rat) 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W (337058682679 / 1000000000000 : Rat)) := by
  have h := (cert_uq_sound cert_1_3_0_1Params cert_1_3_0_1CoreUQ (fun _ _ _ => rfl) cert_1_3_0_1_chk).2
  have hα : cert_1_3_0_1Params.α.toRat = (1 / 3 : Rat) := by decide +kernel
  have hγ : cert_1_3_0_1Params.γ.toRat = (0 : Rat) := by decide +kernel
  have hρ : cert_1_3_0_1Params.ρ.toRat = (337058682679 / 1000000000000 : Rat) := by decide +kernel
  rw [hα, hγ, hρ] at h
  exact h

private def cert_3_10_1_2Den : Nat := 295147905179352825856000000000000
private def cert_3_10_1_2Num (a h f : Nat) : Int :=
  match a with
  | 0 => match h with
    | 0 => 0
    | 1 => if f == 2 then 0 else -96481286519796704111283790675968
    | 2 => if f == 2 then 0 else -192962573039593408222567581351936
    | 3 => if f == 2 then 0 else -289443859559390112333851372027904
    | 4 => if f == 2 then 0 else -385925146079186816445135162703872
    | 5 => if f == 2 then 0 else -482406432598983520556418953379840
    | 6 => if f == 2 then 0 else -578887719118780224667702744055808
    | 7 => if f == 2 then 0 else -675369005638576928778986534731776
    | 8 => if f == 2 then 0 else -771850292158373632890270325407744
    | 9 => if f == 2 then 0 else -868331578678170337001554116083712
    | 10 => if f == 2 then 0 else -964812865197967041112837906759680
    | 11 => if f == 2 then 0 else -1061294151717763745224121697435648
    | 12 => if f == 2 then 0 else -1157775438237560449335405488111616
    | 13 => if f == 2 then 0 else -1254256724757357153446689278787584
    | 14 => if f == 2 then 0 else -1350738011277153857557973069463552
    | 15 => if f == 2 then 0 else -1447219297796950561669256860139520
    | 16 => if f == 2 then 0 else -1543700584316747265780540650815488
    | _ => 0
  | 1 => match h with
    | 0 => if f == 2 then 0 else 225123001877305971581937500000000
    | 1 => match f with | 0 => -15873829931981712708812500000000 | 1 => 87427936880791776340812500000000 | _ => 87427936880791776340750000000000
    | 2 => if f == 2 then 0 else -192962573039593408222500000000000
    | 3 => if f == 2 then 0 else -289443859559390112333851318359375
    | 4 => if f == 2 then 0 else -385925146079186816445062500000000
    | 5 => if f == 2 then 0 else -482406432598983520556418945312500
    | 6 => if f == 2 then 0 else -578887719118780224667702636718750
    | 7 => if f == 2 then 0 else -675369005638576928778937500000000
    | 8 => if f == 2 then 0 else -771850292158373632890270263671875
    | 9 => if f == 2 then 0 else -868331578678170337001500000000000
    | 10 => if f == 2 then 0 else -964812865197967041112837890625000
    | 11 => if f == 2 then 0 else -1061294151717763745224121582031250
    | 12 => if f == 2 then 0 else -1157775438237560449335312500000000
    | 13 => if f == 2 then 0 else -1254256724757357153446689208984375
    | 14 => if f == 2 then 0 else -1350738011277153857557937500000000
    | 15 => if f == 2 then 0 else -1447219297796950561669256835937500
    | 16 => if f == 2 then 0 else -1543700584316747265780500000000000
    | _ => 0
  | 2 => match h with
    | 0 => if f == 2 then 0 else 546411486869172427144312500000000
    | 1 => match f with | 0 => 397333237319112243489500000000000 | 1 => 397333237319112243489562500000000 | _ => 397333237319112243489500000000000
    | 2 => match f with | 0 => -8892837063571703778687500000000 | 1 => 190251742644774841678250000000000 | _ => 190251742644774841678187500000000
    | 3 => if f == 2 then 0 else -268132562653103161927125000000000
    | 4 => if f == 2 then 0 else -385925146079186816445062500000000
    | 5 => if f == 2 then 0 else -482406432598983520556418945312500
    | 6 => if f == 2 then 0 else -578887719118780224667702636718750
    | 7 => if f == 2 then 0 else -675369005638576928778937500000000
    | 8 => if f == 2 then 0 else -771850292158373632890270263671875
    | 9 => if f == 2 then 0 else -868331578678170337001500000000000
    | 10 => if f == 2 then 0 else -964812865197967041112837890625000
    | 11 => if f == 2 then 0 else -1061294151717763745224121582031250
    | 12 => if f == 2 then 0 else -1157775438237560449335312500000000
    | 13 => if f == 2 then 0 else -1254256724757357153446689208984375
    | 14 => if f == 2 then 0 else -1350738011277153857557937500000000
    | 15 => if f == 2 then 0 else -1447219297796950561669256835937500
    | 16 => if f == 2 then 0 else -1543700584316747265780500000000000
    | _ => 0
  | 3 => match h with
    | 0 => if f == 2 then 0 else 894260735819312855671875000000000
    | 1 => if f == 2 then 745089571686805573934875000000000 else 745101037836307978656687500000000
    | 2 => 595999855978668365234148681640625
    | 3 => match f with | 0 => 6716798674425365281187500000000 | 1 => 297389869843551437080500000000000 | _ => 297389869843551437080437500000000
    | 4 => if f == 2 then 0 else -330975919595774258303687500000000
    | 5 => if f == 2 then 0 else -482406432598983520556418945312500
    | 6 => if f == 2 then 0 else -578887719118780224667702636718750
    | 7 => if f == 2 then 0 else -675369005638576928778937500000000
    | 8 => if f == 2 then 0 else -771850292158373632890270263671875
    | 9 => if f == 2 then 0 else -868331578678170337001500000000000
    | 10 => if f == 2 then 0 else -964812865197967041112837890625000
    | 11 => if f == 2 then 0 else -1061294151717763745224121582031250
    | 12 => if f == 2 then 0 else -1157775438237560449335312500000000
    | 13 => if f == 2 then 0 else -1254256724757357153446689208984375
    | 14 => if f == 2 then 0 else -1350738011277153857557937500000000
    | 15 => if f == 2 then 0 else -1447219297796950561669256835937500
    | 16 => if f == 2 then 0 else -1543700584316747265780500000000000
    | _ => 0
  | 4 => match h with
    | 0 => if f == 2 then 0 else 1242300031112990902040375000000000
    | 1 => if f == 2 then 1092965575005792394236250000000000 else 1093003795504133743309062500000000
    | 2 => if f == 2 then 943771357292604705917000000000000 else 943797990236048531311187500000000
    | 3 => match f with | 0 => 794666474638224486978937500000000 | 1 => 794666474638224486979000000000000 | _ => 794666474638224486978937500000000
    | 4 => match f with | 0 => 22361944078380686952562500000000 | 1 => 404545751875307158788562500000000 | _ => 404545751875307158788500000000000
    | 5 => if f == 2 then 0 else -393768548444219279520812500000000
    | 6 => if f == 2 then 0 else -578887719118780224667702636718750
    | 7 => if f == 2 then 0 else -675369005638576928778937500000000
    | 8 => if f == 2 then 0 else -771850292158373632890270263671875
    | 9 => if f == 2 then 0 else -868331578678170337001500000000000
    | 10 => if f == 2 then 0 else -964812865197967041112837890625000
    | 11 => if f == 2 then 0 else -1061294151717763745224121582031250
    | 12 => if f == 2 then 0 else -1157775438237560449335312500000000
    | 13 => if f == 2 then 0 else -1254256724757357153446689208984375
    | 14 => if f == 2 then 0 else -1350738011277153857557937500000000
    | 15 => if f == 2 then 0 else -1447219297796950561669256835937500
    | 16 => if f == 2 then 0 else -1543700584316747265780500000000000
    | _ => 0
  | 5 => match h with
    | 0 => if f == 2 then 0 else 1590657914200324272413312500000000
    | 1 => if f == 2 then 1441058662165409910455875000000000 else 1441150674462999237970625000000000
    | 2 => if f == 2 then 1291682750152825216772312500000000 else 1291771526630971301419437500000000
    | 3 => if f == 2 then 1142458199173682099138375000000000 else 1142505053882517227602062500000000
    | 4 => 993333093297780608723581054687500
    | 5 => match f with | 0 => 38176183129756259155125000000000 | 1 => 511786180730773005762187500000000 | _ => 511786180730773005762125000000000
    | 6 => if f == 2 then 0 else -456319614939206799979187500000000
    | 7 => if f == 2 then 0 else -675369005638576928778937500000000
    | 8 => if f == 2 then 0 else -771850292158373632890270263671875
    | 9 => if f == 2 then 0 else -868331578678170337001500000000000
    | 10 => if f == 2 then 0 else -964812865197967041112837890625000
    | 11 => if f == 2 then 0 else -1061294151717763745224121582031250
    | 12 => if f == 2 then 0 else -1157775438237560449335312500000000
    | 13 => if f == 2 then 0 else -1254256724757357153446689208984375
    | 14 => if f == 2 then 0 else -1350738011277153857557937500000000
    | 15 => if f == 2 then 0 else -1447219297796950561669256835937500
    | 16 => if f == 2 then 0 else -1543700584316747265780500000000000
    | _ => 0
  | 6 => match h with
    | 0 => if f == 2 then 0 else 1939508140254082686112750000000000
    | 1 => if f == 2 then 1789513276290928340634000000000000 else 1789702019404397756589937500000000
    | 2 => if f == 2 then 1639846616631823697867875000000000 else 1640059963044030806993000000000000
    | 3 => if f == 2 then 1490416779550785576772437500000000 else 1490572961913569338318375000000000
    | 4 => if f == 2 then 1341152037359715194026625000000000 else 1341226101613487787142000000000000
    | 5 => 1191999711957336730468297363281250
    | 6 => match f with | 0 => 54795630025990167220000000000000 | 1 => 619429213508668020667000000000000 | _ => 619429213508668020666937500000000
    | 7 => if f == 2 then 0 else -517720384512968126348562500000000
    | 8 => if f == 2 then 0 else -771850292158373632890270263671875
    | 9 => if f == 2 then 0 else -868331578678170337001500000000000
    | 10 => if f == 2 then 0 else -964812865197967041112837890625000
    | 11 => if f == 2 then 0 else -1061294151717763745224121582031250
    | 12 => if f == 2 then 0 else -1157775438237560449335312500000000
    | 13 => if f == 2 then 0 else -1254256724757357153446689208984375
    | 14 => if f == 2 then 0 else -1350738011277153857557937500000000
    | 15 => if f == 2 then 0 else -1447219297796950561669256835937500
    | 16 => if f == 2 then 0 else -1543700584316747265780500000000000
    | _ => 0
  | 7 => match h with
    | 0 => if f == 2 then 0 else 2289055755570014188332437500000000
    | 1 => if f == 2 then 2138520788775410607620125000000000 else 2138866817578587305649250000000000
    | 2 => if f == 2 then 1988427061579794446923000000000000 else 1988862965681774233900250000000000
    | 3 => if f == 2 then 1838674437169410436369562500000000 else 1839048969280426291063125000000000
    | 4 => if f == 2 then 1689174129965264942328937500000000 else 1689421010811173586047125000000000
    | 5 => if f == 2 then 1539855710185486229364750000000000 else 1539966773431430899084312500000000
    | 6 => match f with | 0 => 1390666330616892852213062500000000 | 1 => 1390666330616892852213125000000000 | _ => 1390666330616892852213062500000000
    | 7 => match f with | 0 => 75249399992978055581937500000000 | 1 => 728989407821940025720312500000000 | _ => 728989407821940025720250000000000
    | 8 => if f == 2 then 0 else -573643549699938052293500000000000
    | 9 => if f == 2 then 0 else -862372724829415972180062500000000
    | 10 => if f == 2 then 0 else -964812865197967041112837890625000
    | 11 => if f == 2 then 0 else -1061294151717763745224121582031250
    | 12 => if f == 2 then 0 else -1157775438237560449335312500000000
    | 13 => if f == 2 then 0 else -1254256724757357153446689208984375
    | 14 => if f == 2 then 0 else -1350738011277153857557937500000000
    | 15 => if f == 2 then 0 else -1447219297796950561669256835937500
    | 16 => if f == 2 then 0 else -1543700584316747265780500000000000
    | _ => 0
  | 8 => match h with
    | 0 => if f == 2 then 0 else 2639496610883343581259687500000000
    | 1 => if f == 2 then 2488299091548019227792812500000000 else 2488875805337817806396750000000000
    | 2 => if f == 2 then 2337635177359687421799375000000000 else 2338428957284919433853250000000000
    | 3 => if f == 2 then 2187419351221729810876250000000000 else 2188180872375349269433500000000000
    | 4 => if f == 2 then 2037557099660592548923062500000000 else 2038147564697239855626750000000000
    | 5 => if f == 2 then 1887964262512204109385000000000000 else 1888334473332019675116937500000000
    | 6 => if f == 2 then 1738573499204996809677500000000000 else 1738735470379490390775437500000000
    | 7 => 1589332949276448973957729736328125
    | 8 => match f with | 0 => 100057858935510427441500000000000 | 1 => 840726946622984272522500000000000 | _ => 840726946622984272522437500000000
    | 9 => if f == 2 then 0 else -623345730636130144670437500000000
    | 10 => if f == 2 then 0 else -944414158408167778143250000000000
    | 11 => if f == 2 then 0 else -1061294151717763745224121582031250
    | 12 => if f == 2 then 0 else -1157775438237560449335312500000000
    | 13 => if f == 2 then 0 else -1254256724757357153446689208984375
    | 14 => if f == 2 then 0 else -1350738011277153857557937500000000
    | 15 => if f == 2 then 0 else -1447219297796950561669256835937500
    | 16 => if f == 2 then 0 else -1543700584316747265780500000000000
    | _ => 0
  | 9 => match h with
    | 0 => if f == 2 then 0 else 2990945157156237055939562500000000
    | 1 => if f == 2 then 2839040846049824087854125000000000 else 2839918450794580675664625000000000
    | 2 => if f == 2 then 2687698440583622258232750000000000 else 2689007822073916484165812500000000
    | 3 => if f == 2 then 2536883393077040667617250000000000 else 2538258590290937901649062500000000
    | 4 => if f == 2 then 2386518131481867606770937500000000 else 2387711444549420276816187500000000
    | 5 => if f == 2 then 2236516339941504890101375000000000 else 2237398813554588005246812500000000
    | 6 => if f == 2 then 2086801449038275093023187500000000 else 2087341352953253696683312500000000
    | 7 => if f == 2 then 1937312161200231381311062500000000 else 1937545055829667478831875000000000
    | 8 => match f with | 0 => 1787999567936005095702500000000000 | 1 => 1787999567936005095702562500000000 | _ => 1787999567936005095702500000000000
    | 9 => match f with | 0 => 125813934165291000099187500000000 | 1 => 952938293567652619723625000000000 | _ => 952938293567652619723562500000000
    | 10 => if f == 2 then 0 else -671694174019110521621500000000000
    | 11 => if f == 2 then 0 else -1025488636591768358802250000000000
    | 12 => if f == 2 then 0 else -1157775438237560449335312500000000
    | 13 => if f == 2 then 0 else -1254256724757357153446689208984375
    | 14 => if f == 2 then 0 else -1350738011277153857557937500000000
    | 15 => if f == 2 then 0 else -1447219297796950561669256835937500
    | 16 => if f == 2 then 0 else -1543700584316747265780500000000000
    | _ => 0
  | 10 => match h with
    | 0 => if f == 2 then 0 else 3343340805333435276580937500000000
    | 1 => if f == 2 then 3190827533082908145155000000000000 else 3192043251142797122495062500000000
    | 2 => if f == 2 then 3038793049225330501523250000000000 else 3040756029567533176704687500000000
    | 3 => if f == 2 then 2887295770335568093643562500000000 else 2889535263687812359592250000000000
    | 4 => if f == 2 then 2736308481841111670673937500000000 else 2738440916870695577144562500000000
    | 5 => if f == 2 then 2585763184423986910169125000000000 else 2587532888291034725228187500000000
    | 6 => if f == 2 then 2435584723567052757460750000000000 else 2436866046241621538336500000000000
    | 7 => if f == 2 then 2285708212150092714397250000000000 else 2286484527581546372800000000000000
    | 8 => if f == 2 then 2136083106718111945290812500000000 else 2136415912761539266735937500000000
    | 9 => 1986666186595561217447162109375000
    | 10 => match f with | 0 => 153826238650424431799937500000000 | 1 => 1066277755139997396446375000000000 | _ => 1066277755139997396446312500000000
    | 11 => if f == 2 then 0 else -716819432751586814225312500000000
    | 12 => if f == 2 then 0 else -1104260840025008879213250000000000
    | 13 => if f == 2 then 0 else -1254256724757357153446689208984375
    | 14 => if f == 2 then 0 else -1350738011277153857557937500000000
    | 15 => if f == 2 then 0 else -1447219297796950561669256835937500
    | 16 => if f == 2 then 0 else -1543700584316747265780500000000000
    | _ => 0
  | 11 => match h with
    | 0 => if f == 2 then 0 else 3696368431778257636114437500000000
    | 1 => if f == 2 then 3543527161417745514050187500000000 else 3545046768151746329339062500000000
    | 2 => if f == 2 then 3390941806682235527352500000000000 else 3393604483286881749966812500000000
    | 3 => if f == 2 then 3238793712285950522779000000000000 else 3242088739594418185303250000000000
    | 4 => if f == 2 then 3087143326747772438649687500000000 else 3090559650223237564949187500000000
    | 5 => if f == 2 then 2935969165077154751361000000000000 else 2939088853072998827975187500000000
    | 6 => if f == 2 then 2785213037673322870528625000000000 else 2787756256448463591254687500000000
    | 7 => if f == 2 then 2634813545749778934117312500000000 else 2636644628828229620282500000000000
    | 8 => if f == 2 then 2484722587004063643592500000000000 else 2485831940482154715076125000000000
    | 9 => if f == 2 then 2334907570961904397165687500000000 else 2335381781636942518384562500000000
    | 10 => 2185332805255117339191878417968750
    | 11 => match f with | 0 => 187210517553064670746312500000000 | 1 => 1182303203921095576791937500000000 | _ => 1182303203921095576791875000000000
    | 12 => if f == 2 then 0 else -754270442316196239335375000000000
    | 13 => if f == 2 then 0 else -1177551436909773065700062500000000
    | 14 => if f == 2 then 0 else -1350738011277153857557937500000000
    | 15 => if f == 2 then 0 else -1447219297796950561669256835937500
    | 16 => if f == 2 then 0 else -1543700584316747265780500000000000
    | _ => 0
  | 12 => match h with
    | 0 => if f == 2 then 0 else 4049452313573450685256812500000000
    | 1 => if f == 2 then 3896723792788377553592625000000000 else 3898412099503097014540750000000000
    | 2 => if f == 2 then 3743908856614655469307875000000000 else 3747141218569296734181625000000000
    | 3 => if f == 2 then 3591304510823490716586437500000000 else 3595656614793839632795875000000000
    | 4 => if f == 2 then 3439085252987795738128250000000000 else 3443991510240461284555062500000000
    | 5 => if f == 2 then 3287307286248100221873500000000000 else 3292198245196914380322875000000000
    | 6 => if f == 2 then 3135949274454416381586937500000000 else 3140350054229009523523000000000000
    | 7 => if f == 2 then 2984959408128884918026312500000000 else 2988540901635737732430500000000000
    | 8 => if f == 2 then 2834290226472229429142562500000000 else 2836882311120983174022812500000000
    | 9 => if f == 2 then 2683915357611074199104125000000000 else 2685496059861201269833937500000000
    | 10 => if f == 2 then 2533830288133686643281000000000000 else 2534501809714448836953500000000000
    | 11 => match f with | 0 => 2383999423914673460936687500000000 | 1 => 2383999423914673460936750000000000 | _ => 2383999423914673460936687500000000
    | 12 => match f with | 0 => 233385211735483022182062500000000 | 1 => 1304723860342082813382187500000000 | _ => 1304723860342082813382125000000000
    | 13 => if f == 2 then 0 else -773449430052551218032000000000000
    | 14 => if f == 2 then 0 else -1237790589631498361891625000000000
    | 15 => if f == 2 then 0 else -1447219297796950561669256835937500
    | 16 => if f == 2 then 0 else -1543700584316747265780500000000000
    | _ => 0
  | 13 => match h with
    | 0 => if f == 2 then 0 else 4401879479737609250260687500000000
    | 1 => if f == 2 then 4249748936350559462499000000000000 else 4251377488348631002045062500000000
    | 2 => if f == 2 then 4097157568250477732448875000000000 else 4100605294045363304081500000000000
    | 3 => if f == 2 then 3944453582895640342258375000000000 else 3949541858751722445357500000000000
    | 4 => if f == 2 then 3791920230590869674445625000000000 else 3798175795342070727763250000000000
    | 5 => if f == 2 then 3639715994870727062033062500000000 else 3646510690788692379522437500000000
    | 6 => if f == 2 then 3487881176351003682552687500000000 else 3494571410279977036071937500000000
    | 7 => if f == 2 then 3336382158195261918513250000000000 else 3342410946170165035381562500000000
    | 8 => if f == 2 then 3185162482825350112190812500000000 else 3190116897393807617129937500000000
    | 9 => if f == 2 then 3034181707302358433815375000000000 else 3037815976870290279888062500000000
    | 10 => if f == 2 then 2883435637978050735417437500000000 else 2885674043247258047659000000000000
    | 11 => if f == 2 then 2732958982322816874231062500000000 else 2733888125862814794926875000000000
    | 12 => 2582666042574229582681310791015625
    | 13 => match f with | 0 => 310013275631658784307000000000000 | 1 => 1442371201619948755317000000000000 | _ => 1442371201619948755316937500000000
    | 14 => if f == 2 then 0 else -749123603912109895744125000000000
    | 15 => if f == 2 then 0 else -1238384514554603255885437500000000
    | 16 => if f == 2 then 0 else -1462070982191701832938875000000000
    | _ => 0
  | 14 => match h with
    | 0 => if f == 2 then 0 else 4753050792978558496097062500000000
    | 1 => if f == 2 then 4601865106925845694568375000000000 else 4603179275056255630626437500000000
    | 2 => if f == 2 then 4449949719241914586945812500000000 else 4453086643063858641104000000000000
    | 3 => if f == 2 then 4297589890111342222786437500000000 else 4302729340040909786410625000000000
    | 4 => if f == 2 then 4145122549711151782291687500000000 else 4152061039299953540324875000000000
    | 5 => if f == 2 then 3992809622500918847052312500000000 else 4001035678642361514240062500000000
    | 6 => if f == 2 then 3840780199512908358426500000000000 else 3849612493202871704349250000000000
    | 7 => if f == 2 then 3689041071999925131455687500000000 else 3697763726648332344635125000000000
    | 8 => if f == 2 then 3537525408706472133516750000000000 else 3545485711948681404027375000000000
    | 9 => if f == 2 then 3386148716539231744935500000000000 else 3392813821990698821755687500000000
    | 10 => if f == 2 then 3234854217916371128522062500000000 else 3239841183810958970700312500000000
    | 11 => if f == 2 then 3083642508402853887846875000000000 else 3086739653536180290166250000000000
    | 12 => if f == 2 then 2932586705597103354744000000000000 else 2933778719843476080326000000000000
    | 13 => match f with | 0 => 2781332661233785704426062500000000 | 1 => 2781332661233785704426125000000000 | _ => 2781332661233785704426062500000000
    | 14 => match f with | 0 => 392485187587041277918625000000000 | 1 => 1582940466927418062995187500000000 | _ => 1582940466927418062995125000000000
    | 15 => if f == 2 then 0 else -716449423401373242760937500000000
    | 16 => if f == 2 then 0 else -1226980495363865074891187500000000
    | _ => 0
  | 15 => match h with
    | 0 => if f == 2 then 0 else 5102751001463931848861687500000000
    | 1 => if f == 2 then 4952564481335432256184937500000000 else 4953395416371848606178687500000000
    | 2 => if f == 2 then 4801611941132743071304937500000000 else 4803920350117405968721750000000000
    | 3 => if f == 2 then 4650007359702377801906750000000000 else 4654288708436474360610562500000000
    | 4 => if f == 2 then 4498038860543225629972500000000000 else 4504453547501001601189125000000000
    | 5 => if f == 2 then 4346024031491957669980562500000000 else 4354356444667837737318500000000000
    | 6 => if f == 2 then 4194188213775626499671312500000000 else 4203926281830130210348687500000000
    | 7 => if f == 2 then 4042614903164895282647500000000000 else 4053079094280851206052937500000000
    | 8 => if f == 2 then 3891261106571437300701812500000000 else 3901720121850640762661187500000000
    | 9 => if f == 2 then 3740005724552481961349250000000000 else 3749749977743425140884687500000000
    | 10 => if f == 2 then 3588702818146049302330375000000000 else 3597078087785442558613000000000000
    | 11 => if f == 2 then 3437227037918794661619000000000000 else 3443648498819156779793375000000000
    | 12 => if f == 2 then 3285512809111511205485562500000000 else 3289486189932753624092187500000000
    | 13 => if f == 2 then 3133597867552853215928750000000000 else 3134776720067042037602812500000000
    | 14 => 2979999279893341826170743164062500
    | 15 => match f with | 0 => 474789744511107698876062500000000 | 1 => 1723426054719229334346250000000000 | _ => 1723426054719229334346187500000000
    | 16 => if f == 2 then 0 else -684014321506802407855250000000000
    | _ => 0
  | 16 => match h with
    | 0 => if f == 2 then 0 else 5451247366678792748455062500000000
    | 1 => if f == 2 then 5301820986646020179341125000000000 else 5302170570965548093578000000000000
    | 2 => if f == 2 then 5151873797320889697180437500000000 else 5153060847372913054314375000000000
    | 3 => if f == 2 then 5001348112194697861897687500000000 else 5003904083952577465927125000000000
    | 4 => if f == 2 then 4850381566443308787332250000000000 else 4854680120778383950220500000000000
    | 5 => if f == 2 then 4699227040990699634773125000000000 else 4705360157955821966914687500000000
    | 6 => if f == 2 then 4548130579380524951354062500000000 else 4555903052778447887038625000000000
    | 7 => if f == 2 then 4397243709776740950675250000000000 else 4406250029951342240633625000000000
    | 8 => if f == 2 then 4246595653206586011765562500000000 else 4256317124767477213472937500000000
    | 9 => if f == 2 then 4096109460861453558441062500000000 else 4105984387645384499518500000000000
    | 10 => if f == 2 then 3945633140629494233354750000000000 else 3955080462040109375858687500000000
    | 11 => if f == 2 then 3794963537255310047704375000000000 else 3803360552887430809762625000000000
    | 12 => if f == 2 then 3643852651584009961556125000000000 else 3650474952952747325900500000000000
    | 13 => if f == 2 then 3491994572091713125363937500000000 else 3495924080472342530944000000000000
    | 14 => 3338994247212335862995500000000000
    | 15 => match f with | 0 => 3178665898552897947915500000000000 | 1 => 3178665898552897947915562500000000 | _ => 3178665898552897947915500000000000
    | 16 => match f with | 0 => 564312432800044587199687500000000 | 1 => 1873184900525861251266062500000000 | _ => 1873184900525861251266062500000000
    | _ => 0
  | _ => 0
private def cert_3_10_1_2CoreUQ (a h f : Nat) : UQ := ⟨cert_3_10_1_2Num a h f, cert_3_10_1_2Den⟩

private def cert_3_10_1_2Params : CertParams :=
  ⟨⟨3, 10⟩, ⟨1, 2⟩, ⟨326891313903, 1000000000000⟩, ⟨147505008655870101189974404957, 1152921504606846976000000000000⟩,
   ⟨7, 10⟩, ⟨3, 7⟩, ⟨673108686097, 400000000000⟩, ⟨673108686097, 1000000000000⟩,
   ⟨7, 20⟩, ⟨7, 20⟩, 16, 295147905179352825856000000000000⟩

private theorem cert_3_10_1_2_chk : checkCertUQ cert_3_10_1_2Params cert_3_10_1_2CoreUQ = true := by decide +kernel

/-- Global upper bound at (3/10, 1/2): global infinite-state upper bound and asymptotic UpperRate. -/
theorem cert_3_10_1_2_global :
    (∀ r w, Policy (3 / 10 : Rat) (1 / 2 : Rat) 0 0 0 r w → r ≤ (326891313903 / 1000000000000 : Rat) * w) ∧
    (∀ R W : Nat → Rat, (∀ n, Policy (3 / 10 : Rat) (1 / 2 : Rat) 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W (326891313903 / 1000000000000 : Rat)) := by
  have h := (cert_uq_sound cert_3_10_1_2Params cert_3_10_1_2CoreUQ (fun _ _ _ => rfl) cert_3_10_1_2_chk).2
  have hα : cert_3_10_1_2Params.α.toRat = (3 / 10 : Rat) := by decide +kernel
  have hγ : cert_3_10_1_2Params.γ.toRat = (1 / 2 : Rat) := by decide +kernel
  have hρ : cert_3_10_1_2Params.ρ.toRat = (326891313903 / 1000000000000 : Rat) := by decide +kernel
  rw [hα, hγ, hρ] at h
  exact h

private def cert_7_20_0_1Den : Nat := 295147905179352825856000000000000
private def cert_7_20_0_1Num (a h f : Nat) : Int :=
  match a with
  | 0 => match h with
    | 0 => 0
    | 1 => if f == 2 then 0 else -109446402298466605910775641931776
    | 2 => if f == 2 then 0 else -218892804596933211821551283863552
    | 3 => if f == 2 then 0 else -328339206895399817732326925795328
    | 4 => if f == 2 then 0 else -437785609193866423643102567727104
    | 5 => if f == 2 then 0 else -547232011492333029553878209658880
    | 6 => if f == 2 then 0 else -656678413790799635464653851590656
    | 7 => if f == 2 then 0 else -766124816089266241375429493522432
    | 8 => if f == 2 then 0 else -875571218387732847286205135454208
    | 9 => if f == 2 then 0 else -985017620686199453196980777385984
    | 10 => if f == 2 then 0 else -1094464022984666059107756419317760
    | 11 => if f == 2 then 0 else -1203910425283132665018532061249536
    | 12 => if f == 2 then 0 else -1313356827581599270929307703181312
    | 13 => if f == 2 then 0 else -1422803229880065876840083345113088
    | 14 => if f == 2 then 0 else -1532249632178532482750858987044864
    | 15 => if f == 2 then 0 else -1641696034476999088661634628976640
    | 16 => if f == 2 then 0 else -1751142436775465694572410270908416
    | 17 => if f == 2 then 0 else -1860588839073932300483185912840192
    | 18 => if f == 2 then 0 else -1970035241372398906393961554771968
    | _ => 0
  | 1 => match h with
    | 0 => if f == 2 then 0 else 203257604266019320919187500000000
    | 1 => match f with | 0 => -4038106872189170186812500000000 | 1 => -4038106872189170186750000000000 | _ => -4038106872189170186812500000000
    | 2 => if f == 2 then 0 else -206198705982783883305437500000000
    | 3 => if f == 2 then 0 else -328339206895399817732326904296875
    | 4 => if f == 2 then 0 else -437785609193866423643102539062500
    | 5 => if f == 2 then 0 else -547232011492333029553878173828125
    | 6 => if f == 2 then 0 else -656678413790799635464653808593750
    | 7 => if f == 2 then 0 else -766124816089266241375429443359375
    | 8 => if f == 2 then 0 else -875571218387732847286205078125000
    | 9 => if f == 2 then 0 else -985017620686199453196980712890625
    | 10 => if f == 2 then 0 else -1094464022984666059107756347656250
    | 11 => if f == 2 then 0 else -1203910425283132665018531982421875
    | 12 => if f == 2 then 0 else -1313356827581599270929307617187500
    | 13 => if f == 2 then 0 else -1422803229880065876840083251953125
    | 14 => if f == 2 then 0 else -1532249632178532482750858886718750
    | 15 => if f == 2 then 0 else -1641696034476999088661634521484375
    | 16 => if f == 2 then 0 else -1751142436775465694572410156250000
    | 17 => if f == 2 then 0 else -1860588839073932300483185791015625
    | 18 => if f == 2 then 0 else -1970035241372398906393875000000000
    | _ => 0
  | 2 => match h with
    | 0 => if f == 2 then 0 else 588235353522692232972937500000000
    | 1 => 371403005761772439890448730468750
    | 2 => match f with | 0 => 20633652854931423487250000000000 | 1 => 20633652854931423487312500000000 | _ => 20633652854931423487250000000000
    | 3 => if f == 2 then 0 else -268235269492306319162000000000000
    | 4 => if f == 2 then 0 else -437785609193866423643102539062500
    | 5 => if f == 2 then 0 else -547232011492333029553878173828125
    | 6 => if f == 2 then 0 else -656678413790799635464653808593750
    | 7 => if f == 2 then 0 else -766124816089266241375429443359375
    | 8 => if f == 2 then 0 else -875571218387732847286205078125000
    | 9 => if f == 2 then 0 else -985017620686199453196980712890625
    | 10 => if f == 2 then 0 else -1094464022984666059107756347656250
    | 11 => if f == 2 then 0 else -1203910425283132665018531982421875
    | 12 => if f == 2 then 0 else -1313356827581599270929307617187500
    | 13 => if f == 2 then 0 else -1422803229880065876840083251953125
    | 14 => if f == 2 then 0 else -1532249632178532482750858886718750
    | 15 => if f == 2 then 0 else -1641696034476999088661634521484375
    | 16 => if f == 2 then 0 else -1751142436775465694572410156250000
    | 17 => if f == 2 then 0 else -1860588839073932300483185791015625
    | 18 => if f == 2 then 0 else -1970035241372398906393875000000000
    | _ => 0
  | 3 => match h with
    | 0 => if f == 2 then 0 else 990923999364400420126000000000000
    | 1 => match f with | 0 => 773968701876463889381937500000000 | 1 => 773968701876463889382000000000000 | _ => 773968701876463889381937500000000
    | 2 => 557104508642658659835673095703125
    | 3 => match f with | 0 => 46643932810591017731312500000000 | 1 => 46643932810591017731375000000000 | _ => 46643932810591017731312500000000
    | 4 => if f == 2 then 0 else -328212571111768754141625000000000
    | 5 => if f == 2 then 0 else -547232011492333029553878173828125
    | 6 => if f == 2 then 0 else -656678413790799635464653808593750
    | 7 => if f == 2 then 0 else -766124816089266241375429443359375
    | 8 => if f == 2 then 0 else -875571218387732847286205078125000
    | 9 => if f == 2 then 0 else -985017620686199453196980712890625
    | 10 => if f == 2 then 0 else -1094464022984666059107756347656250
    | 11 => if f == 2 then 0 else -1203910425283132665018531982421875
    | 12 => if f == 2 then 0 else -1313356827581599270929307617187500
    | 13 => if f == 2 then 0 else -1422803229880065876840083251953125
    | 14 => if f == 2 then 0 else -1532249632178532482750858886718750
    | 15 => if f == 2 then 0 else -1641696034476999088661634521484375
    | 16 => if f == 2 then 0 else -1751142436775465694572410156250000
    | 17 => if f == 2 then 0 else -1860588839073932300483185791015625
    | 18 => if f == 2 then 0 else -1970035241372398906393875000000000
    | _ => 0
  | 4 => match h with
    | 0 => if f == 2 then 0 else 1393840980413425405793250000000000
    | 1 => match f with | 0 => 1176716489310673601396312500000000 | 1 => 1176716489310673601396375000000000 | _ => 1176716489310673601396312500000000
    | 2 => match f with | 0 => 959708586397835924278187500000000 | 1 => 959708586397835924278250000000000 | _ => 959708586397835924278187500000000
    | 3 => 742806011523544879780897460937500
    | 4 => match f with | 0 => 78537818166422043052437500000000 | 1 => 78537818166422043052500000000000 | _ => 78537818166422043052437500000000
    | 5 => if f == 2 then 0 else -379138172115582833618125000000000
    | 6 => if f == 2 then 0 else -645628085792883994045437500000000
    | 7 => if f == 2 then 0 else -766124816089266241375429443359375
    | 8 => if f == 2 then 0 else -875571218387732847286205078125000
    | 9 => if f == 2 then 0 else -985017620686199453196980712890625
    | 10 => if f == 2 then 0 else -1094464022984666059107756347656250
    | 11 => if f == 2 then 0 else -1203910425283132665018531982421875
    | 12 => if f == 2 then 0 else -1313356827581599270929307617187500
    | 13 => if f == 2 then 0 else -1422803229880065876840083251953125
    | 14 => if f == 2 then 0 else -1532249632178532482750858886718750
    | 15 => if f == 2 then 0 else -1641696034476999088661634521484375
    | 16 => if f == 2 then 0 else -1751142436775465694572410156250000
    | 17 => if f == 2 then 0 else -1860588839073932300483185791015625
    | 18 => if f == 2 then 0 else -1970035241372398906393875000000000
    | _ => 0
  | 5 => match h with
    | 0 => if f == 2 then 0 else 1797072178175678756815812500000000
    | 1 => match f with | 0 => 1579731166148800716043937500000000 | 1 => 1579731166148800716044000000000000 | _ => 1579731166148800716043937500000000
    | 2 => match f with | 0 => 1362527654021519292630187500000000 | 1 => 1362527654021519292630250000000000 | _ => 1362527654021519292630187500000000
    | 3 => match f with | 0 => 1145456630108413166521000000000000 | 1 => 1145456630108413166521062500000000 | _ => 1145456630108413166521000000000000
    | 4 => 928507514404431099726121826171875
    | 5 => match f with | 0 => 115771667570833607175187500000000 | 1 => 115771667570833607175250000000000 | _ => 115771667570833607175187500000000
    | 6 => if f == 2 then 0 else -421848443813888391861312500000000
    | 7 => if f == 2 then 0 else -731551017156204194956000000000000
    | 8 => if f == 2 then 0 else -875571218387732847286205078125000
    | 9 => if f == 2 then 0 else -985017620686199453196980712890625
    | 10 => if f == 2 then 0 else -1094464022984666059107756347656250
    | 11 => if f == 2 then 0 else -1203910425283132665018531982421875
    | 12 => if f == 2 then 0 else -1313356827581599270929307617187500
    | 13 => if f == 2 then 0 else -1422803229880065876840083251953125
    | 14 => if f == 2 then 0 else -1532249632178532482750858886718750
    | 15 => if f == 2 then 0 else -1641696034476999088661634521484375
    | 16 => if f == 2 then 0 else -1751142436775465694572410156250000
    | 17 => if f == 2 then 0 else -1860588839073932300483185791015625
    | 18 => if f == 2 then 0 else -1970035241372398906393875000000000
    | _ => 0
  | 6 => match h with
    | 0 => if f == 2 then 0 else 2200705486225595118249000000000000
    | 1 => match f with | 0 => 1983109117242323359526375000000000 | 1 => 1983109117242323359526437500000000 | _ => 1983109117242323359526375000000000
    | 2 => match f with | 0 => 1765659555574430669689875000000000 | 1 => 1765659555574430669689937500000000 | _ => 1765659555574430669689875000000000
    | 3 => match f with | 0 => 1548362130701522719139937500000000 | 1 => 1548362130701522719140000000000000 | _ => 1548362130701522719139937500000000
    | 4 => match f with | 0 => 1331214959399178534570750000000000 | 1 => 1331214959399178534570812500000000 | _ => 1331214959399178534570750000000000
    | 5 => 1114209017285317319671346191406250
    | 6 => match f with | 0 => 153313478107555242457187500000000 | 1 => 153313478107555242457250000000000 | _ => 153313478107555242457187500000000
    | 7 => if f == 2 then 0 else -464084929154793840628687500000000
    | 8 => if f == 2 then 0 else -817109497475370465500625000000000
    | 9 => if f == 2 then 0 else -985017620686199453196980712890625
    | 10 => if f == 2 then 0 else -1094464022984666059107756347656250
    | 11 => if f == 2 then 0 else -1203910425283132665018531982421875
    | 12 => if f == 2 then 0 else -1313356827581599270929307617187500
    | 13 => if f == 2 then 0 else -1422803229880065876840083251953125
    | 14 => if f == 2 then 0 else -1532249632178532482750858886718750
    | 15 => if f == 2 then 0 else -1641696034476999088661634521484375
    | 16 => if f == 2 then 0 else -1751142436775465694572410156250000
    | 17 => if f == 2 then 0 else -1860588839073932300483185791015625
    | 18 => if f == 2 then 0 else -1970035241372398906393875000000000
    | _ => 0
  | 7 => match h with
    | 0 => if f == 2 then 0 else 2604813028623099813019375000000000
    | 1 => match f with | 0 => 2386944017482695497793812500000000 | 1 => 2386944017482695497793875000000000 | _ => 2386944017482695497793812500000000
    | 2 => match f with | 0 => 2169211916052688292139375000000000 | 1 => 2169211916052688292139437500000000 | _ => 2169211916052688292139375000000000
    | 3 => match f with | 0 => 1951635448834447633339562500000000 | 1 => 1951635448834447633339625000000000 | _ => 1951635448834447633339562500000000
    | 4 => match f with | 0 => 1734225994753492219383687500000000 | 1 => 1734225994753492219383750000000000 | _ => 1734225994753492219383687500000000
    | 5 => match f with | 0 => 1516986402476839090644562500000000 | 1 => 1516986402476839090644625000000000 | _ => 1516986402476839090644562500000000
    | 6 => 1299910520166203539616570556640625
    | 7 => match f with | 0 => 191532126297705605561812500000000 | 1 => 191532126297705605561875000000000 | _ => 191532126297705605561812500000000
    | 8 => if f == 2 then 0 else -505280125798116631207500000000000
    | 9 => if f == 2 then 0 else -901866986488703922054000000000000
    | 10 => if f == 2 then 0 else -1094464022984666059107756347656250
    | 11 => if f == 2 then 0 else -1203910425283132665018531982421875
    | 12 => if f == 2 then 0 else -1313356827581599270929307617187500
    | 13 => if f == 2 then 0 else -1422803229880065876840083251953125
    | 14 => if f == 2 then 0 else -1532249632178532482750858886718750
    | 15 => if f == 2 then 0 else -1641696034476999088661634521484375
    | 16 => if f == 2 then 0 else -1751142436775465694572410156250000
    | 17 => if f == 2 then 0 else -1860588839073932300483185791015625
    | 18 => if f == 2 then 0 else -1970035241372398906393875000000000
    | _ => 0
  | 8 => match h with
    | 0 => if f == 2 then 0 else 3009426906455279255580812500000000
    | 1 => match f with | 0 => 2791303634424137451151750000000000 | 1 => 2791303634424137451151812500000000 | _ => 2791303634424137451151750000000000
    | 2 => match f with | 0 => 2573282498029420944195875000000000 | 1 => 2573282498029420944195937500000000 | _ => 2573282498029420944195875000000000
    | 3 => match f with | 0 => 2355395863556221973543062500000000 | 1 => 2355395863556221973543125000000000 | _ => 2355395863556221973543062500000000
    | 4 => match f with | 0 => 2137670951838705172756062500000000 | 1 => 2137670951838705172756125000000000 | _ => 2137670951838705172756062500000000
    | 5 => match f with | 0 => 1920127326768019399696312500000000 | 1 => 1920127326768019399696375000000000 | _ => 1920127326768019399696312500000000
    | 6 => match f with | 0 => 1702774787589743119445187500000000 | 1 => 1702774787589743119445250000000000 | _ => 1702774787589743119445187500000000
    | 7 => 1485612023047089759561794921875000
    | 8 => match f with | 0 => 231238329770116908935812500000000 | 1 => 231238329770116908935875000000000 | _ => 231238329770116908935812500000000
    | 9 => if f == 2 then 0 else -544186775853345667525687500000000
    | 10 => if f == 2 then 0 else -984864055049657567637687500000000
    | 11 => if f == 2 then 0 else -1203910425283132665018531982421875
    | 12 => if f == 2 then 0 else -1313356827581599270929307617187500
    | 13 => if f == 2 then 0 else -1422803229880065876840083251953125
    | 14 => if f == 2 then 0 else -1532249632178532482750858886718750
    | 15 => if f == 2 then 0 else -1641696034476999088661634521484375
    | 16 => if f == 2 then 0 else -1751142436775465694572410156250000
    | 17 => if f == 2 then 0 else -1860588839073932300483185791015625
    | 18 => if f == 2 then 0 else -1970035241372398906393875000000000
    | _ => 0
  | 9 => match h with
    | 0 => if f == 2 then 0 else 3414512983084542606663125000000000
    | 1 => match f with | 0 => 3196200030585753821212312500000000 | 1 => 3196200030585753821212375000000000 | _ => 3196200030585753821212312500000000
    | 2 => match f with | 0 => 2977929104908219032550875000000000 | 1 => 2977929104908219032550937500000000 | _ => 2977929104908219032550875000000000
    | 3 => match f with | 0 => 2759742128174467460718687500000000 | 1 => 2759742128174467460718750000000000 | _ => 2759742128174467460718687500000000
    | 4 => match f with | 0 => 2541680541255693037009500000000000 | 1 => 2541680541255693037009562500000000 | _ => 2541680541255693037009500000000000
    | 5 => match f with | 0 => 2323782042384818205876687500000000 | 1 => 2323782042384818205876750000000000 | _ => 2323782042384818205876687500000000
    | 6 => match f with | 0 => 2106077064597527930656937500000000 | 1 => 2106077064597527930657000000000000 | _ => 2106077064597527930656937500000000
    | 7 => match f with | 0 => 1888585404733760025551000000000000 | 1 => 1888585404733760025551062500000000 | _ => 1888585404733760025551000000000000
    | 8 => 1671313525927975979507019287109375
    | 9 => match f with | 0 => 274213885511233575539187500000000 | 1 => 274213885511233575539250000000000 | _ => 274213885511233575539187500000000
    | 10 => if f == 2 then 0 else -578063653187489529644875000000000
    | 11 => if f == 2 then 0 else -1063992067671314925376000000000000
    | 12 => if f == 2 then 0 else -1313356827581599270929307617187500
    | 13 => if f == 2 then 0 else -1422803229880065876840083251953125
    | 14 => if f == 2 then 0 else -1532249632178532482750858886718750
    | 15 => if f == 2 then 0 else -1641696034476999088661634521484375
    | 16 => if f == 2 then 0 else -1751142436775465694572410156250000
    | 17 => if f == 2 then 0 else -1860588839073932300483185791015625
    | 18 => if f == 2 then 0 else -1970035241372398906393875000000000
    | _ => 0
  | 10 => match h with
    | 0 => if f == 2 then 0 else 3819951323439436065357125000000000
    | 1 => match f with | 0 => 3601560321129747000154625000000000 | 1 => 3601560321129747000154687500000000 | _ => 3601560321129747000154625000000000
    | 2 => match f with | 0 => 3383133490270900523096062500000000 | 1 => 3383133490270900523096125000000000 | _ => 3383133490270900523096062500000000
    | 3 => match f with | 0 => 3164713646737905676178375000000000 | 1 => 3164713646737905676178437500000000 | _ => 3164713646737905676178375000000000
    | 4 => match f with | 0 => 2946349182015889151970187500000000 | 1 => 2946349182015889151970250000000000 | _ => 2946349182015889151970187500000000
    | 5 => match f with | 0 => 2728091286846928716998812500000000 | 1 => 2728091286846928716998875000000000 | _ => 2728091286846928716998812500000000
    | 6 => match f with | 0 => 2509990147201668325853375000000000 | 1 => 2509990147201668325853437500000000 | _ => 2509990147201668325853375000000000
    | 7 => match f with | 0 => 2292090322515930396775375000000000 | 1 => 2292090322515930396775437500000000 | _ => 2292090322515930396775375000000000
    | 8 => match f with | 0 => 2074425745890463197233312500000000 | 1 => 2074425745890463197233375000000000 | _ => 2074425745890463197233312500000000
    | 9 => 1857015028808862199452243652343750
    | 10 => match f with | 0 => 324374830853900490998375000000000 | 1 => 324374830853900490998437500000000 | _ => 324374830853900490998375000000000
    | 11 => if f == 2 then 0 else -600886084980786855062812500000000
    | 12 => if f == 2 then 0 else -1130489648714129346633687500000000
    | 13 => if f == 2 then 0 else -1410104731627641543766750000000000
    | 14 => if f == 2 then 0 else -1532249632178532482750858886718750
    | 15 => if f == 2 then 0 else -1641696034476999088661634521484375
    | 16 => if f == 2 then 0 else -1751142436775465694572410156250000
    | 17 => if f == 2 then 0 else -1860588839073932300483185791015625
    | 18 => if f == 2 then 0 else -1970035241372398906393875000000000
    | _ => 0
  | 11 => match h with
    | 0 => if f == 2 then 0 else 4225534613443144329304250000000000
    | 1 => match f with | 0 => 4007210149867604743263062500000000 | 1 => 4007210149867604743263125000000000 | _ => 4007210149867604743263062500000000
    | 2 => match f with | 0 => 3788770342546462381657250000000000 | 1 => 3788770342546462381657312500000000 | _ => 3788770342546462381657250000000000
    | 3 => match f with | 0 => 3570247652650222078279062500000000 | 1 => 3570247652650222078279125000000000 | _ => 3570247652650222078279062500000000
    | 4 => match f with | 0 => 3351685273043958531202500000000000 | 1 => 3351685273043958531202562500000000 | _ => 3351685273043958531202500000000000
    | 5 => match f with | 0 => 3133136260473840871982812500000000 | 1 => 3133136260473840871982875000000000 | _ => 3133136260473840871982812500000000
    | 6 => match f with | 0 => 2914661250189467336997937500000000 | 1 => 2914661250189467336998000000000000 | _ => 2914661250189467336997937500000000
    | 7 => match f with | 0 => 2696324536248940910210375000000000 | 1 => 2696324536248940910210437500000000 | _ => 2696324536248940910210375000000000
    | 8 => match f with | 0 => 2478188506184865050255062500000000 | 1 => 2478188506184865050255125000000000 | _ => 2478188506184865050255062500000000
    | 9 => match f with | 0 => 2260306742340602102035750000000000 | 1 => 2260306742340602102035812500000000 | _ => 2260306742340602102035750000000000
    | 10 => 2042716531689748419397468017578125
    | 11 => match f with | 0 => 382663390523992057854375000000000 | 1 => 382663390523992057854437500000000 | _ => 382663390523992057854375000000000
    | 12 => if f == 2 then 0 else -611204494731892409101000000000000
    | 13 => if f == 2 then 0 else -1183264202033129799939375000000000
    | 14 => if f == 2 then 0 else -1494223253428082900727500000000000
    | 15 => if f == 2 then 0 else -1641696034476999088661634521484375
    | 16 => if f == 2 then 0 else -1751142436775465694572410156250000
    | 17 => if f == 2 then 0 else -1860588839073932300483185791015625
    | 18 => if f == 2 then 0 else -1970035241372398906393875000000000
    | _ => 0
  | 12 => match h with
    | 0 => if f == 2 then 0 else 4630994331512003560523375000000000
    | 1 => match f with | 0 => 4412884077749726271959187500000000 | 1 => 4412884077749726271959250000000000 | _ => 4412884077749726271959187500000000
    | 2 => match f with | 0 => 4194598195210908659359375000000000 | 1 => 4194598195210908659359437500000000 | _ => 4194598195210908659359375000000000
    | 3 => match f with | 0 => 3976149214776140094278062500000000 | 1 => 3976149214776140094278125000000000 | _ => 3976149214776140094278062500000000
    | 4 => match f with | 0 => 3757562010674177041181562500000000 | 1 => 3757562010674177041181625000000000 | _ => 3757562010674177041181562500000000
    | 5 => match f with | 0 => 3538875565287677436954437500000000 | 1 => 3538875565287677436954500000000000 | _ => 3538875565287677436954437500000000
    | 6 => match f with | 0 => 3320143718936159272460312500000000 | 1 => 3320143718936159272460375000000000 | _ => 3320143718936159272460312500000000
    | 7 => match f with | 0 => 3101434306367938935841437500000000 | 1 => 3101434306367938935841500000000000 | _ => 3101434306367938935841437500000000
    | 8 => match f with | 0 => 2882826067609924811233500000000000 | 1 => 2882826067609924811233562500000000 | _ => 2882826067609924811233500000000000
    | 9 => match f with | 0 => 2664402847835044655506625000000000 | 1 => 2664402847835044655506687500000000 | _ => 2664402847835044655506625000000000
    | 10 => match f with | 0 => 2446244940038085269045437500000000 | 1 => 2446244940038085269045500000000000 | _ => 2446244940038085269045437500000000
    | 11 => 2228418034570634639342692382812500
    | 12 => match f with | 0 => 451192104541834173884375000000000 | 1 => 451192104541834173884437500000000 | _ => 451192104541834173884375000000000
    | 13 => if f == 2 then 0 else -605768820871074041333000000000000
    | 14 => if f == 2 then 0 else -1220345231480095694564250000000000
    | 15 => if f == 2 then 0 else -1567341781330959750045937500000000
    | 16 => if f == 2 then 0 else -1751142436775465694572410156250000
    | 17 => if f == 2 then 0 else -1860588839073932300483185791015625
    | 18 => if f == 2 then 0 else -1970035241372398906393875000000000
    | _ => 0
  | 13 => match h with
    | 0 => if f == 2 then 0 else 5036056231356232810713625000000000
    | 1 => match f with | 0 => 4818272145321816123930000000000000 | 1 => 4818272145321816123930062500000000 | _ => 4818272145321816123930000000000000
    | 2 => match f with | 0 => 4600289158875478851653000000000000 | 1 => 4600289158875478851653062500000000 | _ => 4600289158875478851653000000000000
    | 3 => match f with | 0 => 4382096879536928621456937500000000 | 1 => 4382096879536928621457000000000000 | _ => 4382096879536928621456937500000000
    | 4 => match f with | 0 => 4163693980677676306174437500000000 | 1 => 4163693980677676306174500000000000 | _ => 4163693980677676306174437500000000
    | 5 => match f with | 0 => 3945091851369068313871875000000000 | 1 => 3945091851369068313871937500000000 | _ => 3945091851369068313871875000000000
    | 6 => match f with | 0 => 3726318342277139897609312500000000 | 1 => 3726318342277139897609375000000000 | _ => 3726318342277139897609312500000000
    | 7 => match f with | 0 => 3507421035489965167255875000000000 | 1 => 3507421035489965167255937500000000 | _ => 3507421035489965167255875000000000
    | 8 => match f with | 0 => 3288469190048987957583125000000000 | 1 => 3288469190048987957583187500000000 | _ => 3288469190048987957583125000000000
    | 9 => match f with | 0 => 3069553248029397801791375000000000 | 1 => 3069553248029397801791437500000000 | _ => 3069553248029397801791375000000000
    | 10 => match f with | 0 => 2850780621620493581350312500000000 | 1 => 2850780621620493581350375000000000 | _ => 2850780621620493581350312500000000
    | 11 => match f with | 0 => 2632266571157817740303562500000000 | 1 => 2632266571157817740303625000000000 | _ => 2632266571157817740303562500000000
    | 12 => 2414119537451520859287916748046875
    | 13 => match f with | 0 => 535587370259966171810562500000000 | 1 => 535587370259966171810625000000000 | _ => 535587370259966171810562500000000
    | 14 => if f == 2 then 0 else -575923067471348162955562500000000
    | 15 => if f == 2 then 0 else -1225997706934020138782625000000000
    | 16 => if f == 2 then 0 else -1601532402365087782988000000000000
    | 17 => if f == 2 then 0 else -1815489501238939074859187500000000
    | 18 => if f == 2 then 0 else -1935489107396421251606625000000000
    | _ => 0
  | 14 => match h with
    | 0 => if f == 2 then 0 else 5440512391134435229025812500000000
    | 1 => match f with | 0 => 5223097691579299629587062500000000 | 1 => 5223097691579299629587125000000000 | _ => 5223097691579299629587062500000000
    | 2 => match f with | 0 => 5005503391932786422016750000000000 | 1 => 5005503391932786422016812500000000 | _ => 5005503391932786422016750000000000
    | 3 => match f with | 0 => 4787702263132682921267062500000000 | 1 => 4787702263132682921267125000000000 | _ => 4787702263132682921267062500000000
    | 4 => match f with | 0 => 4569669363679376863307437500000000 | 1 => 4569669363679376863307500000000000 | _ => 4569669363679376863307437500000000
    | 5 => match f with | 0 => 4351385511111221086930562500000000 | 1 => 4351385511111221086930625000000000 | _ => 4351385511111221086930562500000000
    | 6 => match f with | 0 => 4132841912024750111122500000000000 | 1 => 4132841912024750111122562500000000 | _ => 4132841912024750111122500000000000
    | 7 => match f with | 0 => 3914045891308922842362125000000000 | 1 => 3914045891308922842362187500000000 | _ => 3914045891308922842362125000000000
    | 8 => match f with | 0 => 3695027368085369675481750000000000 | 1 => 3695027368085369675481812500000000 | _ => 3695027368085369675481750000000000
    | 9 => match f with | 0 => 3475845268503077068324562500000000 | 1 => 3475845268503077068324625000000000 | _ => 3475845268503077068324562500000000
    | 10 => match f with | 0 => 3256592429622605857579750000000000 | 1 => 3256592429622605857579812500000000 | _ => 3256592429622605857579750000000000
    | 11 => match f with | 0 => 3037396776612369090760937500000000 | 1 => 3037396776612369090761000000000000 | _ => 3037396776612369090760937500000000
    | 12 => match f with | 0 => 2818415805841286129917125000000000 | 1 => 2818415805841286129917187500000000 | _ => 2818415805841286129917125000000000
    | 13 => 2599821040332407079233141113281250
    | 14 => match f with | 0 => 631358405816471220723000000000000 | 1 => 631358405816471220723062500000000 | _ => 631358405816471220723000000000000
    | 15 => if f == 2 then 0 else -528576129704894513829937500000000
    | 16 => if f == 2 then 0 else -1204183504456506812370250000000000
    | 17 => if f == 2 then 0 else -1592633089803615032328375000000000
    | 18 => if f == 2 then 0 else -1812609493695279563339250000000000
    | _ => 0
  | 15 => match h with
    | 0 => if f == 2 then 0 else 5844282547451115627983125000000000
    | 1 => match f with | 0 => 5627201390922824157931562500000000 | 1 => 5627201390922824157931625000000000 | _ => 5627201390922824157931562500000000
    | 2 => match f with | 0 => 5409991202561550066265812500000000 | 1 => 5409991202561550066265875000000000 | _ => 5409991202561550066265812500000000
    | 3 => match f with | 0 => 5192620504974537028906062500000000 | 1 => 5192620504974537028906125000000000 | _ => 5192620504974537028906062500000000
    | 4 => match f with | 0 => 4975053661305951876578437500000000 | 1 => 4975053661305951876578500000000000 | _ => 4975053661305951876578437500000000
    | 5 => match f with | 0 => 4757252195128952899145312500000000 | 1 => 4757252195128952899145375000000000 | _ => 4757252195128952899145312500000000
    | 6 => match f with | 0 => 4539177379068429324534375000000000 | 1 => 4539177379068429324534437500000000 | _ => 4539177379068429324534375000000000
    | 7 => match f with | 0 => 4320794577295521580853875000000000 | 1 => 4320794577295521580853937500000000 | _ => 4320794577295521580853875000000000
    | 8 => match f with | 0 => 4102079838738198803059125000000000 | 1 => 4102079838738198803059187500000000 | _ => 4102079838738198803059125000000000
    | 9 => match f with | 0 => 3883029112138237888278875000000000 | 1 => 3883029112138237888278937500000000 | _ => 3883029112138237888278875000000000
    | 10 => match f with | 0 => 3663670070927331281671562500000000 | 1 => 3663670070927331281671625000000000 | _ => 3663670070927331281671562500000000
    | 11 => match f with | 0 => 3444075722330094589470562500000000 | 1 => 3444075722330094589470625000000000 | _ => 3444075722330094589470562500000000
    | 12 => match f with | 0 => 3224377513214918652615812500000000 | 1 => 3224377513214918652615875000000000 | _ => 3224377513214918652615812500000000
    | 13 => match f with | 0 => 3004773326015333038021187500000000 | 1 => 3004773326015333038021250000000000 | _ => 3004773326015333038021187500000000
    | 14 => 2785522543213293299178365478515625
    | 15 => match f with | 0 => 726123280548099754887625000000000 | 1 => 726123280548099754887687500000000 | _ => 726123280548099754887625000000000
    | 16 => if f == 2 then 0 else -482777131669020118162562500000000
    | 17 => if f == 2 then 0 else -1184105482576238046165500000000000
    | 18 => if f == 2 then 0 else -1585412108711582932110375000000000
    | _ => 0
  | 16 => match h with
    | 0 => if f == 2 then 0 else 6247433266717942643792812500000000
    | 1 => match f with | 0 => 6030591740736618899596250000000000 | 1 => 6030591740736618899596312500000000 | _ => 6030591740736618899596250000000000
    | 2 => match f with | 0 => 5813679640937431421362187500000000 | 1 => 5813679640937431421362250000000000 | _ => 5813679640937431421362187500000000
    | 3 => match f with | 0 => 5596673214644766597514187500000000 | 1 => 5596673214644766597514250000000000 | _ => 5596673214644766597514187500000000
    | 4 => match f with | 0 => 5379542098491807120382437500000000 | 1 => 5379542098491807120382500000000000 | _ => 5379542098491807120382437500000000
    | 5 => match f with | 0 => 5162248282098496680565375000000000 | 1 => 5162248282098496680565437500000000 | _ => 5162248282098496680565375000000000
    | 6 => match f with | 0 => 4944745439503829419940687500000000 | 1 => 4944745439503829419940750000000000 | _ => 4944745439503829419940687500000000
    | 7 => match f with | 0 => 4726979091759121025329625000000000 | 1 => 4726979091759121025329687500000000 | _ => 4726979091759121025329625000000000
    | 8 => match f with | 0 => 4508888330995269073365000000000000 | 1 => 4508888330995269073365062500000000 | _ => 4508888330995269073365000000000000
    | 9 => match f with | 0 => 4290410188672778729120750000000000 | 1 => 4290410188672778729120812500000000 | _ => 4290410188672778729120750000000000
    | 10 => match f with | 0 => 4071488146893627995758812500000000 | 1 => 4071488146893627995758875000000000 | _ => 4071488146893627995758812500000000
    | 11 => match f with | 0 => 3852086682115421329343312500000000 | 1 => 3852086682115421329343375000000000 | _ => 3852086682115421329343312500000000
    | 12 => match f with | 0 => 3632213860871291936862687500000000 | 1 => 3632213860871291936862750000000000 | _ => 3632213860871291936862687500000000
    | 13 => match f with | 0 => 3411953351219121124443312500000000 | 1 => 3411953351219121124443375000000000 | _ => 3411953351219121124443312500000000
    | 14 => match f with | 0 => 3191504683359579835923687500000000 | 1 => 3191504683359579835923750000000000 | _ => 3191504683359579835923687500000000
    | 15 => 2971224046094179519123589843750000
    | 16 => match f with | 0 => 819689805730098890985625000000000 | 1 => 819689805730098890985687500000000 | _ => 819689805730098890985625000000000
    | 17 => if f == 2 then 0 else -438821748324883257982312500000000
    | 18 => if f == 2 then 0 else -1166352999141438383858312500000000
    | _ => 0
  | 17 => match h with
    | 0 => if f == 2 then 0 else 6650138957826115311586125000000000
    | 1 => match f with | 0 => 6433428497506538502030687500000000 | 1 => 6433428497506538502030750000000000 | _ => 6433428497506538502030687500000000
    | 2 => match f with | 0 => 6216691575480951808508250000000000 | 1 => 6216691575480951808508312500000000 | _ => 6216691575480951808508250000000000
    | 3 => match f with | 0 => 5999916716071691340758625000000000 | 1 => 5999916716071691340758687500000000 | _ => 5999916716071691340758625000000000
    | 4 => match f with | 0 => 5783087757507955080042437500000000 | 1 => 5783087757507955080042500000000000 | _ => 5783087757507955080042437500000000
    | 5 => match f with | 0 => 5566182132631450164582312500000000 | 1 => 5566182132631450164582375000000000 | _ => 5566182132631450164582312500000000
    | 6 => match f with | 0 => 5349168656744002152789437500000000 | 1 => 5349168656744002152789500000000000 | _ => 5349168656744002152789437500000000
    | 7 => match f with | 0 => 5132004790320560364692125000000000 | 1 => 5132004790320560364692187500000000 | _ => 5132004790320560364692125000000000
    | 8 => match f with | 0 => 4914633452451322569818375000000000 | 1 => 4914633452451322569818437500000000 | _ => 4914633452451322569818375000000000
    | 9 => match f with | 0 => 4696979694834058662506937500000000 | 1 => 4696979694834058662507000000000000 | _ => 4696979694834058662506937500000000
    | 10 => match f with | 0 => 4478948010053154661958812500000000 | 1 => 4478948010053154661958875000000000 | _ => 4478948010053154661958812500000000
    | 11 => match f with | 0 => 4260421921568804486807062500000000 | 1 => 4260421921568804486807125000000000 | _ => 4260421921568804486807062500000000
    | 12 => match f with | 0 => 4041269093082466302784125000000000 | 1 => 4041269093082466302784187500000000 | _ => 4041269093082466302784125000000000
    | 13 => match f with | 0 => 3821358020101126374550812500000000 | 1 => 3821358020101126374550875000000000 | _ => 3821358020101126374550812500000000
    | 14 => match f with | 0 => 3600597295423894709980750000000000 | 1 => 3600597295423894709980812500000000 | _ => 3600597295423894709980750000000000
    | 15 => match f with | 0 => 3379016919362858280848750000000000 | 1 => 3379016919362858280848812500000000 | _ => 3379016919362858280848750000000000
    | 16 => 3156925548975065739068814208984375
    | 17 => 912307717477290547215937500000000
    | 18 => if f == 2 then 0 else -396325770265065597598562500000000
    | _ => 0
  | 18 => match h with
    | 0 => if f == 2 then 0 else 7052601241276757957903187500000000
    | 1 => 6835939924125485218572125000000000
    | 2 => 6619273457241006962900187500000000
    | 3 => match f with | 0 => 6402599067690058682088375000000000 | 1 => 6402599067690058682088437500000000 | _ => 6402599067690058682088375000000000
    | 4 => 6185912489421464208753875000000000
    | 5 => 5969207159279567900768875000000000
    | 6 => 5752472980101822616398562500000000
    | 7 => 5535694417792001983743187500000000
    | 8 => match f with | 0 => 5318847573740526969110687500000000 | 1 => 5318847573740526969110750000000000 | _ => 5318847573740526969110687500000000
    | 9 => 5101895680855737520667437500000000
    | 10 => 4884782174381233558669000000000000
    | 11 => 4667420031614861114278000000000000
    | 12 => match f with | 0 => 4449675371476383312359937500000000 | 1 => 4449675371476383312360000000000000 | _ => 4449675371476383312359937500000000
    | 13 => 4231342223073128037323500000000000
    | 14 => 4012103708108676649797062500000000
    | 15 => 3791472321511615858439937500000000
    | 16 => match f with | 0 => 3568698055479771368881687500000000 | 1 => 3568698055479771368881750000000000 | _ => 3568698055479771368881687500000000
    | 17 => match f with | 0 => 3342627051855951959014125000000000 | 1 => 3342627051855951959014187500000000 | _ => 3342627051855951959014125000000000
    | 18 => match f with | 0 => 1010223645698292179553562500000000 | 1 => 1010223645698292179553625000000000 | _ => 1010223645698292179553562500000000
    | _ => 0
  | _ => 0
private def cert_7_20_0_1CoreUQ (a h f : Nat) : UQ := ⟨cert_7_20_0_1Num a h f, cert_7_20_0_1Den⟩

private def cert_7_20_0_1Params : CertParams :=
  ⟨⟨7, 20⟩, ⟨0, 1⟩, ⟨370818834821, 1000000000000⟩, ⟨78844170726441015051134940463, 864691128455135232000000000000⟩,
   ⟨13, 20⟩, ⟨7, 13⟩, ⟨629181165179, 300000000000⟩, ⟨629181165179, 1000000000000⟩,
   ⟨0, 1⟩, ⟨13, 20⟩, 18, 295147905179352825856000000000000⟩

private theorem cert_7_20_0_1_chk : checkCertUQ cert_7_20_0_1Params cert_7_20_0_1CoreUQ = true := by decide +kernel

/-- Global upper bound at (7/20, 0): global infinite-state upper bound and asymptotic UpperRate. -/
theorem cert_7_20_0_1_global :
    (∀ r w, Policy (7 / 20 : Rat) (0 : Rat) 0 0 0 r w → r ≤ (370818834821 / 1000000000000 : Rat) * w) ∧
    (∀ R W : Nat → Rat, (∀ n, Policy (7 / 20 : Rat) (0 : Rat) 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W (370818834821 / 1000000000000 : Rat)) := by
  have h := (cert_uq_sound cert_7_20_0_1Params cert_7_20_0_1CoreUQ (fun _ _ _ => rfl) cert_7_20_0_1_chk).2
  have hα : cert_7_20_0_1Params.α.toRat = (7 / 20 : Rat) := by decide +kernel
  have hγ : cert_7_20_0_1Params.γ.toRat = (0 : Rat) := by decide +kernel
  have hρ : cert_7_20_0_1Params.ρ.toRat = (370818834821 / 1000000000000 : Rat) := by decide +kernel
  rw [hα, hγ, hρ] at h
  exact h

private def cert_7_20_1_2Den : Nat := 295147905179352825856000000000000
private def cert_7_20_1_2Num (a h f : Nat) : Int :=
  match a with
  | 0 => match h with
    | 0 => 0
    | 1 => if f == 2 then 0 else -127005692724786547501887905595392
    | 2 => if f == 2 then 0 else -254011385449573095003775811190784
    | 3 => if f == 2 then 0 else -381017078174359642505663716786176
    | 4 => if f == 2 then 0 else -508022770899146190007551622381568
    | 5 => if f == 2 then 0 else -635028463623932737509439527976960
    | 6 => if f == 2 then 0 else -762034156348719285011327433572352
    | 7 => if f == 2 then 0 else -889039849073505832513215339167744
    | 8 => if f == 2 then 0 else -1016045541798292380015103244763136
    | 9 => if f == 2 then 0 else -1143051234523078927516991150358528
    | 10 => if f == 2 then 0 else -1270056927247865475018879055953920
    | 11 => if f == 2 then 0 else -1397062619972652022520766961549312
    | 12 => if f == 2 then 0 else -1524068312697438570022654867144704
    | 13 => if f == 2 then 0 else -1651074005422225117524542772740096
    | 14 => if f == 2 then 0 else -1778079698147011665026430678335488
    | 15 => if f == 2 then 0 else -1905085390871798212528318583930880
    | 16 => if f == 2 then 0 else -2032091083596584760030206489526272
    | 17 => if f == 2 then 0 else -2159096776321371307532094395121664
    | 18 => if f == 2 then 0 else -2286102469046157855033982300717056
    | _ => 0
  | 1 => match h with
    | 0 => if f == 2 then 0 else 235867715057074593605687500000000
    | 1 => match f with | 0 => -47265789565247527980250000000000 | 1 => 60438211444238219925312500000000 | _ => 60438211444238219925250000000000
    | 2 => if f == 2 then 0 else -254011385449573095003687500000000
    | 3 => if f == 2 then 0 else -381017078174359642505625000000000
    | 4 => if f == 2 then 0 else -508022770899146190007551513671875
    | 5 => if f == 2 then 0 else -635028463623932737509439453125000
    | 6 => if f == 2 then 0 else -762034156348719285011327392578125
    | 7 => if f == 2 then 0 else -889039849073505832513215332031250
    | 8 => if f == 2 then 0 else -1016045541798292380015062500000000
    | 9 => if f == 2 then 0 else -1143051234523078927516937500000000
    | 10 => if f == 2 then 0 else -1270056927247865475018812500000000
    | 11 => if f == 2 then 0 else -1397062619972652022520766845703125
    | 12 => if f == 2 then 0 else -1524068312697438570022654785156250
    | 13 => if f == 2 then 0 else -1651074005422225117524542724609375
    | 14 => if f == 2 then 0 else -1778079698147011665026430664062500
    | 15 => if f == 2 then 0 else -1905085390871798212528250000000000
    | 16 => if f == 2 then 0 else -2032091083596584760030125000000000
    | 17 => if f == 2 then 0 else -2159096776321371307532062500000000
    | 18 => if f == 2 then 0 else -2286102469046157855033937500000000
    | _ => 0
  | 2 => match h with
    | 0 => if f == 2 then 0 else 561665364623770716154812500000000
    | 1 => match f with | 0 => 336690317077071382205937500000000 | 1 => 370350122294774466498562500000000 | _ => 370350122294774466498500000000000
    | 2 => match f with | 0 => -47239966249221056162312500000000 | 1 => 134920479248924150212562500000000 | _ => 134920479248924150212500000000000
    | 3 => if f == 2 then 0 else -344291214348485612975687500000000
    | 4 => if f == 2 then 0 else -508022770899146190007551513671875
    | 5 => if f == 2 then 0 else -635028463623932737509439453125000
    | 6 => if f == 2 then 0 else -762034156348719285011327392578125
    | 7 => if f == 2 then 0 else -889039849073505832513215332031250
    | 8 => if f == 2 then 0 else -1016045541798292380015062500000000
    | 9 => if f == 2 then 0 else -1143051234523078927516937500000000
    | 10 => if f == 2 then 0 else -1270056927247865475018812500000000
    | 11 => if f == 2 then 0 else -1397062619972652022520766845703125
    | 12 => if f == 2 then 0 else -1524068312697438570022654785156250
    | 13 => if f == 2 then 0 else -1651074005422225117524542724609375
    | 14 => if f == 2 then 0 else -1778079698147011665026430664062500
    | 15 => if f == 2 then 0 else -1905085390871798212528250000000000
    | 16 => if f == 2 then 0 else -2032091083596584760030125000000000
    | 17 => if f == 2 then 0 else -2159096776321371307532062500000000
    | 18 => if f == 2 then 0 else -2286102469046157855033937500000000
    | _ => 0
  | 3 => match h with
    | 0 => if f == 2 then 0 else 916965100377620894087750000000000
    | 1 => match f with | 0 => 711405730186487670193500000000000 | 1 => 720606653633607587824625000000000 | _ => 720606653633607587824562500000000
    | 2 => match f with | 0 => 504426637363698835062375000000000 | 1 => 510855817006484346964375000000000 | _ => 510855817006484346964312500000000
    | 3 => match f with | 0 => -40218323611544541345250000000000 | 1 => 220252193920070617632500000000000 | _ => 220252193920070617632437500000000
    | 4 => if f == 2 then 0 else -424026801612211278524750000000000
    | 5 => if f == 2 then 0 else -635028463623932737509439453125000
    | 6 => if f == 2 then 0 else -762034156348719285011327392578125
    | 7 => if f == 2 then 0 else -889039849073505832513215332031250
    | 8 => if f == 2 then 0 else -1016045541798292380015062500000000
    | 9 => if f == 2 then 0 else -1143051234523078927516937500000000
    | 10 => if f == 2 then 0 else -1270056927247865475018812500000000
    | 11 => if f == 2 then 0 else -1397062619972652022520766845703125
    | 12 => if f == 2 then 0 else -1524068312697438570022654785156250
    | 13 => if f == 2 then 0 else -1651074005422225117524542724609375
    | 14 => if f == 2 then 0 else -1778079698147011665026430664062500
    | 15 => if f == 2 then 0 else -1905085390871798212528250000000000
    | 16 => if f == 2 then 0 else -2032091083596584760030125000000000
    | 17 => if f == 2 then 0 else -2159096776321371307532062500000000
    | 18 => if f == 2 then 0 else -2286102469046157855033937500000000
    | _ => 0
  | 4 => match h with
    | 0 => if f == 2 then 0 else 1281630787187931320004750000000000
    | 1 => match f with | 0 => 1083855568949350984761687500000000 | 1 => 1084481440894184094239875000000000 | _ => 1084481440894184094239875000000000
    | 2 => match f with | 0 => 875415908518436211649687500000000 | 1 => 886682849050331125222312500000000 | _ => 886682849050331125222312500000000
    | 3 => 672568849818265113416448486328125
    | 4 => match f with | 0 => -32166572161871426124812500000000 | 1 => 308349175872190314419812500000000 | _ => 308349175872190314419750000000000
    | 5 => if f == 2 then 0 else -502177606088249866530062500000000
    | 6 => if f == 2 then 0 else -762034156348719285011327392578125
    | 7 => if f == 2 then 0 else -889039849073505832513215332031250
    | 8 => if f == 2 then 0 else -1016045541798292380015062500000000
    | 9 => if f == 2 then 0 else -1143051234523078927516937500000000
    | 10 => if f == 2 then 0 else -1270056927247865475018812500000000
    | 11 => if f == 2 then 0 else -1397062619972652022520766845703125
    | 12 => if f == 2 then 0 else -1524068312697438570022654785156250
    | 13 => if f == 2 then 0 else -1651074005422225117524542724609375
    | 14 => if f == 2 then 0 else -1778079698147011665026430664062500
    | 15 => if f == 2 then 0 else -1905085390871798212528250000000000
    | 16 => if f == 2 then 0 else -2032091083596584760030125000000000
    | 17 => if f == 2 then 0 else -2159096776321371307532062500000000
    | 18 => if f == 2 then 0 else -2286102469046157855033937500000000
    | _ => 0
  | 5 => match h with
    | 0 => if f == 2 then 0 else 1647765287447747596425000000000000
    | 1 => if f == 2 then 1449903238497628491527062500000000 else 1450033477333245009620312500000000
    | 2 => match f with | 0 => 1252131874675896822654062500000000 | 1 => 1252690700051786230913500000000000 | _ => 1252690700051786230913437500000000
    | 3 => match f with | 0 => 1043618428220059786513437500000000 | 1 => 1054855215372550427971562500000000 | _ => 1054855215372550427971562500000000
    | 4 => 840711062272831391770560546875000
    | 5 => match f with | 0 => -19586869890235232207937500000000 | 1 => 398710133235291550555250000000000 | _ => 398710133235291550555187500000000
    | 6 => if f == 2 then 0 else -573362332376652948848687500000000
    | 7 => if f == 2 then 0 else -882171939204786202379812500000000
    | 8 => if f == 2 then 0 else -1016045541798292380015062500000000
    | 9 => if f == 2 then 0 else -1143051234523078927516937500000000
    | 10 => if f == 2 then 0 else -1270056927247865475018812500000000
    | 11 => if f == 2 then 0 else -1397062619972652022520766845703125
    | 12 => if f == 2 then 0 else -1524068312697438570022654785156250
    | 13 => if f == 2 then 0 else -1651074005422225117524542724609375
    | 14 => if f == 2 then 0 else -1778079698147011665026430664062500
    | 15 => if f == 2 then 0 else -1905085390871798212528250000000000
    | 16 => if f == 2 then 0 else -2032091083596584760030125000000000
    | 17 => if f == 2 then 0 else -2159096776321371307532062500000000
    | 18 => if f == 2 then 0 else -2286102469046157855033937500000000
    | _ => 0
  | 6 => match h with
    | 0 => if f == 2 then 0 else 2014981506231823829062062500000000
    | 1 => if f == 2 then 1816217353264154558248875000000000 else 1816527206570239884361500000000000
    | 2 => if f == 2 then 1618209012940905128141375000000000 else 1618502813382111555635687500000000
    | 3 => match f with | 0 => 1420446393550626805321562500000000 | 1 => 1420919066413932578968062500000000 | _ => 1420919066413932578968062500000000
    | 4 => match f with | 0 => 1211840443423466940081750000000000 | 1 => 1223037330992521674696062500000000 | _ => 1223037330992521674696062500000000
    | 5 => 1008853274727397670124672607421875
    | 6 => match f with | 0 => 141223161308807708937500000000 | 1 => 492645285988346709690750000000000 | _ => 492645285988346709690687500000000
    | 7 => if f == 2 then 0 else -633549534388274729628750000000000
    | 8 => if f == 2 then 0 else -985590807061346560993625000000000
    | 9 => if f == 2 then 0 else -1143051234523078927516937500000000
    | 10 => if f == 2 then 0 else -1270056927247865475018812500000000
    | 11 => if f == 2 then 0 else -1397062619972652022520766845703125
    | 12 => if f == 2 then 0 else -1524068312697438570022654785156250
    | 13 => if f == 2 then 0 else -1651074005422225117524542724609375
    | 14 => if f == 2 then 0 else -1778079698147011665026430664062500
    | 15 => if f == 2 then 0 else -1905085390871798212528250000000000
    | 16 => if f == 2 then 0 else -2032091083596584760030125000000000
    | 17 => if f == 2 then 0 else -2159096776321371307532062500000000
    | 18 => if f == 2 then 0 else -2286102469046157855033937500000000
    | _ => 0
  | 7 => match h with
    | 0 => if f == 2 then 0 else 2383539491317622583505750000000000
    | 1 => if f == 2 then 2183705256382656097358687500000000 else 2184286793919621066280812500000000
    | 2 => if f == 2 then 1984746885629426081196062500000000 else 1985444057751586798018312500000000
    | 3 => if f == 2 then 1786560326477824135010062500000000 else 1787063224015679190768875000000000
    | 4 => match f with | 0 => 1588816613859024155716250000000000 | 1 => 1589175287912513052666125000000000 | _ => 1589175287912513052666062500000000
    | 5 => match f with | 0 => 1380093376943638917765375000000000 | 1 => 1391234914390388178996937500000000 | _ => 1391234914390388178996937500000000
    | 6 => 1176995487181963948478784667968750
    | 7 => match f with | 0 => 20241400576001528620187500000000 | 1 => 586766480922976209323437500000000 | _ => 586766480922976209323375000000000
    | 8 => if f == 2 then 0 else -693164298918129308879062500000000
    | 9 => if f == 2 then 0 else -1088569338393470610738437500000000
    | 10 => if f == 2 then 0 else -1270056927247865475018812500000000
    | 11 => if f == 2 then 0 else -1397062619972652022520766845703125
    | 12 => if f == 2 then 0 else -1524068312697438570022654785156250
    | 13 => if f == 2 then 0 else -1651074005422225117524542724609375
    | 14 => if f == 2 then 0 else -1778079698147011665026430664062500
    | 15 => if f == 2 then 0 else -1905085390871798212528250000000000
    | 16 => if f == 2 then 0 else -2032091083596584760030125000000000
    | 17 => if f == 2 then 0 else -2159096776321371307532062500000000
    | 18 => if f == 2 then 0 else -2286102469046157855033937500000000
    | _ => 0
  | 8 => match h with
    | 0 => if f == 2 then 0 else 2753580215056768258351937500000000
    | 1 => if f == 2 then 2552623932658081100343125000000000 else 2553566161088827564482437500000000
    | 2 => if f == 2 then 2352565770273021814683812500000000 else 2353865606118272354338625000000000
    | 3 => if f == 2 then 2153380664206986973915125000000000 else 2154569391064416304388125000000000
    | 4 => if f == 2 then 1954976863182223618824750000000000 else 1955754055729348112480687500000000
    | 5 => match f with | 0 => 1757275172215321003583187500000000 | 1 => 1757475703062222833725250000000000 | _ => 1757475703062222833725187500000000
    | 6 => match f with | 0 => 1548395737782556155037687500000000 | 1 => 1559457252140571422636500000000000 | _ => 1559457252140571422636500000000000
    | 7 => match f with | 0 => 1345137699636530226832937500000000 | 1 => 1345137699636530226833000000000000 | _ => 1345137699636530226832937500000000
    | 8 => match f with | 0 => 41159345821790251716812500000000 | 1 => 681296559773153710048812500000000 | _ => 681296559773153710048750000000000
    | 9 => if f == 2 then 0 else -751520959092451577075000000000000
    | 10 => if f == 2 then 0 else -1190580097144415959672187500000000
    | 11 => if f == 2 then 0 else -1397062619972652022520766845703125
    | 12 => if f == 2 then 0 else -1524068312697438570022654785156250
    | 13 => if f == 2 then 0 else -1651074005422225117524542724609375
    | 14 => if f == 2 then 0 else -1778079698147011665026430664062500
    | 15 => if f == 2 then 0 else -1905085390871798212528250000000000
    | 16 => if f == 2 then 0 else -2032091083596584760030125000000000
    | 17 => if f == 2 then 0 else -2159096776321371307532062500000000
    | 18 => if f == 2 then 0 else -2286102469046157855033937500000000
    | _ => 0
  | 9 => match h with
    | 0 => if f == 2 then 0 else 3125034886711515261252250000000000
    | 1 => if f == 2 then 2923080524565804851933375000000000 else 2924438620319858669035125000000000
    | 2 => if f == 2 then 2721905536989401349742687500000000 else 2723987148361147875675125000000000
    | 3 => if f == 2 then 2521603025195548822391437500000000 else 2523797870972400089359062500000000
    | 4 => if f == 2 then 2322159757729872015359250000000000 else 2323985282111152201597687500000000
    | 5 => if f == 2 then 2123496681276984151428125000000000 else 2124651309496998796769750000000000
    | 6 => if f == 2 then 1925846844932837584323375000000000 else 1925874951482318593131937500000000
    | 7 => match f with | 0 => 1716743538455713413115750000000000 | 1 => 1727702479325431309132687500000000 | _ => 1727702479325431309132625000000000
    | 8 => match f with | 0 => 1513279912091096505187062500000000 | 1 => 1513279912091096505187125000000000 | _ => 1513279912091096505187062500000000
    | 9 => match f with | 0 => 63874583004053704891062500000000 | 1 => 776725284591568575813000000000000 | _ => 776725284591568575812937500000000
    | 10 => if f == 2 then 0 else -807112554749120414382187500000000
    | 11 => if f == 2 then 0 else -1290463883189474054076125000000000
    | 12 => if f == 2 then 0 else -1524068312697438570022654785156250
    | 13 => if f == 2 then 0 else -1651074005422225117524542724609375
    | 14 => if f == 2 then 0 else -1778079698147011665026430664062500
    | 15 => if f == 2 then 0 else -1905085390871798212528250000000000
    | 16 => if f == 2 then 0 else -2032091083596584760030125000000000
    | 17 => if f == 2 then 0 else -2159096776321371307532062500000000
    | 18 => if f == 2 then 0 else -2286102469046157855033937500000000
    | _ => 0
  | 10 => match h with
    | 0 => if f == 2 then 0 else 3497570810010306075369500000000000
    | 1 => if f == 2 then 3294941371276653695477187500000000 else 3296705639671750142417812500000000
    | 2 => if f == 2 then 3092815950868646837798562500000000 else 3095767234940250907404687500000000
    | 3 => if f == 2 then 2891422312088269351598312500000000 else 2894878393143289023772812500000000
    | 4 => if f == 2 then 2690863788054590332634500000000000 else 2694176945537437096277937500000000
    | 5 => if f == 2 then 2491142167188430216305125000000000 else 2493807402952833460668500000000000
    | 6 => if f == 2 then 2292197321242130571490625000000000 else 2293909542630823549130437500000000
    | 7 => if f == 2 then 2094283385188242743083125000000000 else 2094604558847144813554500000000000
    | 8 => match f with | 0 => 1885154860603127107925125000000000 | 1 => 1895980108382311726685000000000000 | _ => 1895980108382311726685000000000000
    | 9 => match f with | 0 => 1681422124545662783541187500000000 | 1 => 1681422124545662783541250000000000 | _ => 1681422124545662783541187500000000
    | 10 => match f with | 0 => 90539912354393487906437500000000 | 1 => 874129055494021606497687500000000 | _ => 874129055494021606497625000000000
    | 11 => if f == 2 then 0 else -856627085531825667318437500000000
    | 12 => if f == 2 then 0 else -1385673003946867852810125000000000
    | 13 => if f == 2 then 0 else -1651074005422225117524542724609375
    | 14 => if f == 2 then 0 else -1778079698147011665026430664062500
    | 15 => if f == 2 then 0 else -1905085390871798212528250000000000
    | 16 => if f == 2 then 0 else -2032091083596584760030125000000000
    | 17 => if f == 2 then 0 else -2159096776321371307532062500000000
    | 18 => if f == 2 then 0 else -2286102469046157855033937500000000
    | _ => 0
  | 11 => match h with
    | 0 => if f == 2 then 0 else 3870606126353338522279562500000000
    | 1 => if f == 2 then 3667794997912525836197437500000000 else 3669876962744534436013375000000000
    | 2 => if f == 2 then 3465082950422116759101000000000000 else 3468846512563180119863625000000000
    | 3 => if f == 2 then 3262808398918638078204062500000000 else 3267609652982728317691750000000000
    | 4 => if f == 2 then 3061200467910443810398125000000000 else 3066291810337415276695312500000000
    | 5 => if f == 2 then 2860370258461250663958937500000000 else 2865046286407994724953250000000000
    | 6 => if f == 2 then 2660334448685126953334000000000000 else 2664047369657655486628500000000000
    | 7 => if f == 2 then 2461054726282659093176750000000000 else 2463478538281834832026250000000000
    | 8 => if f == 2 then 2262812502220849419146687500000000 else 2263515656138417996066500000000000
    | 9 => match f with | 0 => 2053658266931053577043812500000000 | 1 => 2064306028594672505708500000000000 | _ => 2064306028594672505708500000000000
    | 10 => 1849564337000229061895233154296875
    | 11 => match f with | 0 => 125886762953252677165875000000000 | 1 => 975873587020734340304500000000000 | _ => 975873587020734340304437500000000
    | 12 => if f == 2 then 0 else -892785429778347218340687500000000
    | 13 => if f == 2 then 0 else -1468553624281240915859000000000000
    | 14 => if f == 2 then 0 else -1771758126516850115969375000000000
    | 15 => if f == 2 then 0 else -1905085390871798212528250000000000
    | 16 => if f == 2 then 0 else -2032091083596584760030125000000000
    | 17 => if f == 2 then 0 else -2159096776321371307532062500000000
    | 18 => if f == 2 then 0 else -2286102469046157855033937500000000
    | _ => 0
  | 12 => match h with
    | 0 => if f == 2 then 0 else 4243388858769688968202375000000000
    | 1 => if f == 2 then 4040983798252684172830875000000000 else 4043219227367049594576937500000000
    | 2 => if f == 2 then 3838213781438022592813000000000000 else 3842572108926876323896937500000000
    | 3 => if f == 2 then 3635474003034020095502750000000000 else 3641485646466881108113562500000000
    | 4 => if f == 2 then 3433092401751521475390375000000000 else 3440033497634910587073187500000000
    | 5 => if f == 2 then 3231292645567184188747687500000000 else 3238329988944339024699000000000000
    | 6 => if f == 2 then 3030187798068062177166500000000000 else 3036532342212750988032500000000000
    | 7 => if f == 2 then 2829806104036928944490125000000000 else 2834838176548180384522875000000000
    | 8 => if f == 2 then 2630131794613674471507687500000000 else 2633476393005373906731250000000000
    | 9 => if f == 2 then 2431479593983399985127687500000000 else 2432689851088299105176625000000000
    | 10 => match f with | 0 => 2222301235561643684413500000000000 | 1 => 2232709171423578659273625000000000 | _ => 2232709171423578659273562500000000
    | 11 => 2017706549454795340249345214843750
    | 12 => match f with | 0 => 176498360012741077050312500000000 | 1 => 1085250491777761679423750000000000 | _ => 1085250491777761679423687500000000
    | 13 => if f == 2 then 0 else -905459548700823829939937500000000
    | 14 => if f == 2 then 0 else -1524150349857660793788812500000000
    | 15 => if f == 2 then 0 else -1864075767466400081912812500000000
    | 16 => if f == 2 then 0 else -2032091083596584760030125000000000
    | 17 => if f == 2 then 0 else -2159096776321371307532062500000000
    | 18 => if f == 2 then 0 else -2286102469046157855033937500000000
    | _ => 0
  | 13 => match h with
    | 0 => if f == 2 then 0 else 4615132459946019233506562500000000
    | 1 => if f == 2 then 4413690374033547529699625000000000 else 4415849590184514240125375000000000
    | 2 => if f == 2 then 4211454786707141015600250000000000 else 4216018396352581724637375000000000
    | 3 => if f == 2 then 4008805450158622759634937500000000 else 4015611065726254932902562500000000
    | 4 => if f == 2 then 3806117933713731920131437500000000 else 3814625728060257774339375000000000
    | 5 => if f == 2 then 3603700945958551625058250000000000 else 3613097047160145378508062500000000
    | 6 => if f == 2 then 3401762097909060991395750000000000 else 3411107221304096394550250000000000
    | 7 => if f == 2 then 3200405322407827181200687500000000 else 3208795774556249557564250000000000
    | 8 => if f == 2 then 2999661063821414594218687500000000 else 3006365685137084252475312500000000
    | 9 => if f == 2 then 2799531369743451687528500000000000 else 2804082541894208504710500000000000
    | 10 => if f == 2 then 2600367321793223049798750000000000 else 2602262795474362037861125000000000
    | 11 => match f with | 0 => 2391166940425680838793187500000000 | 1 => 2401247201242942559714812500000000 | _ => 2401247201242942559714750000000000
    | 12 => 2185848761909361618603457275390625
    | 13 => match f with | 0 => 243537653447587674350625000000000 | 1 => 1202841244722468117251000000000000 | _ => 1202841244722468117250937500000000
    | 14 => if f == 2 then 0 else -892860288584287830130125000000000
    | 15 => if f == 2 then 0 else -1552047323224628536838000000000000
    | 16 => if f == 2 then 0 else -1930982050230683387653312500000000
    | 17 => if f == 2 then 0 else -2146560945236032906268625000000000
    | 18 => if f == 2 then 0 else -2267615406846791466765250000000000
    | _ => 0
  | 14 => match h with
    | 0 => if f == 2 then 0 else 4985229218074528506928500000000000
    | 1 => if f == 2 then 4785119792219809458542312500000000 else 4786964664443817483174375000000000
    | 2 => if f == 2 then 4583939255310475399349562500000000 else 4588203438944331480716062500000000
    | 3 => if f == 2 then 4381954567150051615124375000000000 else 4388869549963106798805375000000000
    | 4 => if f == 2 then 4179525615976555550913000000000000 else 4188893278303323652311625000000000
    | 5 => if f == 2 then 3977002861263374674420375000000000 else 3988221009464236348715312500000000
    | 6 => if f == 2 then 3774665568194282273873000000000000 else 3786828479550097663238375000000000
    | 7 => if f == 2 then 3572690283625167295637437500000000 else 3584737369191842267015000000000000
    | 8 => if f == 2 then 3371153157687485366686937500000000 else 3382034379730996355467000000000000
    | 9 => if f == 2 then 3170067204268765229742312500000000 else 3178890642388209086002000000000000
    | 10 => if f == 2 then 2969436081374296706278625000000000 else 2975577470475569640132750000000000
    | 11 => if f == 2 then 2769640441004353962687312500000000 else 2772472129098845104859687500000000
    | 12 => match f with | 0 => 2560408307301523490566125000000000 | 1 => 2570044822792558817402750000000000 | _ => 2570044822792558817402687500000000
    | 13 => 2353990974363927896957569335937500
    | 14 => match f with | 0 => 331344204319202053755750000000000 | 1 => 1330815626385558446130625000000000 | _ => 1330815626385558446130562500000000
    | 15 => if f == 2 then 0 else -848311401641955242466812500000000
    | 16 => if f == 2 then 0 else -1530621245220748567368000000000000
    | 17 => if f == 2 then 0 else -1921745516530338436775000000000000
    | 18 => if f == 2 then 0 else -2143449891445899485578625000000000
    | _ => 0
  | 15 => match h with
    | 0 => if f == 2 then 0 else 5353434817674420408185937500000000
    | 1 => if f == 2 then 5154732396300573025153500000000000 else 5156092654657148630596812500000000
    | 2 => if f == 2 then 4954908470236304258771687500000000 else 4958394947052320175692875000000000
    | 3 => if f == 2 then 4754044519046558900066875000000000 else 4760254054474132642293500000000000
    | 4 => if f == 2 then 4552398796618353655526687500000000 else 4561570349004485787561687500000000
    | 5 => if f == 2 then 4350314167334196183159937500000000 else 4362235707876208193172375000000000
    | 6 => if f == 2 then 4148113161619029530987875000000000 else 4162140541644000541938750000000000
    | 7 => if f == 2 then 3946035339584509572325000000000000 else 3961185778190556102747000000000000
    | 8 => if f == 2 then 3744207441126048935994500000000000 else 3759301320510458427330312500000000
    | 9 => if f == 2 then 3542650499432268869676500000000000 else 3556472247368825199758937500000000
    | 10 => if f == 2 then 3341325658997776605486750000000000 else 3352773104460915205639687500000000
    | 11 => if f == 2 then 3140200861830786959635437500000000 else 3148408555096233924422312500000000
    | 12 => if f == 2 then 2939655250873348753423875000000000 else 2943754782757058164410437500000000
    | 13 => match f with | 0 => 2730317375031727909566812500000000 | 1 => 2739389672577605030176375000000000 | _ => 2739389672577605030176312500000000
    | 14 => match f with | 0 => 2522133186818494175311750000000000 | 1 => 2522133186818494175311812500000000 | _ => 2522133186818494175311750000000000
    | 15 => match f with | 0 => 418835450718660932349437500000000 | 1 => 1458632355812571024604500000000000 | _ => 1458632355812571024604437500000000
    | 16 => if f == 2 then 0 else -804247598502938809898000000000000
    | 17 => if f == 2 then 0 else -1510008820258582203282812500000000
    | 18 => if f == 2 then 0 else -1913864403305523738928250000000000
    | _ => 0
  | 16 => match h with
    | 0 => if f == 2 then 0 else 5719927406135067995137062500000000
    | 1 => if f == 2 then 5522412295761697844447187500000000 else 5523245540208972903989625000000000
    | 2 => if f == 2 then 5323949564647931260158062500000000 else 5326370890411811309148687500000000
    | 3 => if f == 2 then 5124426427378879369932875000000000 else 5129238078917762515366625000000000
    | 4 => if f == 2 then 4923935149930503254802750000000000 else 4931763253957001319998812500000000
    | 5 => if f == 2 then 4722737323336877166910187500000000 else 4733841016593165259748875000000000
    | 6 => if f == 2 then 4521165479476401392480437500000000 else 4535342245200397357580437500000000
    | 7 => if f == 2 then 4319513927801723833515000000000000 else 4336114056739308928520687500000000
    | 8 => if f == 2 then 4117974286644090216602312500000000 else 4135983884916348707105500000000000
    | 9 => if f == 2 then 3916605505478677432115125000000000 else 3934770655626372331694687500000000
    | 10 => if f == 2 then 3715342308516730135062875000000000 else 3732307267566751870757500000000000
    | 11 => if f == 2 then 3514044798911596515594437500000000 else 3528479846583274621587125000000000
    | 12 => if f == 2 then 3312576617948274762835500000000000 else 3323289987376042556559250000000000
    | 13 => if f == 2 then 3111233569986429130119312500000000 else 3116945153142019130326000000000000
    | 14 => match f with | 0 => 2901464631521788297156687500000000 | 1 => 2909976889744616741366062500000000 | _ => 2909976889744616741366000000000000
    | 15 => match f with | 0 => 2690275399273060453665875000000000 | 1 => 2690275399273060453665937500000000 | _ => 2690275399273060453665875000000000
    | 16 => match f with | 0 => 506451813328970349245125000000000 | 1 => 1586511643345008872229375000000000 | _ => 1586511643345008872229312500000000
    | 17 => if f == 2 then 0 else -759991308885690779941437500000000
    | 18 => if f == 2 then 0 else -1490370245015832262036250000000000
    | _ => 0
  | 17 => match h with
    | 0 => if f == 2 then 0 else 6085193728569244592982062500000000
    | 1 => if f == 2 then 5888472641618719495899312500000000 else 5888869889832273008694000000000000
    | 2 => if f == 2 then 5691117814171284799148562500000000 else 5692474683186473354743812500000000
    | 3 => if f == 2 then 5492895988256241975706437500000000 else 5495977039559176163906750000000000
    | 4 => if f == 2 then 5293730555578563615104187500000000 else 5299333123346982574748437500000000
    | 5 => if f == 2 then 5093742815760297519047812500000000 else 5102481592036877078061500000000000
    | 6 => if f == 2 then 4893205039589722718956875000000000 else 4905337452342418725834000000000000
    | 7 => if f == 2 then 4692437372188051865753375000000000 else 4707784375839092196862937500000000
    | 8 => if f == 2 then 4491700196656508361783000000000000 else 4509665596454876261439750000000000
    | 9 => if f == 2 then 4291132754474285323976625000000000 else 4310774090594238902006437500000000
    | 10 => if f == 2 then 4090722359327135759939000000000000 else 4110843906536066762073812500000000
    | 11 => if f == 2 then 3890303609588581747057375000000000 else 3909546727968134170924562500000000
    | 12 => if f == 2 then 3689595275182000655058500000000000 else 3706501822382086062420875000000000
    | 13 => if f == 2 then 3488265916479896277388937500000000 else 3501314785165766424108500000000000
    | 14 => if f == 2 then 3286361510190839502289250000000000 else 3293673205697997149353687500000000
    | 15 => match f with | 0 => 3074982623028634807176062500000000 | 1 => 3083549322569605395151875000000000 | _ => 3083549322569605395151875000000000
    | 16 => match f with | 0 => 2858417611727626732019937500000000 | 1 => 2858417611727626732020000000000000 | _ => 2858417611727626732019937500000000
    | 17 => match f with | 0 => 596426715356000543948687500000000 | 1 => 1715570200585807108758250000000000 | _ => 1715570200585807108758187500000000
    | 18 => if f == 2 then 0 else -712106497088872322588125000000000
    | _ => 0
  | 18 => match h with
    | 0 => if f == 2 then 0 else 6449795143366477535231125000000000
    | 1 => if f == 2 then 6253478142764186918130812500000000 else 6253603845031615223172750000000000
    | 2 => if f == 2 then 6056864929872889028584750000000000 else 6057398878494310994869562500000000
    | 3 => if f == 2 then 5859744428802942387103500000000000 else 5861172883953249972343500000000000
    | 4 => if f == 2 then 5661965843330500785237312500000000 else 5664914538637178497166875000000000
    | 5 => if f == 2 then 5463516570331571750253625000000000 else 5468606422898014017912437500000000
    | 6 => if f == 2 then 5264536543610399487090062500000000 else 5272221737277167993922937500000000
    | 7 => if f == 2 then 5065266248893600003554312500000000 else 5075719251838350362648750000000000
    | 8 => if f == 2 then 4865960894935869507067937500000000 else 4879035535910345643244312500000000
    | 9 => if f == 2 then 4666810031618823724742875000000000 else 4682073003845130019024000000000000
    | 10 => if f == 2 then 4467897926389356866275375000000000 else 4484681523876513002779312500000000
    | 11 => if f == 2 then 4269173616154289626391687500000000 else 4286630124056509229574062500000000
    | 12 => if f == 2 then 4070435603705752724330062500000000 else 4087563462926679676429437500000000
    | 13 => if f == 2 then 3871328024905413849071062500000000 else 3886934861320195077224312500000000
    | 14 => if f == 2 then 3671325003590053475173125000000000 else 3683903274365010407156812500000000
    | 15 => if f == 2 then 3470018637989469710448562500000000 else 3477174786873364089608750000000000
    | 16 => match f with | 0 => 3253687408444520078331750000000000 | 1 => 3264758760094853699013625000000000 | _ => 3264758760094853699013562500000000
    | 17 => match f with | 0 => 3026559824182193010374062500000000 | 1 => 3026559824182193010374125000000000 | _ => 3026559824182193010374062500000000
    | 18 => match f with | 0 => 709739311397004453342562500000000 | 1 => 1871778439699592074237750000000000 | _ => 1871778439699592074237750000000000
    | _ => 0
  | _ => 0
private def cert_7_20_1_2CoreUQ (a h f : Nat) : UQ := ⟨cert_7_20_1_2Num a h f, cert_7_20_1_2Den⟩

private def cert_7_20_1_2Params : CertParams :=
  ⟨⟨7, 20⟩, ⟨1, 2⟩, ⟨430312024907, 1000000000000⟩, ⟨1036663049062491402160131043759, 3458764513820540928000000000000⟩,
   ⟨13, 20⟩, ⟨7, 13⟩, ⟨569687975093, 300000000000⟩, ⟨569687975093, 1000000000000⟩,
   ⟨13, 40⟩, ⟨13, 40⟩, 18, 295147905179352825856000000000000⟩

private theorem cert_7_20_1_2_chk : checkCertUQ cert_7_20_1_2Params cert_7_20_1_2CoreUQ = true := by decide +kernel

/-- Global upper bound at (7/20, 1/2): global infinite-state upper bound and asymptotic UpperRate. -/
theorem cert_7_20_1_2_global :
    (∀ r w, Policy (7 / 20 : Rat) (1 / 2 : Rat) 0 0 0 r w → r ≤ (430312024907 / 1000000000000 : Rat) * w) ∧
    (∀ R W : Nat → Rat, (∀ n, Policy (7 / 20 : Rat) (1 / 2 : Rat) 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W (430312024907 / 1000000000000 : Rat)) := by
  have h := (cert_uq_sound cert_7_20_1_2Params cert_7_20_1_2CoreUQ (fun _ _ _ => rfl) cert_7_20_1_2_chk).2
  have hα : cert_7_20_1_2Params.α.toRat = (7 / 20 : Rat) := by decide +kernel
  have hγ : cert_7_20_1_2Params.γ.toRat = (1 / 2 : Rat) := by decide +kernel
  have hρ : cert_7_20_1_2Params.ρ.toRat = (430312024907 / 1000000000000 : Rat) := by decide +kernel
  rw [hα, hγ, hρ] at h
  exact h

private def cert_2_5_0_1Den : Nat := 295147905179352825856000000000000
private def cert_2_5_0_1Num (a h f : Nat) : Int :=
  match a with
  | 0 => match h with
    | 0 => 0
    | 1 => if f == 2 then 0 else -144418978544200837075950169489408
    | 2 => if f == 2 then 0 else -288837957088401674151900338978816
    | 3 => if f == 2 then 0 else -433256935632602511227850508468224
    | 4 => if f == 2 then 0 else -577675914176803348303800677957632
    | 5 => if f == 2 then 0 else -722094892721004185379750847447040
    | 6 => if f == 2 then 0 else -866513871265205022455701016936448
    | 7 => if f == 2 then 0 else -1010932849809405859531651186425856
    | 8 => if f == 2 then 0 else -1155351828353606696607601355915264
    | 9 => if f == 2 then 0 else -1299770806897807533683551525404672
    | 10 => if f == 2 then 0 else -1444189785442008370759501694894080
    | 11 => if f == 2 then 0 else -1588608763986209207835451864383488
    | 12 => if f == 2 then 0 else -1733027742530410044911402033872896
    | 13 => if f == 2 then 0 else -1877446721074610881987352203362304
    | 14 => if f == 2 then 0 else -2021865699618811719063302372851712
    | 15 => if f == 2 then 0 else -2166284678163012556139252542341120
    | 16 => if f == 2 then 0 else -2310703656707213393215202711830528
    | 17 => if f == 2 then 0 else -2455122635251414230291152881319936
    | 18 => if f == 2 then 0 else -2599541613795615067367103050809344
    | 19 => if f == 2 then 0 else -2743960592339815904443053220298752
    | 20 => if f == 2 then 0 else -2888379570884016741519003389788160
    | _ => 0
  | 1 => match h with
    | 0 => if f == 2 then 0 else 216628467813535413217187500000000
    | 1 => match f with | 0 => -42342554849255264652312500000000 | 1 => -42342554849255264652250000000000 | _ => -42342554849255264652312500000000
    | 2 => if f == 2 then 0 else -271542826928961426127375000000000
    | 3 => if f == 2 then 0 else -433256935632602511227812500000000
    | 4 => if f == 2 then 0 else -577675914176803348303750000000000
    | 5 => if f == 2 then 0 else -722094892721004185379750732421875
    | 6 => if f == 2 then 0 else -866513871265205022455700927734375
    | 7 => if f == 2 then 0 else -1010932849809405859531651123046875
    | 8 => if f == 2 then 0 else -1155351828353606696607601318359375
    | 9 => if f == 2 then 0 else -1299770806897807533683551513671875
    | 10 => if f == 2 then 0 else -1444189785442008370759437500000000
    | 11 => if f == 2 then 0 else -1588608763986209207835375000000000
    | 12 => if f == 2 then 0 else -1733027742530410044911312500000000
    | 13 => if f == 2 then 0 else -1877446721074610881987312500000000
    | 14 => if f == 2 then 0 else -2021865699618811719063250000000000
    | 15 => if f == 2 then 0 else -2166284678163012556139252441406250
    | 16 => if f == 2 then 0 else -2310703656707213393215202636718750
    | 17 => if f == 2 then 0 else -2455122635251414230291152832031250
    | 18 => if f == 2 then 0 else -2599541613795615067367103027343750
    | 19 => if f == 2 then 0 else -2743960592339815904443000000000000
    | 20 => if f == 2 then 0 else -2888379570884016741518937500000000
    | _ => 0
  | 2 => match h with
    | 0 => if f == 2 then 0 else 605085001807721430021187500000000
    | 1 => match f with | 0 => 301457853270303977560187500000000 | 1 => 301457853270303977560250000000000 | _ => 301457853270303977560187500000000
    | 2 => match f with | 0 => -28971663873499798476875000000000 | 1 => -28971663873499798476812500000000 | _ => -28971663873499798476875000000000
    | 3 => if f == 2 then 0 else -349743959726136975021687500000000
    | 4 => if f == 2 then 0 else -577675914176803348303750000000000
    | 5 => if f == 2 then 0 else -722094892721004185379750732421875
    | 6 => if f == 2 then 0 else -866513871265205022455700927734375
    | 7 => if f == 2 then 0 else -1010932849809405859531651123046875
    | 8 => if f == 2 then 0 else -1155351828353606696607601318359375
    | 9 => if f == 2 then 0 else -1299770806897807533683551513671875
    | 10 => if f == 2 then 0 else -1444189785442008370759437500000000
    | 11 => if f == 2 then 0 else -1588608763986209207835375000000000
    | 12 => if f == 2 then 0 else -1733027742530410044911312500000000
    | 13 => if f == 2 then 0 else -1877446721074610881987312500000000
    | 14 => if f == 2 then 0 else -2021865699618811719063250000000000
    | 15 => if f == 2 then 0 else -2166284678163012556139252441406250
    | 16 => if f == 2 then 0 else -2310703656707213393215202636718750
    | 17 => if f == 2 then 0 else -2455122635251414230291152832031250
    | 18 => if f == 2 then 0 else -2599541613795615067367103027343750
    | 19 => if f == 2 then 0 else -2743960592339815904443000000000000
    | 20 => if f == 2 then 0 else -2888379570884016741518937500000000
    | _ => 0
  | 3 => match h with
    | 0 => if f == 2 then 0 else 1060525724613847608712500000000000
    | 1 => match f with | 0 => 756030712723407209623062500000000 | 1 => 756030712723407209623125000000000 | _ => 756030712723407209623062500000000
    | 2 => match f with | 0 => 452186779905455966340187500000000 | 1 => 452186779905455966340250000000000 | _ => 452186779905455966340187500000000
    | 3 => match f with | 0 => -7846028050137415098750000000000 | 1 => -7846028050137415098687500000000 | _ => -7846028050137415098750000000000
    | 4 => if f == 2 then 0 else -415020517777300995244812500000000
    | 5 => if f == 2 then 0 else -706290543950746995294125000000000
    | 6 => if f == 2 then 0 else -866513871265205022455700927734375
    | 7 => if f == 2 then 0 else -1010932849809405859531651123046875
    | 8 => if f == 2 then 0 else -1155351828353606696607601318359375
    | 9 => if f == 2 then 0 else -1299770806897807533683551513671875
    | 10 => if f == 2 then 0 else -1444189785442008370759437500000000
    | 11 => if f == 2 then 0 else -1588608763986209207835375000000000
    | 12 => if f == 2 then 0 else -1733027742530410044911312500000000
    | 13 => if f == 2 then 0 else -1877446721074610881987312500000000
    | 14 => if f == 2 then 0 else -2021865699618811719063250000000000
    | 15 => if f == 2 then 0 else -2166284678163012556139252441406250
    | 16 => if f == 2 then 0 else -2310703656707213393215202636718750
    | 17 => if f == 2 then 0 else -2455122635251414230291152832031250
    | 18 => if f == 2 then 0 else -2599541613795615067367103027343750
    | 19 => if f == 2 then 0 else -2743960592339815904443000000000000
    | 20 => if f == 2 then 0 else -2888379570884016741518937500000000
    | _ => 0
  | 4 => match h with
    | 0 => if f == 2 then 0 else 1517268242449508207346375000000000
    | 1 => match f with | 0 => 1211796611950334074547125000000000 | 1 => 1211796611950334074547187500000000 | _ => 1211796611950334074547125000000000
    | 2 => match f with | 0 => 907004812056781938023000000000000 | 1 => 907004812056781938023062500000000 | _ => 907004812056781938023000000000000
    | 3 => match f with | 0 => 602915706540607955120250000000000 | 1 => 602915706540607955120312500000000 | _ => 602915706540607955120250000000000
    | 4 => match f with | 0 => 21884521482868004829000000000000 | 1 => 21884521482868004829062500000000 | _ => 21884521482868004829000000000000
    | 5 => if f == 2 then 0 else -465955552979059954551937500000000
    | 6 => if f == 2 then 0 else -812159290400159977676875000000000
    | 7 => if f == 2 then 0 else -1010932849809405859531651123046875
    | 8 => if f == 2 then 0 else -1155351828353606696607601318359375
    | 9 => if f == 2 then 0 else -1299770806897807533683551513671875
    | 10 => if f == 2 then 0 else -1444189785442008370759437500000000
    | 11 => if f == 2 then 0 else -1588608763986209207835375000000000
    | 12 => if f == 2 then 0 else -1733027742530410044911312500000000
    | 13 => if f == 2 then 0 else -1877446721074610881987312500000000
    | 14 => if f == 2 then 0 else -2021865699618811719063250000000000
    | 15 => if f == 2 then 0 else -2166284678163012556139252441406250
    | 16 => if f == 2 then 0 else -2310703656707213393215202636718750
    | 17 => if f == 2 then 0 else -2455122635251414230291152832031250
    | 18 => if f == 2 then 0 else -2599541613795615067367103027343750
    | 19 => if f == 2 then 0 else -2743960592339815904443000000000000
    | 20 => if f == 2 then 0 else -2888379570884016741518937500000000
    | _ => 0
  | 5 => match h with
    | 0 => if f == 2 then 0 else 1975475688198269406545062500000000
    | 1 => match f with | 0 => 1668984311790662279333000000000000 | 1 => 1668984311790662279333062500000000 | _ => 1668984311790662279333000000000000
    | 2 => match f with | 0 => 1363138470331042912376937500000000 | 1 => 1363138470331042912377000000000000 | _ => 1363138470331042912376937500000000
    | 3 => match f with | 0 => 1058012344030823403643812500000000 | 1 => 1058012344030823403643875000000000 | _ => 1058012344030823403643812500000000
    | 4 => 753644633175759943900249267578125
    | 5 => match f with | 0 => 53350053152590080135250000000000 | 1 => 53350053152590080135312500000000 | _ => 53350053152590080135250000000000
    | 6 => if f == 2 then 0 else -513998951286291154894875000000000
    | 7 => if f == 2 then 0 else -915618339437466494256062500000000
    | 8 => if f == 2 then 0 else -1155351828353606696607601318359375
    | 9 => if f == 2 then 0 else -1299770806897807533683551513671875
    | 10 => if f == 2 then 0 else -1444189785442008370759437500000000
    | 11 => if f == 2 then 0 else -1588608763986209207835375000000000
    | 12 => if f == 2 then 0 else -1733027742530410044911312500000000
    | 13 => if f == 2 then 0 else -1877446721074610881987312500000000
    | 14 => if f == 2 then 0 else -2021865699618811719063250000000000
    | 15 => if f == 2 then 0 else -2166284678163012556139252441406250
    | 16 => if f == 2 then 0 else -2310703656707213393215202636718750
    | 17 => if f == 2 then 0 else -2455122635251414230291152832031250
    | 18 => if f == 2 then 0 else -2599541613795615067367103027343750
    | 19 => if f == 2 then 0 else -2743960592339815904443000000000000
    | 20 => if f == 2 then 0 else -2888379570884016741518937500000000
    | _ => 0
  | 6 => match h with
    | 0 => if f == 2 then 0 else 2435212752809680097362937500000000
    | 1 => match f with | 0 => 2127753073980091329766812500000000 | 1 => 2127753073980091329766875000000000 | _ => 2127753073980091329766812500000000
    | 2 => match f with | 0 => 1820827659781372175476375000000000 | 1 => 1820827659781372175476437500000000 | _ => 1820827659781372175476375000000000
    | 3 => match f with | 0 => 1514563910313418593259062500000000 | 1 => 1514563910313418593259125000000000 | _ => 1514563910313418593259062500000000
    | 4 => match f with | 0 => 1209059569776265789352250000000000 | 1 => 1209059569776265789352312500000000 | _ => 1209059569776265789352250000000000
    | 5 => 904373559810911932680299072265625
    | 6 => match f with | 0 => 88430130940471854146812500000000 | 1 => 88430130940471854146875000000000 | _ => 88430130940471854146812500000000
    | 7 => if f == 2 then 0 else -556018106063256190728937500000000
    | 8 => if f == 2 then 0 else -1014057185532884540411250000000000
    | 9 => if f == 2 then 0 else -1299770806897807533683551513671875
    | 10 => if f == 2 then 0 else -1444189785442008370759437500000000
    | 11 => if f == 2 then 0 else -1588608763986209207835375000000000
    | 12 => if f == 2 then 0 else -1733027742530410044911312500000000
    | 13 => if f == 2 then 0 else -1877446721074610881987312500000000
    | 14 => if f == 2 then 0 else -2021865699618811719063250000000000
    | 15 => if f == 2 then 0 else -2166284678163012556139252441406250
    | 16 => if f == 2 then 0 else -2310703656707213393215202636718750
    | 17 => if f == 2 then 0 else -2455122635251414230291152832031250
    | 18 => if f == 2 then 0 else -2599541613795615067367103027343750
    | 19 => if f == 2 then 0 else -2743960592339815904443000000000000
    | 20 => if f == 2 then 0 else -2888379570884016741518937500000000
    | _ => 0
  | 7 => match h with
    | 0 => if f == 2 then 0 else 2896402271054063248756875000000000
    | 1 => match f with | 0 => 2588141195278170061202187500000000 | 1 => 2588141195278170061202250000000000 | _ => 2588141195278170061202187500000000
    | 2 => match f with | 0 => 2280223283983302548802062500000000 | 1 => 2280223283983302548802125000000000 | _ => 2280223283983302548802062500000000
    | 3 => match f with | 0 => 1972820421119147799119062500000000 | 1 => 1972820421119147799119125000000000 | _ => 1972820421119147799119062500000000
    | 4 => match f with | 0 => 1666088584724296574360062500000000 | 1 => 1666088584724296574360125000000000 | _ => 1666088584724296574360062500000000
    | 5 => match f with | 0 => 1360154357457728579199437500000000 | 1 => 1360154357457728579199500000000000 | _ => 1360154357457728579199437500000000
    | 6 => 1055102486446063921460348876953125
    | 7 => match f with | 0 => 131040513141186333794437500000000 | 1 => 131040513141186333794500000000000 | _ => 131040513141186333794437500000000
    | 8 => if f == 2 then 0 else -585486753485500050502937500000000
    | 9 => if f == 2 then 0 else -1094679197144907917662250000000000
    | 10 => if f == 2 then 0 else -1419662857593807185690062500000000
    | 11 => if f == 2 then 0 else -1588608763986209207835375000000000
    | 12 => if f == 2 then 0 else -1733027742530410044911312500000000
    | 13 => if f == 2 then 0 else -1877446721074610881987312500000000
    | 14 => if f == 2 then 0 else -2021865699618811719063250000000000
    | 15 => if f == 2 then 0 else -2166284678163012556139252441406250
    | 16 => if f == 2 then 0 else -2310703656707213393215202636718750
    | 17 => if f == 2 then 0 else -2455122635251414230291152832031250
    | 18 => if f == 2 then 0 else -2599541613795615067367103027343750
    | 19 => if f == 2 then 0 else -2743960592339815904443000000000000
    | 20 => if f == 2 then 0 else -2888379570884016741518937500000000
    | _ => 0
  | 8 => match h with
    | 0 => if f == 2 then 0 else 3358793884717903030088687500000000
    | 1 => match f with | 0 => 3050018062220471329802125000000000 | 1 => 3050018062220471329802187500000000 | _ => 3050018062220471329802125000000000
    | 2 => match f with | 0 => 2741327578279534673326250000000000 | 1 => 2741327578279534673326312500000000 | _ => 2741327578279534673326250000000000
    | 3 => match f with | 0 => 2432918175711424636257312500000000 | 1 => 2432918175711424636257375000000000 | _ => 2432918175711424636257312500000000
    | 4 => match f with | 0 => 2124989925624148567100812500000000 | 1 => 2124989925624148567100875000000000 | _ => 2124989925624148567100812500000000
    | 5 => match f with | 0 => 1817732163975225565807875000000000 | 1 => 1817732163975225565807937500000000 | _ => 1817732163975225565807875000000000
    | 6 => match f with | 0 => 1511306734377962513659000000000000 | 1 => 1511306734377962513659062500000000 | _ => 1511306734377962513659000000000000
    | 7 => 1205831413081215910240398681640625
    | 8 => match f with | 0 => 178301912003611750235875000000000 | 1 => 178301912003611750235937500000000 | _ => 178301912003611750235875000000000
    | 9 => if f == 2 then 0 else -607203706471559015620625000000000
    | 10 => if f == 2 then 0 else -1166243998005204152472187500000000
    | 11 => if f == 2 then 0 else -1530896690329007736938500000000000
    | 12 => if f == 2 then 0 else -1733027742530410044911312500000000
    | 13 => if f == 2 then 0 else -1877446721074610881987312500000000
    | 14 => if f == 2 then 0 else -2021865699618811719063250000000000
    | 15 => if f == 2 then 0 else -2166284678163012556139252441406250
    | 16 => if f == 2 then 0 else -2310703656707213393215202636718750
    | 17 => if f == 2 then 0 else -2455122635251414230291152832031250
    | 18 => if f == 2 then 0 else -2599541613795615067367103027343750
    | 19 => if f == 2 then 0 else -2743960592339815904443000000000000
    | 20 => if f == 2 then 0 else -2888379570884016741518937500000000
    | _ => 0
  | 9 => match h with
    | 0 => if f == 2 then 0 else 3821957618464050580518312500000000
    | 1 => match f with | 0 => 3513053788131876314515687500000000 | 1 => 3513053788131876314515750000000000 | _ => 3513053788131876314515687500000000
    | 2 => match f with | 0 => 3203941682131699728929437500000000 | 1 => 3203941682131699728929500000000000 | _ => 3203941682131699728929437500000000
    | 3 => match f with | 0 => 2894810550842338739991875000000000 | 1 => 2894810550842338739991937500000000 | _ => 2894810550842338739991875000000000
    | 4 => match f with | 0 => 2585876568097533069040000000000000 | 1 => 2585876568097533069040062500000000 | _ => 2585876568097533069040000000000000
    | 5 => match f with | 0 => 2277370308371120144030937500000000 | 1 => 2277370308371120144031000000000000 | _ => 2277370308371120144030937500000000
    | 6 => match f with | 0 => 1969519716323082418786687500000000 | 1 => 1969519716323082418786750000000000 | _ => 1969519716323082418786687500000000
    | 7 => match f with | 0 => 1662529686345710105731812500000000 | 1 => 1662529686345710105731875000000000 | _ => 1662529686345710105731812500000000
    | 8 => 1356560339716367899020448486328125
    | 9 => match f with | 0 => 231356730828908689656500000000000 | 1 => 231356730828908689656562500000000 | _ => 231356730828908689656500000000000
    | 10 => if f == 2 then 0 else -619264959519498775772937500000000
    | 11 => if f == 2 then 0 else -1227700112026904274979437500000000
    | 12 => if f == 2 then 0 else -1635256288985885705415187500000000
    | 13 => if f == 2 then 0 else -1877446721074610881987312500000000
    | 14 => if f == 2 then 0 else -2021865699618811719063250000000000
    | 15 => if f == 2 then 0 else -2166284678163012556139252441406250
    | 16 => if f == 2 then 0 else -2310703656707213393215202636718750
    | 17 => if f == 2 then 0 else -2455122635251414230291152832031250
    | 18 => if f == 2 then 0 else -2599541613795615067367103027343750
    | 19 => if f == 2 then 0 else -2743960592339815904443000000000000
    | 20 => if f == 2 then 0 else -2888379570884016741518937500000000
    | _ => 0
  | 10 => match h with
    | 0 => if f == 2 then 0 else 4285313363962311979522000000000000
    | 1 => match f with | 0 => 3976721947132141192894875000000000 | 1 => 3976721947132141192894937500000000 | _ => 3976721947132141192894875000000000
    | 2 => match f with | 0 => 3667638379065741212335500000000000 | 1 => 3667638379065741212335562500000000 | _ => 3667638379065741212335500000000000
    | 3 => match f with | 0 => 3358211524959547246419437500000000 | 1 => 3358211524959547246419500000000000 | _ => 3358211524959547246419437500000000
    | 4 => match f with | 0 => 3048635957687152456553312500000000 | 1 => 3048635957687152456553375000000000 | _ => 3048635957687152456553312500000000
    | 5 => match f with | 0 => 2739146196443176731897062500000000 | 1 => 2739146196443176731897125000000000 | _ => 2739146196443176731897062500000000
    | 6 => match f with | 0 => 2430004761289140888368812500000000 | 1 => 2430004761289140888368875000000000 | _ => 2430004761289140888368812500000000
    | 7 => match f with | 0 => 2121483706289723415798687500000000 | 1 => 2121483706289723415798750000000000 | _ => 2121483706289723415798687500000000
    | 8 => match f with | 0 => 1813840345709461989693625000000000 | 1 => 1813840345709461989693687500000000 | _ => 1813840345709461989693625000000000
    | 9 => match f with | 0 => 1507289266351519887800562500000000 | 1 => 1507289266351519887800625000000000 | _ => 1507289266351519887800562500000000
    | 10 => match f with | 0 => 293387769241609473036687500000000 | 1 => 293387769241609473036750000000000 | _ => 293387769241609473036687500000000
    | 11 => if f == 2 then 0 else -616365846588432129326000000000000
    | 12 => if f == 2 then 0 else -1271970640852797940557125000000000
    | 13 => if f == 2 then 0 else -1723887175820648835791125000000000
    | 14 => if f == 2 then 0 else -2012534536247346501229562500000000
    | 15 => if f == 2 then 0 else -2166284678163012556139252441406250
    | 16 => if f == 2 then 0 else -2310703656707213393215202636718750
    | 17 => if f == 2 then 0 else -2455122635251414230291152832031250
    | 18 => if f == 2 then 0 else -2599541613795615067367103027343750
    | 19 => if f == 2 then 0 else -2743960592339815904443000000000000
    | 20 => if f == 2 then 0 else -2888379570884016741518937500000000
    | _ => 0
  | 11 => match h with
    | 0 => if f == 2 then 0 else 4748200489207568159462500000000000
    | 1 => match f with | 0 => 4440347299231741163733625000000000 | 1 => 4440347299231741163733687500000000 | _ => 4440347299231741163733625000000000
    | 2 => match f with | 0 => 4131778660225032161209312500000000 | 1 => 4131778660225032161209375000000000 | _ => 4131778660225032161209312500000000
    | 3 => match f with | 0 => 3822574875868139431218437500000000 | 1 => 3822574875868139431218500000000000 | _ => 3822574875868139431218437500000000
    | 4 => match f with | 0 => 3512870599553116043537375000000000 | 1 => 3512870599553116043537437500000000 | _ => 3512870599553116043537375000000000
    | 5 => match f with | 0 => 3202858349174230497189250000000000 | 1 => 3202858349174230497189312500000000 | _ => 3202858349174230497189250000000000
    | 6 => match f with | 0 => 2892786343788267097223750000000000 | 1 => 2892786343788267097223812500000000 | _ => 2892786343788267097223750000000000
    | 7 => match f with | 0 => 2582948747160115554956062500000000 | 1 => 2582948747160115554956125000000000 | _ => 2582948747160115554956062500000000
    | 8 => match f with | 0 => 2273666964746375142532937500000000 | 1 => 2273666964746375142533000000000000 | _ => 2273666964746375142532937500000000
    | 9 => match f with | 0 => 1965261811307232901309000000000000 | 1 => 1965261811307232901309062500000000 | _ => 1965261811307232901309000000000000
    | 10 => match f with | 0 => 1658018192986671876580625000000000 | 1 => 1658018192986671876580687500000000 | _ => 1658018192986671876580625000000000
    | 11 => match f with | 0 => 367041344808116587520562500000000 | 1 => 367041344808116587520625000000000 | _ => 367041344808116587520562500000000
    | 12 => if f == 2 then 0 else -594095838401021597706250000000000
    | 13 => if f == 2 then 0 else -1290916135180602337633562500000000
    | 14 => if f == 2 then 0 else -1781909323373847418865125000000000
    | 15 => if f == 2 then 0 else -2111647702292578636399187500000000
    | 16 => if f == 2 then 0 else -2310703656707213393215202636718750
    | 17 => if f == 2 then 0 else -2455122635251414230291152832031250
    | 18 => if f == 2 then 0 else -2599541613795615067367103027343750
    | 19 => if f == 2 then 0 else -2743960592339815904443000000000000
    | 20 => if f == 2 then 0 else -2888379570884016741518937500000000
    | _ => 0
  | 12 => match h with
    | 0 => if f == 2 then 0 else 5209980274171308653055625000000000
    | 1 => match f with | 0 => 4903200257741804667519875000000000 | 1 => 4903200257741804667519937500000000 | _ => 4903200257741804667519875000000000
    | 2 => match f with | 0 => 4595584336760371256195312500000000 | 1 => 4595584336760371256195375000000000 | _ => 4595584336760371256195312500000000
    | 3 => match f with | 0 => 4287131290340674512739750000000000 | 1 => 4287131290340674512739812500000000 | _ => 4287131290340674512739750000000000
    | 4 => match f with | 0 => 3977888975121444363059312500000000 | 1 => 3977888975121444363059375000000000 | _ => 3977888975121444363059312500000000
    | 5 => match f with | 0 => 3667966357253175597137312500000000 | 1 => 3667966357253175597137375000000000 | _ => 3667966357253175597137312500000000
    | 6 => match f with | 0 => 3357542738730494410625000000000000 | 1 => 3357542738730494410625062500000000 | _ => 3357542738730494410625000000000000
    | 7 => match f with | 0 => 3046871420780726173590437500000000 | 1 => 3046871420780726173590500000000000 | _ => 3046871420780726173590437500000000
    | 8 => match f with | 0 => 2736274694905088504368625000000000 | 1 => 2736274694905088504368687500000000 | _ => 2736274694905088504368625000000000
    | 9 => match f with | 0 => 2426127238788074438401375000000000 | 1 => 2426127238788074438401437500000000 | _ => 2426127238788074438401375000000000
    | 10 => match f with | 0 => 2116826037129754204912375000000000 | 1 => 2116826037129754204912437500000000 | _ => 2116826037129754204912375000000000
    | 11 => match f with | 0 => 1808747119621823865360687500000000 | 1 => 1808747119621823865360750000000000 | _ => 1808747119621823865360687500000000
    | 12 => match f with | 0 => 451134606768349512184500000000000 | 1 => 451134606768349512184562500000000 | _ => 451134606768349512184500000000000
    | 13 => if f == 2 then 0 else -554426352890734715786437500000000
    | 14 => if f == 2 then 0 else -1287301754995750592564125000000000
    | 15 => if f == 2 then 0 else -1813063770670626501175312500000000
    | 16 => if f == 2 then 0 else -2183034139987965160364500000000000
    | 17 => if f == 2 then 0 else -2435942632154496170699687500000000
    | 18 => if f == 2 then 0 else -2599541613795615067367103027343750
    | 19 => if f == 2 then 0 else -2743960592339815904443000000000000
    | 20 => if f == 2 then 0 else -2861152106917800926181687500000000
    | _ => 0
  | 13 => match h with
    | 0 => if f == 2 then 0 else 5670150298815564631358937500000000
    | 1 => match f with | 0 => 5364624139213954784506500000000000 | 1 => 5364624139213954784506562500000000 | _ => 5364624139213954784506500000000000
    | 2 => match f with | 0 => 5058263906389916371378375000000000 | 1 => 5058263906389916371378437500000000 | _ => 5058263906389916371378375000000000
    | 3 => match f with | 0 => 4750994763169519737260125000000000 | 1 => 4750994763169519737260187500000000 | _ => 4750994763169519737260125000000000
    | 4 => match f with | 0 => 4442772901923847511942125000000000 | 1 => 4442772901923847511942187500000000 | _ => 4442772901923847511942125000000000
    | 5 => match f with | 0 => 4133601785037197376905500000000000 | 1 => 4133601785037197376905562500000000 | _ => 4133601785037197376905500000000000
    | 6 => match f with | 0 => 3823549715655146766176562500000000 | 1 => 3823549715655146766176625000000000 | _ => 3823549715655146766176562500000000
    | 7 => match f with | 0 => 3512766509594182677422875000000000 | 1 => 3512766509594182677422937500000000 | _ => 3512766509594182677422875000000000
    | 8 => match f with | 0 => 3201495879080609603319250000000000 | 1 => 3201495879080609603319312500000000 | _ => 3201495879080609603319250000000000
    | 9 => match f with | 0 => 2890079041275554788634562500000000 | 1 => 2890079041275554788634625000000000 | _ => 2890079041275554788634562500000000
    | 10 => match f with | 0 => 2578944413391649714239687500000000 | 1 => 2578944413391649714239750000000000 | _ => 2578944413391649714239687500000000
    | 11 => match f with | 0 => 2268578614729819569701375000000000 | 1 => 2268578614729819569701437500000000 | _ => 2268578614729819569701375000000000
    | 12 => match f with | 0 => 1959476046256975854140687500000000 | 1 => 1959476046256975854140750000000000 | _ => 1959476046256975854140687500000000
    | 13 => match f with | 0 => 544886750266789099379875000000000 | 1 => 544886750266789099379937500000000 | _ => 544886750266789099379875000000000
    | 14 => if f == 2 then 0 else -498658731483436729647500000000000
    | 15 => if f == 2 then 0 else -1258108216694618512391625000000000
    | 16 => if f == 2 then 0 else -1803671401738168644861812500000000
    | 17 => if f == 2 then 0 else -2190544159692817825698687500000000
    | 18 => if f == 2 then 0 else -2461267624576638147711750000000000
    | 19 => if f == 2 then 0 else -2648140471445315532750437500000000
    | 20 => if f == 2 then 0 else -2775406256915047936242250000000000
    | _ => 0
  | 14 => match h with
    | 0 => if f == 2 then 0 else 6128439538217979401637437500000000
    | 1 => match f with | 0 => 5824164488450012404198437500000000 | 1 => 5824164488450012404198500000000000 | _ => 5824164488450012404198437500000000
    | 2 => 5519167621220511322555625000000000
    | 3 => match f with | 0 => 5213327555038028075236937500000000 | 1 => 5213327555038028075237000000000000 | _ => 5213327555038028075236937500000000
    | 4 => match f with | 0 => 4906529577253822714496750000000000 | 1 => 4906529577253822714496812500000000 | _ => 4906529577253822714496750000000000
    | 5 => match f with | 0 => 4598679889110273292998625000000000 | 1 => 4598679889110273292998687500000000 | _ => 4598679889110273292998625000000000
    | 6 => match f with | 0 => 4289724524746592899306875000000000 | 1 => 4289724524746592899306937500000000 | _ => 4289724524746592899306875000000000
    | 7 => match f with | 0 => 3979672455364542288578000000000000 | 1 => 3979672455364542288578062500000000 | _ => 3979672455364542288578000000000000
    | 8 => match f with | 0 => 3668621135788191825346062500000000 | 1 => 3668621135788191825346125000000000 | _ => 3668621135788191825346062500000000
    | 9 => match f with | 0 => 3356780983101412400226562500000000 | 1 => 3356780983101412400226625000000000 | _ => 3356780983101412400226562500000000
    | 10 => match f with | 0 => 3044493111384394931046937500000000 | 1 => 3044493111384394931047000000000000 | _ => 3044493111384394931046937500000000
    | 11 => match f with | 0 => 2732232467439085143042187500000000 | 1 => 2732232467439085143042250000000000 | _ => 2732232467439085143042187500000000
    | 12 => match f with | 0 => 2420587105071113278492687500000000 | 1 => 2420587105071113278492750000000000 | _ => 2420587105071113278492687500000000
    | 13 => match f with | 0 => 2110204972892127842920750000000000 | 1 => 2110204972892127842920812500000000 | _ => 2110204972892127842920750000000000
    | 14 => match f with | 0 => 640515496333335944468500000000000 | 1 => 640515496333335944468562500000000 | _ => 640515496333335944468500000000000
    | 15 => if f == 2 then 0 else -439763439129293313686437500000000
    | 16 => if f == 2 then 0 else -1223362264806194873606625000000000
    | 17 => if f == 2 then 0 else -1784458962367087342679312500000000
    | 18 => if f == 2 then 0 else -2180958354273622070153937500000000
    | 19 => if f == 2 then 0 else -2457241793240716927512937500000000
    | 20 => if f == 2 then 0 else -2646903538789601455733937500000000
    | _ => 0
  | 15 => match h with
    | 0 => if f == 2 then 0 else 6584852112869929897795750000000000
    | 1 => match f with | 0 => 6281659789294264026662562500000000 | 1 => 6281659789294264026662625000000000 | _ => 6281659789294264026662562500000000
    | 2 => match f with | 0 => 5977927720494236193533437500000000 | 1 => 5977927720494236193533500000000000 | _ => 5977927720494236193533437500000000
    | 3 => match f with | 0 => 5673524521714336116346937500000000 | 1 => 5673524521714336116347000000000000 | _ => 5673524521714336116346937500000000
    | 4 => match f with | 0 => 5368304109469146846743750000000000 | 1 => 5368304109469146846743812500000000 | _ => 5368304109469146846743750000000000
    | 5 => match f with | 0 => 5062112935655793883536000000000000 | 1 => 5062112935655793883536062500000000 | _ => 5062112935655793883536000000000000
    | 6 => 4754802628819668815400062500000000
    | 7 => 4446249434729067983425750000000000
    | 8 => match f with | 0 => 4136381364818360963025062500000000 | 1 => 4136381364818360963025125000000000 | _ => 4136381364818360963025062500000000
    | 9 => match f with | 0 => 3825212790676938603995687500000000 | 1 => 3825212790676938603995750000000000 | _ => 3825212790676938603995687500000000
    | 10 => match f with | 0 => 3512884077302359613053750000000000 | 1 => 3512884077302359613053812500000000 | _ => 3512884077302359613053750000000000
    | 11 => match f with | 0 => 3199700510991042939866250000000000 | 1 => 3199700510991042939866312500000000 | _ => 3199700510991042939866250000000000
    | 12 => match f with | 0 => 2886160303339591431850312500000000 | 1 => 2886160303339591431850375000000000 | _ => 2886160303339591431850312500000000
    | 13 => match f with | 0 => 2572956497996190549338312500000000 | 1 => 2572956497996190549338375000000000 | _ => 2572956497996190549338312500000000
    | 14 => 2260933899527279831700747558593750
    | 15 => match f with | 0 => 735634799386059026193750000000000 | 1 => 735634799386059026193812500000000 | _ => 735634799386059026193750000000000
    | 16 => if f == 2 then 0 else -381717218464856169997687500000000
    | 17 => if f == 2 then 0 else -1189709874507285251467562500000000
    | 18 => if f == 2 then 0 else -1766533195822979784115562500000000
    | 19 => if f == 2 then 0 else -2172749174917390135181562500000000
    | 20 => if f == 2 then 0 else -2454439603798139245973375000000000
    | _ => 0
  | 16 => match h with
    | 0 => if f == 2 then 0 else 7039640598233428704495312500000000
    | 1 => match f with | 0 => 6737257892494305776356062500000000 | 1 => 6737257892494305776356125000000000 | _ => 6737257892494305776356062500000000
    | 2 => match f with | 0 => 6434532518664086309312875000000000 | 1 => 6434532518664086309312937500000000 | _ => 6434532518664086309312875000000000
    | 3 => match f with | 0 => 6131355140082120020751625000000000 | 1 => 6131355140082120020751687500000000 | _ => 6131355140082120020751625000000000
    | 4 => match f with | 0 => 5827590870189176291555250000000000 | 1 => 5827590870189176291555312500000000 | _ => 5827590870189176291555250000000000
    | 5 => match f with | 0 => 5523078395909981485739875000000000 | 1 => 5523078395909981485739937500000000 | _ => 5523078395909981485739875000000000
    | 6 => match f with | 0 => 5217632419955570063361437500000000 | 1 => 5217632419955570063361500000000000 | _ => 5217632419955570063361437500000000
    | 7 => match f with | 0 => 4911051539595128514026562500000000 | 1 => 4911051539595128514026625000000000 | _ => 4911051539595128514026562500000000
    | 8 => match f with | 0 => 4603134226030494501568812500000000 | 1 => 4603134226030494501568875000000000 | _ => 4603134226030494501568812500000000
    | 9 => 4293705860738807090408437500000000
    | 10 => match f with | 0 => 3982659426769334622834687500000000 | 1 => 3982659426769334622834750000000000 | _ => 3982659426769334622834687500000000
    | 11 => match f with | 0 => 3670010822468220201889937500000000 | 1 => 3670010822468220201890000000000000 | _ => 3670010822468220201889937500000000
    | 12 => match f with | 0 => 3355966011354692755618000000000000 | 1 => 3355966011354692755618062500000000 | _ => 3355966011354692755618000000000000
    | 13 => match f with | 0 => 3040990395699556625794562500000000 | 1 => 3040990395699556625794625000000000 | _ => 3040990395699556625794562500000000
    | 14 => match f with | 0 => 2725860285242985904493375000000000 | 1 => 2725860285242985904493437500000000 | _ => 2725860285242985904493375000000000
    | 15 => 2411662826162431820480797363281250
    | 16 => match f with | 0 => 830271765598787452207000000000000 | 1 => 830271765598787452207062500000000 | _ => 830271765598787452207000000000000
    | 17 => if f == 2 then 0 else -324474892533743452495687500000000
    | 18 => if f == 2 then 0 else -1157209227181364257516750000000000
    | 19 => if f == 2 then 0 else -1750213531596266468993937500000000
    | 20 => if f == 2 then 0 else -2166469056802714708837375000000000
    | _ => 0
  | 17 => match h with
    | 0 => if f == 2 then 0 else 7493214656842113096703937500000000
    | 1 => match f with | 0 => 7191345953239634976920562500000000 | 1 => 7191345953239634976920625000000000 | _ => 7191345953239634976920562500000000
    | 2 => match f with | 0 => 6889298586537035742154437500000000 | 1 => 6889298586537035742154500000000000 | _ => 6889298586537035742154437500000000
    | 3 => match f with | 0 => 6587001544921535614545937500000000 | 1 => 6587001544921535614546000000000000 | _ => 6587001544921535614545937500000000
    | 4 => match f with | 0 => 6284359581607968500278000000000000 | 1 => 6284359581607968500278062500000000 | _ => 6284359581607968500278000000000000
    | 5 => match f with | 0 => 5981247359841598619307250000000000 | 1 => 5981247359841598619307312500000000 | _ => 5981247359841598619307250000000000
    | 6 => match f with | 0 => 5677503740496232387363437500000000 | 1 => 5677503740496232387363500000000000 | _ => 5677503740496232387363437500000000
    | 7 => match f with | 0 => 5372927509942079532712937500000000 | 1 => 5372927509942079532713000000000000 | _ => 5372927509942079532712937500000000
    | 8 => match f with | 0 => 5067276773968025618309375000000000 | 1 => 5067276773968025618309437500000000 | _ => 5067276773968025618309375000000000
    | 9 => match f with | 0 => 4760275511693015791768875000000000 | 1 => 4760275511693015791768937500000000 | _ => 4760275511693015791768875000000000
    | 10 => match f with | 0 => 4451632333221006254251687500000000 | 1 => 4451632333221006254251750000000000 | _ => 4451632333221006254251687500000000
    | 11 => match f with | 0 => 4141078039138511371297625000000000 | 1 => 4141078039138511371297687500000000 | _ => 4141078039138511371297625000000000
    | 12 => match f with | 0 => 3828429434837396950352875000000000 | 1 => 3828429434837396950352937500000000 | _ => 3828429434837396950352875000000000
    | 13 => 3513685561384412707746187500000000
    | 14 => match f with | 0 => 3197156473863817030512062500000000 | 1 => 3197156473863817030512125000000000 | _ => 3197156473863817030512062500000000
    | 15 => match f with | 0 => 2879609851616531457683125000000000 | 1 => 2879609851616531457683187500000000 | _ => 2879609851616531457683125000000000
    | 16 => 2562391752797583809260847167968750
    | 17 => match f with | 0 => 924626609437687755035812500000000 | 1 => 924626609437687755035875000000000 | _ => 924626609437687755035812500000000
    | 18 => if f == 2 then 0 else -267702770559010940301062500000000
    | 19 => if f == 2 then 0 else -1125830243786594109229000000000000
    | 20 => if f == 2 then 0 else -1736326625038999846895375000000000
    | _ => 0
  | 18 => match h with
    | 0 => if f == 2 then 0 else 7946017712245830276378812500000000
    | 1 => match f with | 0 => 7644417003293533829069437500000000 | 1 => 7644417003293533829069500000000000 | _ => 7644417003293533829069437500000000
    | 2 => match f with | 0 => 7342744148960285933567000000000000 | 1 => 7342744148960285933567062500000000 | _ => 7342744148960285933567000000000000
    | 3 => match f with | 0 => 7040964489891886285947562500000000 | 1 => 7040964489891886285947625000000000 | _ => 7040964489891886285947562500000000
    | 4 => match f with | 0 => 6739027914257523321733875000000000 | 1 => 6739027914257523321733937500000000 | _ => 6739027914257523321733875000000000
    | 5 => match f with | 0 => 6436862788859647967222750000000000 | 1 => 6436862788859647967222812500000000 | _ => 6436862788859647967222750000000000
    | 6 => match f with | 0 => 6134368086327461669338875000000000 | 1 => 6134368086327461669338937500000000 | _ => 6134368086327461669338875000000000
    | 7 => match f with | 0 => 5831403613903160404318000000000000 | 1 => 5831403613903160404318062500000000 | _ => 5831403613903160404318000000000000
    | 8 => match f with | 0 => 5527778667380540358119937500000000 | 1 => 5527778667380540358120000000000000 | _ => 5527778667380540358119937500000000
    | 9 => match f with | 0 => 5223240279401030098044375000000000 | 1 => 5223240279401030098044437500000000 | _ => 5223240279401030098044375000000000
    | 10 => match f with | 0 => 4917463774344748578682500000000000 | 1 => 4917463774344748578682562500000000 | _ => 4917463774344748578682500000000000
    | 11 => match f with | 0 => 4610050945590183002714625000000000 | 1 => 4610050945590183002714687500000000 | _ => 4610050945590183002714625000000000
    | 12 => match f with | 0 => 4300545245016873314262875000000000 | 1 => 4300545245016873314262937500000000 | _ => 4300545245016873314262875000000000
    | 13 => match f with | 0 => 3988479192665306223597187500000000 | 1 => 3988479192665306223597250000000000 | _ => 3988479192665306223597187500000000
    | 14 => match f with | 0 => 3673476407234745389755312500000000 | 1 => 3673476407234745389755375000000000 | _ => 3673476407234745389755312500000000
    | 15 => match f with | 0 => 3355436999844952930316312500000000 | 1 => 3355436999844952930316375000000000 | _ => 3355436999844952930316312500000000
    | 16 => 3034833777862388155406187500000000
    | 17 => 2713120679432735798040896972656250
    | 18 => match f with | 0 => 1019488439282363813090750000000000 | 1 => 1019488439282363813090812500000000 | _ => 1019488439282363813090750000000000
    | 19 => if f == 2 then 0 else -210085671907985502729500000000000
    | 20 => if f == 2 then 0 else -1095646449216982413387500000000000
    | _ => 0
  | 19 => match h with
    | 0 => if f == 2 then 0 else 8398418775674274947342687500000000
    | 1 => match f with | 0 => 8096926284793405672322812500000000 | 1 => 8096926284793405672322875000000000 | _ => 8096926284793405672322812500000000
    | 2 => match f with | 0 => 7795413637562885404995875000000000 | 1 => 7795413637562885404995937500000000 | _ => 7795413637562885404995875000000000
    | 3 => match f with | 0 => 7493869353343430732267812500000000 | 1 => 7493869353343430732267875000000000 | _ => 7493869353343430732267812500000000
    | 4 => match f with | 0 => 7192275602354336353500250000000000 | 1 => 7192275602354336353500312500000000 | _ => 7192275602354336353500250000000000
    | 5 => match f with | 0 => 6890604842657927414048375000000000 | 1 => 6890604842657927414048437500000000 | _ => 6890604842657927414048375000000000
    | 6 => match f with | 0 => 6588814794963913566870000000000000 | 1 => 6588814794963913566870062500000000 | _ => 6588814794963913566870000000000000
    | 7 => match f with | 0 => 6286841033687090473614812500000000 | 1 => 6286841033687090473614875000000000 | _ => 6286841033687090473614812500000000
    | 8 => match f with | 0 => 5984586249349805748233000000000000 | 1 => 5984586249349805748233062500000000 | _ => 5984586249349805748233000000000000
    | 9 => match f with | 0 => 5681905036985452377087000000000000 | 1 => 5681905036985452377087062500000000 | _ => 5681905036985452377087000000000000
    | 10 => match f with | 0 => 5378583017476596942634000000000000 | 1 => 5378583017476596942634062500000000 | _ => 5378583017476596942634000000000000
    | 11 => match f with | 0 => 5074309496450147535392000000000000 | 1 => 5074309496450147535392062500000000 | _ => 5074309496450147535392000000000000
    | 12 => match f with | 0 => 4768644323544223950261187500000000 | 1 => 4768644323544223950261250000000000 | _ => 4768644323544223950261187500000000
    | 13 => match f with | 0 => 4460983370811147474359687500000000 | 1 => 4460983370811147474359750000000000 | _ => 4460983370811147474359687500000000
    | 14 => match f with | 0 => 4150535518319434078913500000000000 | 1 => 4150535518319434078913562500000000 | _ => 4150535518319434078913500000000000
    | 15 => match f with | 0 => 3836341832818800092681500000000000 | 1 => 3836341832818800092681562500000000 | _ => 3836341832818800092681500000000000
    | 16 => match f with | 0 => 3517403425506866691454000000000000 | 1 => 3517403425506866691454062500000000 | _ => 3517403425506866691454000000000000
    | 17 => match f with | 0 => 3193054370515381325758000000000000 | 1 => 3193054370515381325758062500000000 | _ => 3193054370515381325758000000000000
    | 18 => match f with | 0 => 2863849606067887786821000000000000 | 1 => 2863849606067887786821062500000000 | _ => 2863849606067887786821000000000000
    | 19 => match f with | 0 => 1118255494055509863257375000000000 | 1 => 1118255494055509863257437500000000 | _ => 1118255494055509863257375000000000
    | 20 => if f == 2 then 0 else -145959865042843411638562500000000
    | _ => 0
  | 20 => match h with
    | 0 => if f == 2 then 0 else 8850657511995578859872250000000000
    | 1 => match f with | 0 => 8549195255639186073313000000000000 | 1 => 8549195255639186073313062500000000 | _ => 8549195255639186073313000000000000
    | 2 => match f with | 0 => 8247730063892067414087687500000000 | 1 => 8247730063892067414087750000000000 | _ => 8247730063892067414087687500000000
    | 3 => match f with | 0 => 7946259979827072300418937500000000 | 1 => 7946259979827072300419000000000000 | _ => 7946259979827072300418937500000000
    | 4 => match f with | 0 => 7644781741898949762677750000000000 | 1 => 7644781741898949762677812500000000 | _ => 7644781741898949762677750000000000
    | 5 => match f with | 0 => 7343289914198948184815750000000000 | 1 => 7343289914198948184815812500000000 | _ => 7343289914198948184815750000000000
    | 6 => match f with | 0 => 7041775436879148206752562500000000 | 1 => 7041775436879148206752625000000000 | _ => 7041775436879148206752562500000000
    | 7 => match f with | 0 => 6740223210193017561687250000000000 | 1 => 6740223210193017561687312500000000 | _ => 6740223210193017561687250000000000
    | 8 => match f with | 0 => 6438608067896335804951812500000000 | 1 => 6438608067896335804951875000000000 | _ => 6438608067896335804951812500000000
    | 9 => match f with | 0 => 6136888066248735528766187500000000 | 1 => 6136888066248735528766250000000000 | _ => 6136888066248735528766187500000000
    | 10 => match f with | 0 => 5834993299016271053496812500000000 | 1 => 5834993299016271053496875000000000 | _ => 5834993299016271053496812500000000
    | 11 => match f with | 0 => 5532807255809032913087937500000000 | 1 => 5532807255809032913088000000000000 | _ => 5532807255809032913087937500000000
    | 12 => match f with | 0 => 5230135752643838664113187500000000 | 1 => 5230135752643838664113250000000000 | _ => 5230135752643838664113187500000000
    | 13 => match f with | 0 => 4926655149548717567528687500000000 | 1 => 4926655149548717567528750000000000 | _ => 4926655149548717567528687500000000
    | 14 => match f with | 0 => 4621826046570385058261312500000000 | 1 => 4621826046570385058261375000000000 | _ => 4621826046570385058261312500000000
    | 15 => match f with | 0 => 4314749443786700194522437500000000 | 1 => 4314749443786700194522500000000000 | _ => 4314749443786700194522437500000000
    | 16 => match f with | 0 => 4003927007994094739997687500000000 | 1 => 4003927007994094739997750000000000 | _ => 4003927007994094739997687500000000
    | 17 => match f with | 0 => 3686861517186621634163187500000000 | 1 => 3686861517186621634163250000000000 | _ => 3686861517186621634163187500000000
    | 18 => match f with | 0 => 3359390934687702442812375000000000 | 1 => 3359390934687702442812437500000000 | _ => 3359390934687702442812375000000000
    | 19 => match f with | 0 => 3014578532703039775601062500000000 | 1 => 3014578532703039775601125000000000 | _ => 3014578532703039775601062500000000
    | 20 => match f with | 0 => 1250235812321147219702562500000000 | 1 => 1250235812321147219702625000000000 | _ => 1250235812321147219702562500000000
    | _ => 0
  | _ => 0
private def cert_2_5_0_1CoreUQ (a h f : Nat) : UQ := ⟨cert_2_5_0_1Num a h f, cert_2_5_0_1Den⟩

private def cert_2_5_0_1Params : CertParams :=
  ⟨⟨2, 5⟩, ⟨0, 1⟩, ⟨489310532143, 1000000000000⟩, ⟨105846066197164769656054521983, 288230376151711744000000000000⟩,
   ⟨3, 5⟩, ⟨2, 3⟩, ⟨510689467857, 200000000000⟩, ⟨510689467857, 1000000000000⟩,
   ⟨0, 1⟩, ⟨3, 5⟩, 20, 295147905179352825856000000000000⟩

private theorem cert_2_5_0_1_chk : checkCertUQ cert_2_5_0_1Params cert_2_5_0_1CoreUQ = true := by decide +kernel

/-- Global upper bound at (2/5, 0): global infinite-state upper bound and asymptotic UpperRate. -/
theorem cert_2_5_0_1_global :
    (∀ r w, Policy (2 / 5 : Rat) (0 : Rat) 0 0 0 r w → r ≤ (489310532143 / 1000000000000 : Rat) * w) ∧
    (∀ R W : Nat → Rat, (∀ n, Policy (2 / 5 : Rat) (0 : Rat) 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W (489310532143 / 1000000000000 : Rat)) := by
  have h := (cert_uq_sound cert_2_5_0_1Params cert_2_5_0_1CoreUQ (fun _ _ _ => rfl) cert_2_5_0_1_chk).2
  have hα : cert_2_5_0_1Params.α.toRat = (2 / 5 : Rat) := by decide +kernel
  have hγ : cert_2_5_0_1Params.γ.toRat = (0 : Rat) := by decide +kernel
  have hρ : cert_2_5_0_1Params.ρ.toRat = (489310532143 / 1000000000000 : Rat) := by decide +kernel
  rw [hα, hγ, hρ] at h
  exact h

private def cert_2_5_1_2Den : Nat := 59029581035870565171200000000000
private def cert_2_5_1_2Num (a h f : Nat) : Int :=
  match a with
  | 0 => match h with
    | 0 => 0
    | 1 => if f == 2 then 0 else -33821595673596810812569988104192
    | 2 => if f == 2 then 0 else -67643191347193621625139976208384
    | 3 => if f == 2 then 0 else -101464787020790432437709964312576
    | 4 => if f == 2 then 0 else -135286382694387243250279952416768
    | 5 => if f == 2 then 0 else -169107978367984054062849940520960
    | 6 => if f == 2 then 0 else -202929574041580864875419928625152
    | 7 => if f == 2 then 0 else -236751169715177675687989916729344
    | 8 => if f == 2 then 0 else -270572765388774486500559904833536
    | 9 => if f == 2 then 0 else -304394361062371297313129892937728
    | 10 => if f == 2 then 0 else -338215956735968108125699881041920
    | 11 => if f == 2 then 0 else -372037552409564918938269869146112
    | 12 => if f == 2 then 0 else -405859148083161729750839857250304
    | 13 => if f == 2 then 0 else -439680743756758540563409845354496
    | 14 => if f == 2 then 0 else -473502339430355351375979833458688
    | 15 => if f == 2 then 0 else -507323935103952162188549821562880
    | 16 => if f == 2 then 0 else -541145530777548973001119809667072
    | 17 => if f == 2 then 0 else -574967126451145783813689797771264
    | 18 => if f == 2 then 0 else -608788722124742594626259785875456
    | 19 => if f == 2 then 0 else -642610317798339405438829773979648
    | 20 => if f == 2 then 0 else -676431913471936216251399762083840
    | _ => 0
  | 1 => match h with
    | 0 => if f == 2 then 0 else 50732393509626873236162500000000
    | 1 => match f with | 0 => -14903811620077625855137500000000 | 1 => 5152086870951273738125000000000 | _ => 5152086870951273738112500000000
    | 2 => if f == 2 then 0 else -67643191347193621625125000000000
    | 3 => if f == 2 then 0 else -101464787020790432437709960937500
    | 4 => if f == 2 then 0 else -135286382694387243250279931640625
    | 5 => if f == 2 then 0 else -169107978367984054062837500000000
    | 6 => if f == 2 then 0 else -202929574041580864875419921875000
    | 7 => if f == 2 then 0 else -236751169715177675687989892578125
    | 8 => if f == 2 then 0 else -270572765388774486500550000000000
    | 9 => if f == 2 then 0 else -304394361062371297313129882812500
    | 10 => if f == 2 then 0 else -338215956735968108125687500000000
    | 11 => if f == 2 then 0 else -372037552409564918938262500000000
    | 12 => if f == 2 then 0 else -405859148083161729750839843750000
    | 13 => if f == 2 then 0 else -439680743756758540563400000000000
    | 14 => if f == 2 then 0 else -473502339430355351375962500000000
    | 15 => if f == 2 then 0 else -507323935103952162188549804687500
    | 16 => if f == 2 then 0 else -541145530777548973001112500000000
    | 17 => if f == 2 then 0 else -574967126451145783813689794921875
    | 18 => if f == 2 then 0 else -608788722124742594626259765625000
    | 19 => if f == 2 then 0 else -642610317798339405438812500000000
    | 20 => if f == 2 then 0 else -676431913471936216251399755859375
    | _ => 0
  | 2 => match h with
    | 0 => if f == 2 then 0 else 119102853467640272483212500000000
    | 1 => match f with | 0 => 64205257970596367799825000000000 | 1 => 70072818421265692904587500000000 | _ => 70072818421265692904575000000000
    | 2 => match f with | 0 => -23854863011370054250587500000000 | 1 => 13280553856587977690137500000000 | _ => 13280553856587977690125000000000
    | 3 => if f == 2 then 0 else -92121978825425442095525000000000
    | 4 => if f == 2 then 0 else -135286382694387243250279931640625
    | 5 => if f == 2 then 0 else -169107978367984054062837500000000
    | 6 => if f == 2 then 0 else -202929574041580864875419921875000
    | 7 => if f == 2 then 0 else -236751169715177675687989892578125
    | 8 => if f == 2 then 0 else -270572765388774486500550000000000
    | 9 => if f == 2 then 0 else -304394361062371297313129882812500
    | 10 => if f == 2 then 0 else -338215956735968108125687500000000
    | 11 => if f == 2 then 0 else -372037552409564918938262500000000
    | 12 => if f == 2 then 0 else -405859148083161729750839843750000
    | 13 => if f == 2 then 0 else -439680743756758540563400000000000
    | 14 => if f == 2 then 0 else -473502339430355351375962500000000
    | 15 => if f == 2 then 0 else -507323935103952162188549804687500
    | 16 => if f == 2 then 0 else -541145530777548973001112500000000
    | 17 => if f == 2 then 0 else -574967126451145783813689794921875
    | 18 => if f == 2 then 0 else -608788722124742594626259765625000
    | 19 => if f == 2 then 0 else -642610317798339405438812500000000
    | 20 => if f == 2 then 0 else -676431913471936216251399755859375
    | _ => 0
  | 3 => match h with
    | 0 => if f == 2 then 0 else 192647906037202141851125000000000
    | 1 => match f with | 0 => 140592314141608952964337500000000 | 1 => 142451576485804477921262500000000 | _ => 142451576485804477921250000000000
    | 2 => match f with | 0 => 78545810709713027516800000000000 | 1 => 89847087472326002368425000000000 | _ => 89847087472326002368412500000000
    | 3 => match f with | 0 => -27375373021982740363437500000000 | 1 => 22671736300043213153475000000000 | _ => 22671736300043213153475000000000
    | 4 => if f == 2 then 0 else -112846916002701245562100000000000
    | 5 => if f == 2 then 0 else -169107978367984054062837500000000
    | 6 => if f == 2 then 0 else -202929574041580864875419921875000
    | 7 => if f == 2 then 0 else -236751169715177675687989892578125
    | 8 => if f == 2 then 0 else -270572765388774486500550000000000
    | 9 => if f == 2 then 0 else -304394361062371297313129882812500
    | 10 => if f == 2 then 0 else -338215956735968108125687500000000
    | 11 => if f == 2 then 0 else -372037552409564918938262500000000
    | 12 => if f == 2 then 0 else -405859148083161729750839843750000
    | 13 => if f == 2 then 0 else -439680743756758540563400000000000
    | 14 => if f == 2 then 0 else -473502339430355351375962500000000
    | 15 => if f == 2 then 0 else -507323935103952162188549804687500
    | 16 => if f == 2 then 0 else -541145530777548973001112500000000
    | 17 => if f == 2 then 0 else -574967126451145783813689794921875
    | 18 => if f == 2 then 0 else -608788722124742594626259765625000
    | 19 => if f == 2 then 0 else -642610317798339405438812500000000
    | 20 => if f == 2 then 0 else -676431913471936216251399755859375
    | _ => 0
  | 4 => match h with
    | 0 => if f == 2 then 0 else 267942400364298637745912500000000
    | 1 => match f with | 0 => 216710154145533378858200000000000 | 1 => 217283022772612107579400000000000 | _ => 217283022772612107579387500000000
    | 2 => match f with | 0 => 162356922324217749061762500000000 | 1 => 165937873259158509214387500000000 | _ => 165937873259158509214375000000000
    | 3 => match f with | 0 => 100831941449095017434520068359375 | 1 => 109962757442215627857750000000000 | _ => 109962757442215627857750000000000
    | 4 => match f with | 0 => -28455322454777032811012500000000 | 1 => 32912005292017896439762500000000 | _ => 32912005292017896439750000000000
    | 5 => if f == 2 then 0 else -131452155298874235880475000000000
    | 6 => if f == 2 then 0 else -200735201953434169427037500000000
    | 7 => if f == 2 then 0 else -236751169715177675687989892578125
    | 8 => if f == 2 then 0 else -270572765388774486500550000000000
    | 9 => if f == 2 then 0 else -304394361062371297313129882812500
    | 10 => if f == 2 then 0 else -338215956735968108125687500000000
    | 11 => if f == 2 then 0 else -372037552409564918938262500000000
    | 12 => if f == 2 then 0 else -405859148083161729750839843750000
    | 13 => if f == 2 then 0 else -439680743756758540563400000000000
    | 14 => if f == 2 then 0 else -473502339430355351375962500000000
    | 15 => if f == 2 then 0 else -507323935103952162188549804687500
    | 16 => if f == 2 then 0 else -541145530777548973001112500000000
    | 17 => if f == 2 then 0 else -574967126451145783813689794921875
    | 18 => if f == 2 then 0 else -608788722124742594626259765625000
    | 19 => if f == 2 then 0 else -642610317798339405438812500000000
    | 20 => if f == 2 then 0 else -676431913471936216251399755859375
    | _ => 0
  | 5 => match h with
    | 0 => if f == 2 then 0 else 343931466751828432995662500000000
    | 1 => match f with | 0 => 292868575475095683323900000000000 | 1 => 293009480601102712827725000000000 | _ => 293009480601102712827712500000000
    | 2 => match f with | 0 => 240948169647220930867762500000000 | 1 => 242006023206874650926225000000000 | _ => 242006023206874650926225000000000
    | 3 => match f with | 0 => 184554905259615151092025000000000 | 1 => 189640857418196244704025000000000 | _ => 189640857418196244704012500000000
    | 4 => match f with | 0 => 126039926811368771793162500000000 | 1 => 130611370372576763043275000000000 | _ => 130611370372576763043262500000000
    | 5 => match f with | 0 => -27527585317034335560650000000000 | 1 => 44464883105759395971887500000000 | _ => 44464883105759395971875000000000
    | 6 => if f == 2 then 0 else -146711250310818910035625000000000
    | 7 => if f == 2 then 0 else -226958657880436941714587500000000
    | 8 => if f == 2 then 0 else -270572765388774486500550000000000
    | 9 => if f == 2 then 0 else -304394361062371297313129882812500
    | 10 => if f == 2 then 0 else -338215956735968108125687500000000
    | 11 => if f == 2 then 0 else -372037552409564918938262500000000
    | 12 => if f == 2 then 0 else -405859148083161729750839843750000
    | 13 => if f == 2 then 0 else -439680743756758540563400000000000
    | 14 => if f == 2 then 0 else -473502339430355351375962500000000
    | 15 => if f == 2 then 0 else -507323935103952162188549804687500
    | 16 => if f == 2 then 0 else -541145530777548973001112500000000
    | 17 => if f == 2 then 0 else -574967126451145783813689794921875
    | 18 => if f == 2 then 0 else -608788722124742594626259765625000
    | 19 => if f == 2 then 0 else -642610317798339405438812500000000
    | 20 => if f == 2 then 0 else -676431913471936216251399755859375
    | _ => 0
  | 6 => match h with
    | 0 => if f == 2 then 0 else 420314445977917013247550000000000
    | 1 => if f == 2 then 369150927996436397421075000000000 else 369162403877427231920387500000000
    | 2 => match f with | 0 => 317909137990757960113337500000000 | 1 => 318133754545775453808637500000000 | _ => 318133754545775453808625000000000
    | 3 => match f with | 0 => 265470207590172733165112500000000 | 1 => 266871034884992822492187500000000 | _ => 266871034884992822492187500000000
    | 4 => match f with | 0 => 207448689625701462215850000000000 | 1 => 213691742362087642249725000000000 | _ => 213691742362087642249712500000000
    | 5 => match f with | 0 => 151247912173642526151780078125000 | 1 => 152031897144183701720962500000000 | _ => 152031897144183701720950000000000
    | 6 => match f with | 0 => -26340138956391862517225000000000 | 1 => 57349004979001039445250000000000 | _ => 57349004979001039445237500000000
    | 7 => if f == 2 then 0 else -161537496617930624535662500000000
    | 8 => if f == 2 then 0 else -252821406553412247622875000000000
    | 9 => if f == 2 then 0 else -304394361062371297313129882812500
    | 10 => if f == 2 then 0 else -338215956735968108125687500000000
    | 11 => if f == 2 then 0 else -372037552409564918938262500000000
    | 12 => if f == 2 then 0 else -405859148083161729750839843750000
    | 13 => if f == 2 then 0 else -439680743756758540563400000000000
    | 14 => if f == 2 then 0 else -473502339430355351375962500000000
    | 15 => if f == 2 then 0 else -507323935103952162188549804687500
    | 16 => if f == 2 then 0 else -541145530777548973001112500000000
    | 17 => if f == 2 then 0 else -574967126451145783813689794921875
    | 18 => if f == 2 then 0 else -608788722124742594626259765625000
    | 19 => if f == 2 then 0 else -642610317798339405438812500000000
    | 20 => if f == 2 then 0 else -676431913471936216251399755859375
    | _ => 0
  | 7 => match h with
    | 0 => if f == 2 then 0 else 497042509128651685238275000000000
    | 1 => if f == 2 then 445613904609227052806437500000000 else 445705377874904899087987500000000
    | 2 => if f == 2 then 394406865077824305429912500000000 else 394466292649405666545062500000000
    | 3 => match f with | 0 => 343137905432300369538162500000000 | 1 => 343352131011447018795300000000000 | _ => 343352131011447018795287500000000
    | 4 => match f with | 0 => 290573878347978102958162500000000 | 1 => 292026863144310796579212500000000 | _ => 292026863144310796579212500000000
    | 5 => match f with | 0 => 232205176291095259178962500000000 | 1 => 238673978864468440569950000000000 | _ => 238673978864468440569937500000000
    | 6 => 176455897535916280510410107421875
    | 7 => match f with | 0 => -24611631714708189904887500000000 | 1 => 70817251280979752930737500000000 | _ => 70817251280979752930725000000000
    | 8 => if f == 2 then 0 else -175461974789973673087525000000000
    | 9 => if f == 2 then 0 else -277932681780496998574337500000000
    | 10 => if f == 2 then 0 else -338215956735968108125687500000000
    | 11 => if f == 2 then 0 else -372037552409564918938262500000000
    | 12 => if f == 2 then 0 else -405859148083161729750839843750000
    | 13 => if f == 2 then 0 else -439680743756758540563400000000000
    | 14 => if f == 2 then 0 else -473502339430355351375962500000000
    | 15 => if f == 2 then 0 else -507323935103952162188549804687500
    | 16 => if f == 2 then 0 else -541145530777548973001112500000000
    | 17 => if f == 2 then 0 else -574967126451145783813689794921875
    | 18 => if f == 2 then 0 else -608788722124742594626259765625000
    | 19 => if f == 2 then 0 else -642610317798339405438812500000000
    | 20 => if f == 2 then 0 else -676431913471936216251399755859375
    | _ => 0
  | 8 => match h with
    | 0 => if f == 2 then 0 else 574048206009271864463687500000000
    | 1 => if f == 2 then 522407250106237642398000000000000 else 522564005713153747902375000000000
    | 2 => if f == 2 then 470933975941737833319562500000000 else 471137535106343638169662500000000
    | 3 => if f == 2 then 419679946025809421562325000000000 else 419804468864284728976550000000000
    | 4 => match f with | 0 => 368423727573242596540437500000000 | 1 => 368599035261251039503712500000000 | _ => 368599035261251039503712500000000
    | 5 => match f with | 0 => 315829094423863727181775000000000 | 1 => 317258465084758042518712500000000 | _ => 317258465084758042518700000000000
    | 6 => match f with | 0 => 257438428782588252977137500000000 | 1 => 263894600292971766723262500000000 | _ => 263894600292971766723250000000000
    | 7 => match f with | 0 => 201663882898190034869050000000000 | 1 => 201663882898190034869062500000000 | _ => 201663882898190034869050000000000
    | 8 => match f with | 0 => -21755914304188684857325000000000 | 1 => 84849102667376382633837500000000 | _ => 84849102667376382633825000000000
    | 9 => if f == 2 then 0 else -187507769347290334247337500000000
    | 10 => if f == 2 then 0 else -301300959349207167793312500000000
    | 11 => if f == 2 then 0 else -371446125811445167030037500000000
    | 12 => if f == 2 then 0 else -405859148083161729750839843750000
    | 13 => if f == 2 then 0 else -439680743756758540563400000000000
    | 14 => if f == 2 then 0 else -473502339430355351375962500000000
    | 15 => if f == 2 then 0 else -507323935103952162188549804687500
    | 16 => if f == 2 then 0 else -541145530777548973001112500000000
    | 17 => if f == 2 then 0 else -574967126451145783813689794921875
    | 18 => if f == 2 then 0 else -608788722124742594626259765625000
    | 19 => if f == 2 then 0 else -642610317798339405438812500000000
    | 20 => if f == 2 then 0 else -676431913471936216251399755859375
    | _ => 0
  | 9 => match h with
    | 0 => if f == 2 then 0 else 651274506453449039305650000000000
    | 1 => if f == 2 then 599479951507952387282787500000000 else 599703711623368912501400000000000
    | 2 => if f == 2 then 547797807254649981088225000000000 else 548137134469432001959312500000000
    | 3 => if f == 2 then 496275511102642292350300000000000 else 496612619268835263185775000000000
    | 4 => if f == 2 then 444967516173278723109800000000000 else 445171621305969427573000000000000
    | 5 => match f with | 0 => 393730835620201667869525000000000 | 1 => 393856585019286343968487500000000 | _ => 393856585019286343968487500000000
    | 6 => match f with | 0 => 341100247609185580139237500000000 | 1 => 342498040612605726364037500000000 | _ => 342498040612605726364037500000000
    | 7 => match f with | 0 => 282679772803733577462037500000000 | 1 => 289119276122774940668062500000000 | _ => 289119276122774940668050000000000
    | 8 => 226871868260463789227670117187500
    | 9 => match f with | 0 => -16817984344415083928412500000000 | 1 => 99922060328400060277600000000000 | _ => 99922060328400060277587500000000
    | 10 => if f == 2 then 0 else -196083209655850168938250000000000
    | 11 => if f == 2 then 0 else -319826592403870322948850000000000
    | 12 => if f == 2 then 0 else -398174019419978919247700000000000
    | 13 => if f == 2 then 0 else -439680743756758540563400000000000
    | 14 => if f == 2 then 0 else -473502339430355351375962500000000
    | 15 => if f == 2 then 0 else -507323935103952162188549804687500
    | 16 => if f == 2 then 0 else -541145530777548973001112500000000
    | 17 => if f == 2 then 0 else -574967126451145783813689794921875
    | 18 => if f == 2 then 0 else -608788722124742594626259765625000
    | 19 => if f == 2 then 0 else -642610317798339405438812500000000
    | 20 => if f == 2 then 0 else -676431913471936216251399755859375
    | _ => 0
  | 10 => match h with
    | 0 => if f == 2 then 0 else 728630698698569229512000000000000
    | 1 => if f == 2 then 676768034611236340041700000000000 else 677053577354274278314512500000000
    | 2 => if f == 2 then 624944042235409199477275000000000 else 625423907270327110119600000000000
    | 3 => if f == 2 then 573220291803942288948775000000000 else 573774116213134016604912500000000
    | 4 => if f == 2 then 521645285131083752101450000000000 else 522144175735994052979737500000000
    | 5 => if f == 2 then 470275719900775905618775000000000 else 470580028131595580127725000000000
    | 6 => match f with | 0 => 419071704838801539345962500000000 | 1 => 419131027944847857354250000000000 | _ => 419131027944847857354237500000000
    | 7 => match f with | 0 => 366391629618638259813562500000000 | 1 => 367747752143703029688100000000000 | _ => 367747752143703029688100000000000
    | 8 => match f with | 0 => 307928924246647394996475000000000 | 1 => 314347888857330050778612500000000 | _ => 314347888857330050778600000000000
    | 9 => match f with | 0 => 252079853622737543586312500000000 | 1 => 252079853622737543586325000000000 | _ => 252079853622737543586312500000000
    | 10 => match f with | 0 => -10468135533819937922375000000000 | 1 => 115700977414834510459937500000000 | _ => 115700977414834510459925000000000
    | 11 => if f == 2 then 0 else -202305451879707428500612500000000
    | 12 => if f == 2 then 0 else -335913932914809487274175000000000
    | 13 => if f == 2 then 0 else -423310932562495410721700000000000
    | 14 => if f == 2 then 0 else -473502339430355351375962500000000
    | 15 => if f == 2 then 0 else -507323935103952162188549804687500
    | 16 => if f == 2 then 0 else -541145530777548973001112500000000
    | 17 => if f == 2 then 0 else -574967126451145783813689794921875
    | 18 => if f == 2 then 0 else -608788722124742594626259765625000
    | 19 => if f == 2 then 0 else -642610317798339405438812500000000
    | 20 => if f == 2 then 0 else -676431913471936216251399755859375
    | _ => 0
  | 11 => match h with
    | 0 => if f == 2 then 0 else 805996380715011656308212500000000
    | 1 => if f == 2 then 754168383336113517369500000000000 else 754498082480195030606862500000000
    | 2 => if f == 2 then 702294536100396543774750000000000 else 702898593856116750391612500000000
    | 3 => if f == 2 then 650445597236565561014200000000000 else 651219026928843962042650000000000
    | 4 => if f == 2 then 598682432734121008141637500000000 else 599490397142591762257737500000000
    | 5 => if f == 2 then 547053973233950257565587500000000 else 547753528411717164287912500000000
    | 6 => if f == 2 then 495618554544651395821112500000000 else 496057633881449303832712500000000
    | 7 => if f == 2 then 444427858199969467312512500000000 else 444457240760600573365950000000000
    | 8 => match f with | 0 => 391702530182512172111662500000000 | 1 => 393007305936680173426512500000000 | _ => 393007305936680173426512500000000
    | 9 => match f with | 0 => 333188970126154373401900000000000 | 1 => 339582065485652040990000000000000 | _ => 339582065485652040989987500000000
    | 10 => match f with | 0 => 277287838985011297944937500000000 | 1 => 277287838985011297944950000000000 | _ => 277287838985011297944937500000000
    | 11 => match f with | 0 => -1892730327054340340312500000000 | 1 => 132592672699354186430287500000000 | _ => 132592672699354186430275000000000
    | 12 => if f == 2 then 0 else -204818433443280602102912500000000
    | 13 => if f == 2 then 0 else -348023822260705499740337500000000
    | 14 => if f == 2 then 0 else -445493176988990523665350000000000
    | 15 => if f == 2 then 0 else -507323935103952162188549804687500
    | 16 => if f == 2 then 0 else -541145530777548973001112500000000
    | 17 => if f == 2 then 0 else -574967126451145783813689794921875
    | 18 => if f == 2 then 0 else -608788722124742594626259765625000
    | 19 => if f == 2 then 0 else -642610317798339405438812500000000
    | 20 => if f == 2 then 0 else -676431913471936216251399755859375
    | _ => 0
  | 12 => match h with
    | 0 => if f == 2 then 0 else 883243828067236594860200000000000
    | 1 => if f == 2 then 831550840910785206125137500000000 else 831897315416312450929712500000000
    | 2 => if f == 2 then 779732308293421071990875000000000 else 780417944247025932915012500000000
    | 3 => if f == 2 then 727855223884488822608487500000000 else 728811971608222261719975000000000
    | 4 => if f == 2 then 675987946033514709746275000000000 else 677095700238903659212437500000000
    | 5 => if f == 2 then 624189959657191663254262500000000 else 625297370207118954970687500000000
    | 6 => if f == 2 then 572510411210119130293662500000000 else 573458223562722399532850000000000
    | 7 => if f == 2 then 521009975816017247144037500000000 else 521632142996481173275075000000000
    | 8 => if f == 2 then 469745121189465518231025000000000 else 469883227227802368794125000000000
    | 9 => match f with | 0 => 417040666837868986587312500000000 | 1 => 418280769464074517417037500000000 | _ => 418280769464074517417037500000000
    | 10 => match f with | 0 => 358464948953156170293287500000000 | 1 => 364824589712321190755950000000000 | _ => 364824589712321190755937500000000
    | 11 => 302495824347285052303560156250000
    | 12 => match f with | 0 => 9989649782856744353187500000000 | 1 => 151137855435446605956350000000000 | _ => 151137855435446605956337500000000
    | 13 => if f == 2 then 0 else -201819790168277963852850000000000
    | 14 => if f == 2 then 0 else -352747039816548065880587500000000
    | 15 => if f == 2 then 0 else -458363251111351404001400000000000
    | 16 => if f == 2 then 0 else -529907449582915876334625000000000
    | 17 => if f == 2 then 0 else -574967126451145783813689794921875
    | 18 => if f == 2 then 0 else -608788722124742594626259765625000
    | 19 => if f == 2 then 0 else -642610317798339405438812500000000
    | 20 => if f == 2 then 0 else -675698361144768835440487500000000
    | _ => 0
  | 13 => match h with
    | 0 => if f == 2 then 0 else 960263597043622810755900000000000
    | 1 => if f == 2 then 908784093209841976902437500000000 else 909116372170242227951725000000000
    | 2 => if f == 2 then 857119630968269643413337500000000 else 857826903205231439707525000000000
    | 3 => if f == 2 then 805320533749401680428887500000000 else 806386378662200165481262500000000
    | 4 => if f == 2 then 753449877056760984135000000000000 else 754793195286580715575025000000000
    | 5 => if f == 2 then 701572252956232105325162500000000 else 703056090173713788127412500000000
    | 6 => if f == 2 then 649744183739634627223712500000000 else 651197344412084238919487500000000
    | 7 => if f == 2 then 598013485516427096260875000000000 else 599255516649499379996500000000000
    | 8 => if f == 2 then 546442046622506300678437500000000 else 547286913873394145859737500000000
    | 9 => if f == 2 then 495090897816244200113912500000000 else 495364782526190680334325000000000
    | 10 => match f with | 0 => 442418635861962847277875000000000 | 1 => 443575101987336760294012500000000 | _ => 443575101987336760294000000000000
    | 11 => match f with | 0 => 383765525613166213833025000000000 | 1 => 390080583988047004329862500000000 | _ => 390080583988047004329850000000000
    | 12 => match f with | 0 => 327703809709558806662200000000000 | 1 => 327703809709558806662212500000000 | _ => 327703809709558806662200000000000
    | 13 => match f with | 0 => 24571084304127189188712500000000 | 1 => 171032565377218705553425000000000 | _ => 171032565377218705553412500000000
    | 14 => if f == 2 then 0 else -194322722874343058699400000000000
    | 15 => if f == 2 then 0 else -351046953404004695501587500000000
    | 16 => if f == 2 then 0 else -462317934280571015116050000000000
    | 17 => if f == 2 then 0 else -540625960763042153691825000000000
    | 18 => if f == 2 then 0 else -595202251546438512699562500000000
    | 19 => if f == 2 then 0 else -632819845481498536291150000000000
    | 20 => if f == 2 then 0 else -658436261394877806882200000000000
    | _ => 0
  | 14 => match h with
    | 0 => if f == 2 then 0 else 1036984434353693684962125000000000
    | 1 => if f == 2 then 985761080036741708509187500000000 else 986050575617758410317987500000000
    | 2 => if f == 2 then 934323753520467079929275000000000 else 934987690019778351046887500000000
    | 3 => if f == 2 then 882698287827747008348125000000000 else 883776153725629340340575000000000
    | 4 => if f == 2 then 830930885207269171789962500000000 else 832398852955881106746425000000000
    | 5 => if f == 2 then 779079674688125194351637500000000 else 780844208816158111939275000000000
    | 6 => if f == 2 then 727203854325551464132050000000000 else 729110086055961527303937500000000
    | 7 => if f == 2 then 675354802326014496934262500000000 else 677208420813657231201625000000000
    | 8 => if f == 2 then 623576507037153180672775000000000 else 625170110894199344147837500000000
    | 9 => if f == 2 then 571929749775301007458962500000000 else 573049303334471560394775000000000
    | 10 => if f == 2 then 520478744395900131356887500000000 else 520925713672836611699850000000000
    | 11 => match f with | 0 => 467858099468577324589225000000000 | 1 => 468903109633240662690812500000000 | _ => 468903109633240662690812500000000
    | 12 => match f with | 0 => 409106303846978439746787500000000 | 1 => 415360097266658041246075000000000 | _ => 415360097266658041246062500000000
    | 13 => match f with | 0 => 352911795071832561020837500000000 | 1 => 352911795071832561020850000000000 | _ => 352911795071832561020837500000000
    | 14 => match f with | 0 => 40763622920149396503837500000000 | 1 => 191732827366366686390300000000000 | _ => 191732827366366686390287500000000
    | 15 => if f == 2 then 0 else -184140482089155216079925000000000
    | 16 => if f == 2 then 0 else -344855894556864307252425000000000
    | 17 => if f == 2 then 0 else -458761524587947615180237500000000
    | 18 => if f == 2 then 0 else -538775860643848477312225000000000
    | 19 => if f == 2 then 0 else -594395221611429630404600000000000
    | 20 => if f == 2 then 0 else -632566323145777864924912500000000
    | _ => 0
  | 15 => match h with
    | 0 => if f == 2 then 0 else 1113385222457596596928300000000000
    | 1 => if f == 2 then 1062418664427633521255025000000000 else 1062644904014728499224612500000000
    | 2 => if f == 2 then 1011242303901300724832512500000000 else 1011804994461001867106337500000000
    | 3 => if f == 2 then 959855050927194470548412500000000 else 960842104880251690731762500000000
    | 4 => if f == 2 then 908279917303527373708650000000000 else 909730819165465598957125000000000
    | 5 => if f == 2 then 856558893352288577180200000000000 else 858445392956452988892250000000000
    | 6 => if f == 2 then 804744381788538531388275000000000 else 806962583919417971457375000000000
    | 7 => if f == 2 then 752888466086270849525975000000000 else 755265885692844061782262500000000
    | 8 => if f == 2 then 701034575010316331293750000000000 else 703351322233791019777425000000000
    | 9 => if f == 2 then 649219077537450183330950000000000 else 651234687826923983437137500000000
    | 10 => if f == 2 then 597497371468307592999812500000000 else 598959619732230535213387500000000
    | 11 => if f == 2 then 545933139529996293892812500000000 else 546605102771456249603925000000000
    | 12 => match f with | 0 => 493398067009697257835650000000000 | 1 => 494289914786357623443375000000000 | _ => 494289914786357623443375000000000
    | 13 => match f with | 0 => 434516395440337747051437500000000 | 1 => 440683826999277675453937500000000 | _ => 440683826999277675453925000000000
    | 14 => 378119780434106315379450195312500
    | 15 => match f with | 0 => 56932636612408420678800000000000 | 1 => 212421326893633075657100000000000 | _ => 212421326893633075657087500000000
    | 16 => if f == 2 then 0 else -173997449510239345360750000000000
    | 17 => if f == 2 then 0 else -338740020504096321982300000000000
    | 18 => if f == 2 then 0 else -455346819192476747673687500000000
    | 19 => if f == 2 then 0 else -537138569309907278624175000000000
    | 20 => if f == 2 then 0 else -593819444211469454189375000000000
    | _ => 0
  | 16 => match h with
    | 0 => if f == 2 then 0 else 1189495700121898743483787500000000
    | 1 => if f == 2 then 1138748994488308279300325000000000 else 1138904768345318447401987500000000
    | 2 => if f == 2 then 1087824923921970741530712500000000 else 1088249328832127131668175000000000
    | 3 => if f == 2 then 1036698559316536691648962500000000 else 1037509033452430828393675000000000
    | 4 => if f == 2 then 985368230594511156571362500000000 else 986658958478984514054412500000000
    | 5 => if f == 2 then 933855167316925676776700000000000 else 935669606512005515044537500000000
    | 6 => if f == 2 then 882197822353954703144075000000000 else 884507631259278835970025000000000
    | 7 => if f == 2 then 830442746103531337672275000000000 else 833137730881423624789487500000000
    | 8 => if f == 2 then 778633476075776640188750000000000 else 781526273844091574287825000000000
    | 9 => if f == 2 then 726802274941034291056262500000000 else 729647289968964155772750000000000
    | 10 => if f == 2 then 674972600924296602986062500000000 else 677491395173391963627562500000000
    | 11 => if f == 2 then 623187266417004963006250000000000 else 625077884749104188844712500000000
    | 12 => if f == 2 then 571501366091618654349337500000000 else 572469427025326631408175000000000
    | 13 => match f with | 0 => 519111317949684894559412500000000 | 1 => 519787261074496077425125000000000 | _ => 519787261074496077425112500000000
    | 14 => match f with | 0 => 460051145663608988450150000000000 | 1 => 466095715840678317316550000000000 | _ => 466095715840678317316537500000000
    | 15 => match f with | 0 => 403327765796380069738087500000000 | 1 => 403327765796380069738100000000000 | _ => 403327765796380069738087500000000
    | 16 => match f with | 0 => 73116406980546119571550000000000 | 1 => 233117204758838802282787500000000 | _ => 233117204758838802282775000000000
    | 17 => if f == 2 then 0 else -163829822471525683445237500000000
    | 18 => if f == 2 then 0 else -332659194016330951248000000000000
    | 19 => if f == 2 then 0 else -452117256957564015276400000000000
    | 20 => if f == 2 then 0 else -535844196908360593587025000000000
    | _ => 0
  | 17 => match h with
    | 0 => if f == 2 then 0 else 1265382097786769187606462500000000
    | 1 => if f == 2 then 1214795822563923659312237500000000 else 1214887927615105421002687500000000
    | 2 => if f == 2 then 1164080624958874293255062500000000 else 1164359771901671586579887500000000
    | 3 => if f == 2 then 1113196933239305725310862500000000 else 1113784145912600299902550000000000
    | 4 => if f == 2 then 1062121428953218153871800000000000 else 1063142986429453012569187500000000
    | 5 => if f == 2 then 1010853687879182213164212500000000 else 1012412569391095533656275000000000
    | 6 => if f == 2 then 959415140577881435918337500000000 else 961562481826061652740812500000000
    | 7 => if f == 2 then 907842453006295768705925000000000 else 910554916437421700541950000000000
    | 8 => if f == 2 then 856177306254210646563750000000000 else 859344749656782702060400000000000
    | 9 => if f == 2 then 804454206371015238683225000000000 else 807881132162322443990487500000000
    | 10 => if f == 2 then 752691395623789784201587500000000 else 756111660809823625801825000000000
    | 11 => if f == 2 then 700893106083931925880000000000000 else 703990571334770524999500000000000
    | 12 => if f == 2 then 649078834083251707892250000000000 else 651492675951572462382712500000000
    | 13 => if f == 2 then 597279826159208992137775000000000 else 598634721113194760423675000000000
    | 14 => match f with | 0 => 545136215464452366518200000000000 | 1 => 545505005134587050543687500000000 | _ => 545505005134587050543675000000000
    | 15 => match f with | 0 => 485805217862061974873287500000000 | 1 => 491685105300165888850700000000000 | _ => 491685105300165888850687500000000
    | 16 => 428535751158653824096710205078125
    | 17 => match f with | 0 => 89414234845682218258887500000000 | 1 => 253870111372543728805775000000000 | _ => 253870111372543728805762500000000
    | 18 => if f == 2 then 0 else -153472099604481355205425000000000
    | 19 => if f == 2 then 0 else -326526847031369147810500000000000
    | 20 => if f == 2 then 0 else -449244003699581691435912500000000
    | _ => 0
  | 18 => match h with
    | 0 => if f == 2 then 0 else 1341123353044264837512087500000000
    | 1 => if f == 2 then 1290635162202861307025212500000000 else 1290680161185256172636862500000000
    | 2 => if f == 2 then 1240067796908278502254325000000000 else 1240223210885278516595850000000000
    | 3 => if f == 2 then 1189379194497739798804837500000000 else 1189745885137321230902562500000000
    | 4 => if f == 2 then 1138532910125220800397600000000000 else 1139238611986989230938525000000000
    | 5 => if f == 2 then 1087509426657648376312750000000000 else 1088687700738646355029437500000000
    | 6 => if f == 2 then 1036312168126259146820387500000000 else 1038073829909021581039087500000000
    | 7 => if f == 2 then 984965464105509476100775000000000 else 987370166608380198264237500000000
    | 8 => if f == 2 then 933506720622615572888662500000000 else 936540175898473089165250000000000
    | 9 => if f == 2 then 881974864839957224509137500000000 else 885535339191070671273437500000000
    | 10 => if f == 2 then 830396636935164734748625000000000 else 834293295022403277005287500000000
    | 11 => if f == 2 then 778775576099321570513962500000000 else 782737414409567618924650000000000
    | 12 => if f == 2 then 727092065661942375564400000000000 else 730779608209139015321250000000000
    | 13 => if f == 2 then 675330687185454006755475000000000 else 678329295081106325243637500000000
    | 14 => if f == 2 then 623476155193115430514587500000000 else 625312880710882083019425000000000
    | 15 => if f == 2 then 571666500739895347841150000000000 else 571709417917174201038137500000000
    | 16 => match f with | 0 => 511881103549379821031775000000000 | 1 => 517608098692810654482975000000000 | _ => 517608098692810654482962500000000
    | 17 => 453743736520927578455340234375000
    | 18 => match f with | 0 => 106110021535850333702162500000000 | 1 => 274821997398764663706725000000000 | _ => 274821997398764663706712500000000
    | 19 => if f == 2 then 0 else -142451112029050332372400000000000
    | 20 => if f == 2 then 0 else -320250408251124310090275000000000
    | _ => 0
  | 19 => match h with
    | 0 => if f == 2 then 0 else 1416788140832777834824887500000000
    | 1 => if f == 2 then 1366348562610159998595150000000000 else 1366365586635222656698362500000000
    | 2 => if f == 2 then 1315869524115305865369450000000000 else 1315939199507214445135750000000000
    | 3 => if f == 2 then 1265317382177945252082812500000000 else 1265506794862819230848600000000000
    | 4 => if f == 2 then 1214654611958927163907512500000000 else 1215064978859503544802125000000000
    | 5 => if f == 2 then 1163850969976146505193887500000000 else 1164608506983083516014937500000000
    | 6 => if f == 2 then 1112893874666896485541650000000000 else 1114129324859983655201325000000000
    | 7 => if f == 2 then 1061793043327835390040025000000000 else 1063615152673240861912687500000000
    | 8 => if f == 2 then 1010577201973887693878900000000000 else 1013047430959576716002937500000000
    | 9 => if f == 2 then 959285505920216077222050000000000 else 962398405444071762675625000000000
    | 10 => if f == 2 then 907955637028817654061562500000000 else 911627115941656764126212500000000
    | 11 => if f == 2 then 856609321446512517019275000000000 else 860674123710210524329712500000000
    | 12 => if f == 2 then 805239521675491981810275000000000 else 809455077901188050437625000000000
    | 13 => if f == 2 then 753807089697477315006675000000000 else 757853916636442688579937500000000
    | 14 => if f == 2 then 702262211161574424057700000000000 else 705718074901443905991350000000000
    | 15 => if f == 2 then 650531660140197283765087500000000 else 652861396753719520870837500000000
    | 16 => if f == 2 then 598662006178096630383875000000000 else 599087154092058184896425000000000
    | 17 => match f with | 0 => 538555164133618157985525000000000 | 1 => 544256686419289241997687500000000 | _ => 544256686419289241997687500000000
    | 18 => match f with | 0 => 478951721883201332813987500000000 | 1 => 478951721883201332814000000000000 | _ => 478951721883201332813987500000000
    | 19 => match f with | 0 => 124247832304060634204412500000000 | 1 => 296494895464006691137162500000000 | _ => 296494895464006691137150000000000
    | 20 => if f == 2 then 0 else -129026750990215667774400000000000
    | _ => 0
  | 20 => match h with
    | 0 => if f == 2 then 0 else 1492421972129110602014637500000000
    | 1 => if f == 2 then 1442000896984341717389412500000000 else 1442005167327234974042250000000000
    | 2 => if f == 2 then 1391565790386410542997200000000000 else 1391587806473807266566450000000000
    | 3 => if f == 2 then 1341098177976130688747000000000000 else 1341169518867792759918287500000000
    | 4 => if f == 2 then 1290572515562137635263212500000000 else 1290749686674133587982862500000000
    | 5 => if f == 2 then 1239962554473533135000362500000000 else 1240327280167733307235312500000000
    | 6 => if f == 2 then 1189250108904397001841975000000000 else 1189900583140097845134237500000000
    | 7 => if f == 2 then 1138432125385734389517762500000000 else 1139466735243737080777287500000000
    | 8 => if f == 2 then 1087522726817876613583587500000000 else 1089020969232834145993887500000000
    | 9 => if f == 2 then 1036549343633244069303787500000000 else 1038555339697694260499712500000000
    | 10 => if f == 2 then 985545825854806399840825000000000 else 988056604288826123820937500000000
    | 11 => if f == 2 then 934543111666766470334475000000000 else 937502692423744235167812500000000
    | 12 => if f == 2 then 883557465044755474547050000000000 else 886856819798306093224112500000000
    | 13 => if f == 2 then 832579507877370829086212500000000 else 836057679238940862462787500000000
    | 14 => if f == 2 then 781568523583944964104712500000000 else 785003092123030483672087500000000
    | 15 => if f == 2 then 730461682376410753521225000000000 else 733522760746211524832425000000000
    | 16 => if f == 2 then 679127993919136233716900000000000 else 681332855601211599244500000000000
    | 17 => if f == 2 then 627471497450882467632737500000000 else 627960327509243395742787500000000
    | 18 => match f with | 0 => 566719706863312607128562500000000 | 1 => 572616761172328062384775000000000 | _ => 572616761172328062384762500000000
    | 19 => 504159707245475087172600244140625
    | 20 => match f with | 0 => 152141895121703721442987500000000 | 1 => 329117934000610117555112500000000 | _ => 329117934000610117555100000000000
    | _ => 0
  | _ => 0
private def cert_2_5_1_2CoreUQ (a h f : Nat) : UQ := ⟨cert_2_5_1_2Num a h f, cert_2_5_1_2Den⟩

private def cert_2_5_1_2Params : CertParams :=
  ⟨⟨2, 5⟩, ⟨1, 2⟩, ⟨114592023457, 200000000000⟩, ⟨59297016080517633001474632609, 115292150460684697600000000000⟩,
   ⟨3, 5⟩, ⟨2, 3⟩, ⟨85407976543, 40000000000⟩, ⟨85407976543, 200000000000⟩,
   ⟨3, 10⟩, ⟨3, 10⟩, 20, 59029581035870565171200000000000⟩

private theorem cert_2_5_1_2_chk : checkCertUQ cert_2_5_1_2Params cert_2_5_1_2CoreUQ = true := by decide +kernel

/-- Global upper bound at (2/5, 1/2): global infinite-state upper bound and asymptotic UpperRate. -/
theorem cert_2_5_1_2_global :
    (∀ r w, Policy (2 / 5 : Rat) (1 / 2 : Rat) 0 0 0 r w → r ≤ (114592023457 / 200000000000 : Rat) * w) ∧
    (∀ R W : Nat → Rat, (∀ n, Policy (2 / 5 : Rat) (1 / 2 : Rat) 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W (114592023457 / 200000000000 : Rat)) := by
  have h := (cert_uq_sound cert_2_5_1_2Params cert_2_5_1_2CoreUQ (fun _ _ _ => rfl) cert_2_5_1_2_chk).2
  have hα : cert_2_5_1_2Params.α.toRat = (2 / 5 : Rat) := by decide +kernel
  have hγ : cert_2_5_1_2Params.γ.toRat = (1 / 2 : Rat) := by decide +kernel
  have hρ : cert_2_5_1_2Params.ρ.toRat = (114592023457 / 200000000000 : Rat) := by decide +kernel
  rw [hα, hγ, hρ] at h
  exact h

private def cert_9_20_0_1Den : Nat := 295147905179352825856000000000000
private def cert_9_20_0_1Num (a h f : Nat) : Int :=
  match a with
  | 0 => match h with
    | 0 => 0
    | 1 => if f == 2 then 0 else -199560470229562044126706790301696
    | 2 => if f == 2 then 0 else -399120940459124088253413580603392
    | 3 => if f == 2 then 0 else -598681410688686132380120370905088
    | 4 => if f == 2 then 0 else -798241880918248176506827161206784
    | 5 => if f == 2 then 0 else -997802351147810220633533951508480
    | 6 => if f == 2 then 0 else -1197362821377372264760240741810176
    | 7 => if f == 2 then 0 else -1396923291606934308886947532111872
    | 8 => if f == 2 then 0 else -1596483761836496353013654322413568
    | 9 => if f == 2 then 0 else -1796044232066058397140361112715264
    | 10 => if f == 2 then 0 else -1995604702295620441267067903016960
    | 11 => if f == 2 then 0 else -2195165172525182485393774693318656
    | 12 => if f == 2 then 0 else -2394725642754744529520481483620352
    | 13 => if f == 2 then 0 else -2594286112984306573647188273922048
    | 14 => if f == 2 then 0 else -2793846583213868617773895064223744
    | 15 => if f == 2 then 0 else -2993407053443430661900601854525440
    | 16 => if f == 2 then 0 else -3192967523672992706027308644827136
    | 17 => if f == 2 then 0 else -3392527993902554750154015435128832
    | 18 => if f == 2 then 0 else -3592088464132116794280722225430528
    | 19 => if f == 2 then 0 else -3791648934361678838407429015732224
    | 20 => if f == 2 then 0 else -3991209404591240882534135806033920
    | 21 => if f == 2 then 0 else -4190769874820802926660842596335616
    | 22 => if f == 2 then 0 else -4390330345050364970787549386637312
    | _ => 0
  | 1 => match h with
    | 0 => if f == 2 then 0 else 243907241387567444679062500000000
    | 1 => match f with | 0 => -103111871841828967741000000000000 | 1 => -103111871841828967740937500000000 | _ => -103111871841828967741000000000000
    | 2 => if f == 2 then 0 else -393574674691678741427312500000000
    | 3 => if f == 2 then 0 else -598681410688686132380120361328125
    | 4 => if f == 2 then 0 else -798241880918248176506827148437500
    | 5 => if f == 2 then 0 else -997802351147810220633533935546875
    | 6 => if f == 2 then 0 else -1197362821377372264760240722656250
    | 7 => if f == 2 then 0 else -1396923291606934308886947509765625
    | 8 => if f == 2 then 0 else -1596483761836496353013654296875000
    | 9 => if f == 2 then 0 else -1796044232066058397140361083984375
    | 10 => if f == 2 then 0 else -1995604702295620441267067871093750
    | 11 => if f == 2 then 0 else -2195165172525182485393774658203125
    | 12 => if f == 2 then 0 else -2394725642754744529520481445312500
    | 13 => if f == 2 then 0 else -2594286112984306573647188232421875
    | 14 => if f == 2 then 0 else -2793846583213868617773895019531250
    | 15 => if f == 2 then 0 else -2993407053443430661900601806640625
    | 16 => if f == 2 then 0 else -3192967523672992706027308593750000
    | 17 => if f == 2 then 0 else -3392527993902554750154015380859375
    | 18 => if f == 2 then 0 else -3592088464132116794280722167968750
    | 19 => if f == 2 then 0 else -3791648934361678838407428955078125
    | 20 => if f == 2 then 0 else -3991209404591240882534135742187500
    | 21 => if f == 2 then 0 else -4190769874820802926660842529296875
    | 22 => if f == 2 then 0 else -4390330345050364970787549316406250
    | _ => 0
  | 2 => match h with
    | 0 => if f == 2 then 0 else 668041713112385282081125000000000
    | 1 => match f with | 0 => 251898220530209644542125000000000 | 1 => 251898220530209644542187500000000 | _ => 251898220530209644542125000000000
    | 2 => match f with | 0 => -142888664028669708040750000000000 | 1 => -142888664028669708040687500000000 | _ => -142888664028669708040750000000000
    | 3 => if f == 2 then 0 else -501464210588831168881687500000000
    | 4 => if f == 2 then 0 else -798241880918248176506827148437500
    | 5 => if f == 2 then 0 else -997802351147810220633533935546875
    | 6 => if f == 2 then 0 else -1197362821377372264760240722656250
    | 7 => if f == 2 then 0 else -1396923291606934308886947509765625
    | 8 => if f == 2 then 0 else -1596483761836496353013654296875000
    | 9 => if f == 2 then 0 else -1796044232066058397140361083984375
    | 10 => if f == 2 then 0 else -1995604702295620441267067871093750
    | 11 => if f == 2 then 0 else -2195165172525182485393774658203125
    | 12 => if f == 2 then 0 else -2394725642754744529520481445312500
    | 13 => if f == 2 then 0 else -2594286112984306573647188232421875
    | 14 => if f == 2 then 0 else -2793846583213868617773895019531250
    | 15 => if f == 2 then 0 else -2993407053443430661900601806640625
    | 16 => if f == 2 then 0 else -3192967523672992706027308593750000
    | 17 => if f == 2 then 0 else -3392527993902554750154015380859375
    | 18 => if f == 2 then 0 else -3592088464132116794280722167968750
    | 19 => if f == 2 then 0 else -3791648934361678838407428955078125
    | 20 => if f == 2 then 0 else -3991209404591240882534135742187500
    | 21 => if f == 2 then 0 else -4190769874820802926660842529296875
    | 22 => if f == 2 then 0 else -4390330345050364970787549316406250
    | _ => 0
  | 3 => match h with
    | 0 => if f == 2 then 0 else 1176661537379488839073062500000000
    | 1 => match f with | 0 => 734415523879951075476500000000000 | 1 => 734415523879951075476562500000000 | _ => 734415523879951075476500000000000
    | 2 => match f with | 0 => 295370337322638744098062500000000 | 1 => 295370337322638744098125000000000 | _ => 295370337322638744098062500000000
    | 3 => match f with | 0 => -138735946852877048451062500000000 | 1 => -138735946852877048451000000000000 | _ => -138735946852877048451062500000000
    | 4 => if f == 2 then 0 else -565078781386364464661562500000000
    | 5 => if f == 2 then 0 else -930966647945166128411375000000000
    | 6 => if f == 2 then 0 else -1197362821377372264760240722656250
    | 7 => if f == 2 then 0 else -1396923291606934308886947509765625
    | 8 => if f == 2 then 0 else -1596483761836496353013654296875000
    | 9 => if f == 2 then 0 else -1796044232066058397140361083984375
    | 10 => if f == 2 then 0 else -1995604702295620441267067871093750
    | 11 => if f == 2 then 0 else -2195165172525182485393774658203125
    | 12 => if f == 2 then 0 else -2394725642754744529520481445312500
    | 13 => if f == 2 then 0 else -2594286112984306573647188232421875
    | 14 => if f == 2 then 0 else -2793846583213868617773895019531250
    | 15 => if f == 2 then 0 else -2993407053443430661900601806640625
    | 16 => if f == 2 then 0 else -3192967523672992706027308593750000
    | 17 => if f == 2 then 0 else -3392527993902554750154015380859375
    | 18 => if f == 2 then 0 else -3592088464132116794280722167968750
    | 19 => if f == 2 then 0 else -3791648934361678838407428955078125
    | 20 => if f == 2 then 0 else -3991209404591240882534135742187500
    | 21 => if f == 2 then 0 else -4190769874820802926660842529296875
    | 22 => if f == 2 then 0 else -4390330345050364970787549316406250
    | _ => 0
  | 4 => match h with
    | 0 => if f == 2 then 0 else 1717184442767812772357500000000000
    | 1 => match f with | 0 => 1271026307449999480494437500000000 | 1 => 1271026307449999480494500000000000 | _ => 1271026307449999480494437500000000
    | 2 => match f with | 0 => 825944684648269157213375000000000 | 1 => 825944684648269157213437500000000 | _ => 825944684648269157213375000000000
    | 3 => 382349739799163126917172851562500
    | 4 => match f with | 0 => -117882500036717986745312500000000 | 1 => -117882500036717986745250000000000 | _ => -117882500036717986745312500000000
    | 5 => if f == 2 then 0 else -605371324861358628429562500000000
    | 6 => if f == 2 then 0 else -1033195863195450159757000000000000
    | 7 => if f == 2 then 0 else -1371918648560795859510875000000000
    | 8 => if f == 2 then 0 else -1596483761836496353013654296875000
    | 9 => if f == 2 then 0 else -1796044232066058397140361083984375
    | 10 => if f == 2 then 0 else -1995604702295620441267067871093750
    | 11 => if f == 2 then 0 else -2195165172525182485393774658203125
    | 12 => if f == 2 then 0 else -2394725642754744529520481445312500
    | 13 => if f == 2 then 0 else -2594286112984306573647188232421875
    | 14 => if f == 2 then 0 else -2793846583213868617773895019531250
    | 15 => if f == 2 then 0 else -2993407053443430661900601806640625
    | 16 => if f == 2 then 0 else -3192967523672992706027308593750000
    | 17 => if f == 2 then 0 else -3392527993902554750154015380859375
    | 18 => if f == 2 then 0 else -3592088464132116794280722167968750
    | 19 => if f == 2 then 0 else -3791648934361678838407428955078125
    | 20 => if f == 2 then 0 else -3991209404591240882534135742187500
    | 21 => if f == 2 then 0 else -4190769874820802926660842529296875
    | 22 => if f == 2 then 0 else -4390330345050364970787549316406250
    | _ => 0
  | 5 => match h with
    | 0 => if f == 2 then 0 else 2262488830378473462412187500000000
    | 1 => match f with | 0 => 1815014957541003208948812500000000 | 1 => 1815014957541003208948875000000000 | _ => 1815014957541003208948812500000000
    | 2 => match f with | 0 => 1368116283908287638686312500000000 | 1 => 1368116283908287638686375000000000 | _ => 1368116283908287638686312500000000
    | 3 => match f with | 0 => 922270469233685185361625000000000 | 1 => 922270469233685185361687500000000 | _ => 922270469233685185361625000000000
    | 4 => 477937174748953908646466064453125
    | 5 => match f with | 0 => -82474666897468979029437500000000 | 1 => -82474666897468979029375000000000 | _ => -82474666897468979029437500000000
    | 6 => if f == 2 then 0 else -619201347748916526724687500000000
    | 7 => if f == 2 then 0 else -1097450176779384145229812500000000
    | 8 => if f == 2 then 0 else -1495863331130835041080250000000000
    | 9 => if f == 2 then 0 else -1796044232066058397140361083984375
    | 10 => if f == 2 then 0 else -1995604702295620441267067871093750
    | 11 => if f == 2 then 0 else -2195165172525182485393774658203125
    | 12 => if f == 2 then 0 else -2394725642754744529520481445312500
    | 13 => if f == 2 then 0 else -2594286112984306573647188232421875
    | 14 => if f == 2 then 0 else -2793846583213868617773895019531250
    | 15 => if f == 2 then 0 else -2993407053443430661900601806640625
    | 16 => if f == 2 then 0 else -3192967523672992706027308593750000
    | 17 => if f == 2 then 0 else -3392527993902554750154015380859375
    | 18 => if f == 2 then 0 else -3592088464132116794280722167968750
    | 19 => if f == 2 then 0 else -3791648934361678838407428955078125
    | 20 => if f == 2 then 0 else -3991209404591240882534135742187500
    | 21 => if f == 2 then 0 else -4190769874820802926660842529296875
    | 22 => if f == 2 then 0 else -4390330345050364970787549316406250
    | _ => 0
  | 6 => match h with
    | 0 => if f == 2 then 0 else 2809401341624270438867187500000000
    | 1 => match f with | 0 => 2361224447536544461491687500000000 | 1 => 2361224447536544461491750000000000 | _ => 2361224447536544461491687500000000
    | 2 => match f with | 0 => 1913038946288357303860750000000000 | 1 => 1913038946288357303860812500000000 | _ => 1913038946288357303860750000000000
    | 3 => match f with | 0 => 1465344495826134523568875000000000 | 1 => 1465344495826134523568937500000000 | _ => 1465344495826134523568875000000000
    | 4 => match f with | 0 => 1018667638271607550465250000000000 | 1 => 1018667638271607550465312500000000 | _ => 1018667638271607550465250000000000
    | 5 => 573524609698744690375759277343750
    | 6 => match f with | 0 => -34675001156122770774125000000000 | 1 => -34675001156122770774062500000000 | _ => -34675001156122770774125000000000
    | 7 => if f == 2 then 0 else -610500765905388605857187500000000
    | 8 => if f == 2 then 0 else -1128975563321117605895875000000000
    | 9 => if f == 2 then 0 else -1575275071501420476782687500000000
    | 10 => if f == 2 then 0 else -1936149052503477963567125000000000
    | 11 => if f == 2 then 0 else -2195165172525182485393774658203125
    | 12 => if f == 2 then 0 else -2394725642754744529520481445312500
    | 13 => if f == 2 then 0 else -2594286112984306573647188232421875
    | 14 => if f == 2 then 0 else -2793846583213868617773895019531250
    | 15 => if f == 2 then 0 else -2993407053443430661900601806640625
    | 16 => if f == 2 then 0 else -3192967523672992706027308593750000
    | 17 => if f == 2 then 0 else -3392527993902554750154015380859375
    | 18 => if f == 2 then 0 else -3592088464132116794280722167968750
    | 19 => if f == 2 then 0 else -3791648934361678838407428955078125
    | 20 => if f == 2 then 0 else -3991209404591240882534135742187500
    | 21 => if f == 2 then 0 else -4190769874820802926660842529296875
    | 22 => if f == 2 then 0 else -4348533590310095944288375000000000
    | _ => 0
  | 7 => match h with
    | 0 => if f == 2 then 0 else 3357173101064824411214937500000000
    | 1 => match f with | 0 => 2909006726839884320818312500000000 | 1 => 2909006726839884320818375000000000 | _ => 2909006726839884320818312500000000
    | 2 => 2460221052408851813106187500000000
    | 3 => match f with | 0 => 2011282877281667490695312500000000 | 1 => 2011282877281667490695375000000000 | _ => 2011282877281667490695312500000000
    | 4 => match f with | 0 => 1562731339860662157241125000000000 | 1 => 1562731339860662157241187500000000 | _ => 1562731339860662157241125000000000
    | 5 => match f with | 0 => 1115147342189036440596000000000000 | 1 => 1115147342189036440596062500000000 | _ => 1115147342189036440596000000000000
    | 6 => 669112044648535472105052490234375
    | 7 => match f with | 0 => 23190653158280171967750000000000 | 1 => 23190653158280171967812500000000 | _ => 23190653158280171967750000000000
    | 8 => if f == 2 then 0 else -583498386656302985923250000000000
    | 9 => if f == 2 then 0 else -1134206872498905770712937500000000
    | 10 => if f == 2 then 0 else -1619573794699172436890250000000000
    | 11 => if f == 2 then 0 else -2031835544005621503709500000000000
    | 12 => if f == 2 then 0 else -2361562239088622775725250000000000
    | 13 => if f == 2 then 0 else -2594286112984306573647188232421875
    | 14 => if f == 2 then 0 else -2793846583213868617773895019531250
    | 15 => if f == 2 then 0 else -2993407053443430661900601806640625
    | 16 => if f == 2 then 0 else -3192967523672992706027308593750000
    | 17 => if f == 2 then 0 else -3392527993902554750154015380859375
    | 18 => if f == 2 then 0 else -3592088464132116794280722167968750
    | 19 => if f == 2 then 0 else -3791648934361678838407428955078125
    | 20 => if f == 2 then 0 else -3991209404591240882534135742187500
    | 21 => if f == 2 then 0 else -4190769874820802926660842529296875
    | 22 => if f == 2 then 0 else -4294899026964657702969125000000000
    | _ => 0
  | 8 => match h with
    | 0 => if f == 2 then 0 else 3904932002895306743921687500000000
    | 1 => match f with | 0 => 3457522551144479608021937500000000 | 1 => 3457522551144479608022000000000000 | _ => 3457522551144479608021937500000000
    | 2 => match f with | 0 => 3008923266453188207163750000000000 | 1 => 3008923266453188207163812500000000 | _ => 3008923266453188207163750000000000
    | 3 => match f with | 0 => 2559512534129562898250312500000000 | 1 => 2559512534129562898250375000000000 | _ => 2559512534129562898250312500000000
    | 4 => 2109778448125982477585062500000000
    | 5 => 1660301594738537624307125000000000
    | 6 => match f with | 0 => 1211723279742271200352375000000000 | 1 => 1211723279742271200352437500000000 | _ => 1211723279742271200352375000000000
    | 7 => 764699479598326253834345703125000
    | 8 => match f with | 0 => 89589762706878195486250000000000 | 1 => 89589762706878195486312500000000 | _ => 89589762706878195486250000000000
    | 9 => if f == 2 then 0 else -540980634254135400940812500000000
    | 10 => if f == 2 then 0 else -1115698323324623577444625000000000
    | 11 => if f == 2 then 0 else -1628836250015286615690437500000000
    | 12 => if f == 2 then 0 else -2077121948771675911598625000000000
    | 13 => if f == 2 then 0 else -2457828005514609082897500000000000
    | 14 => if f == 2 then 0 else -2766457451485636846818125000000000
    | 15 => if f == 2 then 0 else -2993407053443430661900601806640625
    | 16 => if f == 2 then 0 else -3192967523672992706027308593750000
    | 17 => if f == 2 then 0 else -3392527993902554750154015380859375
    | 18 => if f == 2 then 0 else -3592088464132116794280722167968750
    | 19 => if f == 2 then 0 else -3791648934361678838407428955078125
    | 20 => if f == 2 then 0 else -3991209404591240882534135742187500
    | 21 => if f == 2 then 0 else -4149245790224361342108812500000000
    | 22 => if f == 2 then 0 else -4229346130754034391519312500000000
    | _ => 0
  | 9 => match h with
    | 0 => if f == 2 then 0 else 4451765777257428798910062500000000
    | 1 => match f with | 0 => 4005810565767169097959437500000000 | 1 => 4005810565767169097959500000000000 | _ => 4005810565767169097959437500000000
    | 2 => match f with | 0 => 3558203050404285806946562500000000 | 1 => 3558203050404285806946625000000000 | _ => 3558203050404285806946562500000000
    | 3 => match f with | 0 => 3109187528133938967952125000000000 | 1 => 3109187528133938967952187500000000 | _ => 3109187528133938967952125000000000
    | 4 => match f with | 0 => 2659139046710637298258000000000000 | 1 => 2659139046710637298258062500000000 | _ => 2659139046710637298258000000000000
    | 5 => match f with | 0 => 2208563979733974364696062500000000 | 1 => 2208563979733974364696125000000000 | _ => 2208563979733974364696062500000000
    | 6 => match f with | 0 => 1758085702140426134985375000000000 | 1 => 1758085702140426134985437500000000 | _ => 1758085702140426134985375000000000
    | 7 => match f with | 0 => 1308412493978380592212812500000000 | 1 => 1308412493978380592212875000000000 | _ => 1308412493978380592212812500000000
    | 8 => 860286914548117035563638916015625
    | 9 => match f with | 0 => 161452096832016814785875000000000 | 1 => 161452096832016814785937500000000 | _ => 161452096832016814785875000000000
    | 10 => if f == 2 then 0 else -488529746258257641810937500000000
    | 11 => if f == 2 then 0 else -1080931507090810809580562500000000
    | 12 => if f == 2 then 0 else -1611814546085868702233437500000000
    | 13 => if f == 2 then 0 else -2080614238216686260328000000000000
    | 14 => if f == 2 then 0 else -2489074604648333295050812500000000
    | 15 => if f == 2 then 0 else -2840412746983487233401500000000000
    | 16 => if f == 2 then 0 else -3138640085942749666136687500000000
    | 17 => if f == 2 then 0 else -3387954395436799785693375000000000
    | 18 => if f == 2 then 0 else -3592088464132116794280722167968750
    | 19 => if f == 2 then 0 else -3786499563057858528622687500000000
    | 20 => if f == 2 then 0 else -3931898104604046245284312500000000
    | 21 => if f == 2 then 0 else -4051345374021427615051687500000000
    | 22 => if f == 2 then 0 else -4149226944250732035910937500000000
    | _ => 0
  | 10 => match h with
    | 0 => if f == 2 then 0 else 4996822146856635100071687500000000
    | 1 => match f with | 0 => 4552886417877359786975000000000000 | 1 => 4552886417877359786975062500000000 | _ => 4552886417877359786975000000000000
    | 2 => match f with | 0 => 4106999799845820832383937500000000 | 1 => 4106999799845820832384000000000000 | _ => 4106999799845820832383937500000000
    | 3 => match f with | 0 => 3659246783206863230911437500000000 | 1 => 3659246783206863230911500000000000 | _ => 3659246783206863230911437500000000
    | 4 => match f with | 0 => 3209841906348780883722312500000000 | 1 => 3209841906348780883722375000000000 | _ => 3209841906348780883722312500000000
    | 5 => match f with | 0 => 2759148541237199978786625000000000 | 1 => 2759148541237199978786687500000000 | _ => 2759148541237199978786625000000000
    | 6 => match f with | 0 => 2307686289894037353929500000000000 | 1 => 2307686289894037353929562500000000 | _ => 2307686289894037353929500000000000
    | 7 => 1856121535504258272561750000000000
    | 8 => match f with | 0 => 1405236493783747816289125000000000 | 1 => 1405236493783747816289187500000000 | _ => 1405236493783747816289125000000000
    | 9 => 955874349497907817292932128906250
    | 10 => match f with | 0 => 235516850314862896574000000000000 | 1 => 235516850314862896574062500000000 | _ => 235516850314862896574000000000000
    | 11 => if f == 2 then 0 else -432074459430184496338312500000000
    | 12 => if f == 2 then 0 else -1038837144592647242340250000000000
    | 13 => if f == 2 then 0 else -1581384901466895440111437500000000
    | 14 => if f == 2 then 0 else -2059661319572034037066812500000000
    | 15 => if f == 2 then 0 else -2475912666033277593392000000000000
    | 16 => if f == 2 then 0 else -2833922596561132853345312500000000
    | 17 => if f == 2 then 0 else -3138457200364745664086687500000000
    | 18 => if f == 2 then 0 else -3394867002154160876312500000000000
    | 19 => if f == 2 then 0 else -3608790234501406874925250000000000
    | 20 => if f == 2 then 0 else -3785906997538357904457687500000000
    | 21 => if f == 2 then 0 else -3931712343741166656223812500000000
    | 22 => if f == 2 then 0 else -4051305760694136619913812500000000
    | _ => 0
  | 11 => match h with
    | 0 => if f == 2 then 0 else 5539410260053527149411875000000000
    | 1 => match f with | 0 => 5097858951027018509252750000000000 | 1 => 5097858951027018509252812500000000 | _ => 5097858951027018509252750000000000
    | 2 => match f with | 0 => 4654253486848991234183500000000000 | 1 => 4654253486848991234183562500000000 | _ => 4654253486848991234183500000000000
    | 3 => match f with | 0 => 4208519410477852766364625000000000 | 1 => 4208519410477852766364687500000000 | _ => 4208519410477852766364625000000000
    | 4 => match f with | 0 => 3760689352596268656421312500000000 | 1 => 3760689352596268656421375000000000 | _ => 3760689352596268656421312500000000
    | 5 => match f with | 0 => 3310935737323287631389500000000000 | 1 => 3310935737323287631389562500000000 | _ => 3310935737323287631389500000000000
    | 6 => match f with | 0 => 2859598767481545120045437500000000 | 1 => 2859598767481545120045500000000000 | _ => 2859598767481545120045437500000000
    | 7 => match f with | 0 => 2407203253162659941339250000000000 | 1 => 2407203253162659941339312500000000 | _ => 2407203253162659941339250000000000
    | 8 => 1954456892355330037284375000000000
    | 9 => match f with | 0 => 1502222870792372552996812500000000 | 1 => 1502222870792372552996875000000000 | _ => 1502222870792372552996812500000000
    | 10 => 1051461784447698599022225341796875
    | 11 => match f with | 0 => 309524377990603304330562500000000 | 1 => 309524377990603304330625000000000 | _ => 309524377990603304330562500000000
    | 12 => if f == 2 then 0 else -375723219524121667286625000000000
    | 13 => if f == 2 then 0 else -996824834893948266054875000000000
    | 14 => if f == 2 then 0 else -1550909673897180801558250000000000
    | 15 => if f == 2 then 0 else -2038344973165898942338000000000000
    | 16 => if f == 2 then 0 else -2461713636356717195772687500000000
    | 17 => if f == 2 then 0 else -2825067442622127071366437500000000
    | 18 => if f == 2 then 0 else -3133405273729749100230437500000000
    | 19 => if f == 2 then 0 else -3392314190789577838830125000000000
    | 20 => if f == 2 then 0 else -3607700463290480541188187500000000
    | 21 => if f == 2 then 0 else -3785542611909758922825125000000000
    | 22 => if f == 2 then 0 else -3931629351045203251650125000000000
    | _ => 0
  | 12 => match h with
    | 0 => if f == 2 then 0 else 6079084082197037709606125000000000
    | 1 => match f with | 0 => 5640043407244607401003875000000000 | 1 => 5640043407244607401003937500000000 | _ => 5640043407244607401003875000000000
    | 2 => match f with | 0 => 5199039580191493805961875000000000 | 1 => 5199039580191493805961937500000000 | _ => 5199039580191493805961875000000000
    | 3 => match f with | 0 => 4755867258999788900739562500000000 | 1 => 4755867258999788900739625000000000 | _ => 4755867258999788900739562500000000
    | 4 => match f with | 0 => 4310388215707689909237812500000000 | 1 => 4310388215707689909237875000000000 | _ => 4310388215707689909237812500000000
    | 5 => match f with | 0 => 3862569811574306256365312500000000 | 1 => 3862569811574306256365375000000000 | _ => 3862569811574306256365312500000000
    | 6 => match f with | 0 => 3412526618315738116241687500000000 | 1 => 3412526618315738116241750000000000 | _ => 3412526618315738116241687500000000
    | 7 => match f with | 0 => 2960559916371618712961687500000000 | 1 => 2960559916371618712961750000000000 | _ => 2960559916371618712961687500000000
    | 8 => match f with | 0 => 2507187363154500295857875000000000 | 1 => 2507187363154500295857937500000000 | _ => 2507187363154500295857875000000000
    | 9 => 2053153087435862941187937500000000
    | 10 => match f with | 0 => 1599407692370607903432250000000000 | 1 => 1599407692370607903432312500000000 | _ => 1599407692370607903432250000000000
    | 11 => 1147049219397489380751518554687500
    | 12 => match f with | 0 => 383400977038999731207812500000000 | 1 => 383400977038999731207875000000000 | _ => 383400977038999731207812500000000
    | 13 => if f == 2 then 0 else -319610031667775167106500000000000
    | 14 => if f == 2 then 0 else -955155419235414185049875000000000
    | 15 => if f == 2 then 0 else -1520894384821565521473500000000000
    | 16 => if f == 2 then 0 else -2017614539810105125602562500000000
    | 17 => if f == 2 then 0 else -2448210093490589036088250000000000
    | 18 => if f == 2 then 0 else -2816961041767736197497500000000000
    | 19 => if f == 2 then 0 else -3129064302177363424837062500000000
    | 20 => if f == 2 then 0 else -3390337837200251408076500000000000
    | 21 => if f == 2 then 0 else -3606992152966438076483562500000000
    | 22 => if f == 2 then 0 else -3785369376852593150092000000000000
    | _ => 0
  | 13 => match h with
    | 0 => if f == 2 then 0 else 6615689351583341420119812500000000
    | 1 => match f with | 0 => 6179048084753968461610562500000000 | 1 => 6179048084753968461610625000000000 | _ => 6179048084753968461610562500000000
    | 2 => match f with | 0 => 5740694639425799801233375000000000 | 1 => 5740694639425799801233437500000000 | _ => 5740694639425799801233375000000000
    | 3 => match f with | 0 => 5300341645245687668130312500000000 | 1 => 5300341645245687668130375000000000 | _ => 5300341645245687668130312500000000
    | 4 => match f with | 0 => 4857721820759603262748437500000000 | 1 => 4857721820759603262748500000000000 | _ => 4857721820759603262748437500000000
    | 5 => match f with | 0 => 4412622603334778427627312500000000 | 1 => 4412622603334778427627375000000000 | _ => 4412622603334778427627312500000000
    | 6 => match f with | 0 => 3964930365136328498028125000000000 | 1 => 3964930365136328498028187500000000 | _ => 3964930365136328498028125000000000
    | 7 => match f with | 0 => 3514681925859207889421687500000000 | 1 => 3514681925859207889421750000000000 | _ => 3514681925859207889421687500000000
    | 8 => match f with | 0 => 3062118144588390396009812500000000 | 1 => 3062118144588390396009875000000000 | _ => 3062118144588390396009812500000000
    | 9 => match f with | 0 => 2607730792515619098444687500000000 | 1 => 2607730792515619098444750000000000 | _ => 2607730792515619098444687500000000
    | 10 => match f with | 0 => 2152290270448863875597562500000000 | 1 => 2152290270448863875597625000000000 | _ => 2152290270448863875597562500000000
    | 11 => match f with | 0 => 1696839152288300063177312500000000 | 1 => 1696839152288300063177375000000000 | _ => 1696839152288300063177312500000000
    | 12 => 1242636654347280162480811767578125
    | 13 => 457167664248228077046312500000000
    | 14 => if f == 2 then 0 else -263696683519006996087812500000000
    | 15 => if f == 2 then 0 else -913791973168906005315875000000000
    | 16 => if f == 2 then 0 else -1491331085311735901675812500000000
    | 17 => if f == 2 then 0 else -1997514490040742505477062500000000
    | 18 => if f == 2 then 0 else -2435501501267080697416000000000000
    | 19 => if f == 2 then 0 else -2809729981593833667544500000000000
    | 20 => if f == 2 then 0 else -3125538117930467702245750000000000
    | 21 => if f == 2 then 0 else -3388975545994470764295562500000000
    | 22 => if f == 2 then 0 else -3606632059852927998033937500000000
    | _ => 0
  | 14 => match h with
    | 0 => if f == 2 then 0 else 7149362011041463924964250000000000
    | 1 => match f with | 0 => 6714813406821730157626937500000000 | 1 => 6714813406821730157627000000000000 | _ => 6714813406821730157626937500000000
    | 2 => match f with | 0 => 6278903854534825741692500000000000 | 1 => 6278903854534825741692562500000000 | _ => 6278903854534825741692500000000000
    | 3 => match f with | 0 => 5841321430728679719152375000000000 | 1 => 5841321430728679719152437500000000 | _ => 5841321430728679719152375000000000
    | 4 => match f with | 0 => 5401731975389944727896250000000000 | 1 => 5401731975389944727896312500000000 | _ => 5401731975389944727896250000000000
    | 5 => match f with | 0 => 4959802005577328341581687500000000 | 1 => 4959802005577328341581750000000000 | _ => 4959802005577328341581687500000000
    | 6 => match f with | 0 => 4515234013141698130769125000000000 | 1 => 4515234013141698130769187500000000 | _ => 4515234013141698130769125000000000
    | 7 => match f with | 0 => 4067815436301318159147062500000000 | 1 => 4067815436301318159147125000000000 | _ => 4067815436301318159147062500000000
    | 8 => match f with | 0 => 3617480463788444204144687500000000 | 1 => 3617480463788444204144750000000000 | _ => 3617480463788444204144687500000000
    | 9 => match f with | 0 => 3164380319486097704146500000000000 | 1 => 3164380319486097704146562500000000 | _ => 3164380319486097704146500000000000
    | 10 => match f with | 0 => 2708952748200664090777625000000000 | 1 => 2708952748200664090777687500000000 | _ => 2708952748200664090777625000000000
    | 11 => match f with | 0 => 2251975538660657719584000000000000 | 1 => 2251975538660657719584062500000000 | _ => 2251975538660657719584000000000000
    | 12 => match f with | 0 => 1794583341586513509252500000000000 | 1 => 1794583341586513509252562500000000 | _ => 1794583341586513509252500000000000
    | 13 => 1338224089297070944210104980468750
    | 14 => match f with | 0 => 530864226053091792968625000000000 | 1 => 530864226053091792968687500000000 | _ => 530864226053091792968625000000000
    | 15 => if f == 2 then 0 else -207910836105447243098375000000000
    | 16 => if f == 2 then 0 else -872662479531838941474437500000000
    | 17 => if f == 2 then 0 else -1462197031875218048662937500000000
    | 18 => if f == 2 then 0 else -1978111136423271511703562500000000
    | 19 => if f == 2 then 0 else -2423742259404614291798687500000000
    | 20 => if f == 2 then 0 else -2803559039185575070851625000000000
    | 21 => if f == 2 then 0 else -3122950917945245256393312500000000
    | 22 => if f == 2 then 0 else -3388230613920429787152312500000000
    | _ => 0
  | 15 => match h with
    | 0 => if f == 2 then 0 else 7680476971754471862820687500000000
    | 1 => match f with | 0 => 7247591748505724443768875000000000 | 1 => 7247591748505724443768937500000000 | _ => 7247591748505724443768875000000000
    | 2 => match f with | 0 => 6813726816964559769241375000000000 | 1 => 6813726816964559769241437500000000 | _ => 6813726816964559769241375000000000
    | 3 => match f with | 0 => 6378597431698244708465250000000000 | 1 => 6378597431698244708465312500000000 | _ => 6378597431698244708465250000000000
    | 4 => match f with | 0 => 5941868605160920311169375000000000 | 1 => 5941868605160920311169437500000000 | _ => 5941868605160920311169375000000000
    | 5 => match f with | 0 => 5503162885220876377019062500000000 | 1 => 5503162885220876377019125000000000 | _ => 5503162885220876377019062500000000
    | 6 => match f with | 0 => 5062078940391051429418125000000000 | 1 => 5062078940391051429418187500000000 | _ => 5062078940391051429418125000000000
    | 7 => match f with | 0 => 4618224847150386326371937500000000 | 1 => 4618224847150386326372000000000000 | _ => 4618224847150386326371937500000000
    | 8 => match f with | 0 => 4171269529046867704142187500000000 | 1 => 4171269529046867704142250000000000 | _ => 4171269529046867704142187500000000
    | 9 => match f with | 0 => 3721014017723849898263750000000000 | 1 => 3721014017723849898263812500000000 | _ => 3721014017723849898263750000000000
    | 10 => match f with | 0 => 3267480448749560766680687500000000 | 1 => 3267480448749560766680750000000000 | _ => 3267480448749560766680687500000000
    | 11 => match f with | 0 => 2811010446195722865544625000000000 | 1 => 2811010446195722865544687500000000 | _ => 2811010446195722865544625000000000
    | 12 => 2352355761051387755415375000000000
    | 13 => 1892733764472635442908062500000000
    | 14 => 1433811524246861725939398193359375
    | 15 => 604563394749031499361062500000000
    | 16 => if f == 2 then 0 else -152120248889931143799812500000000
    | 17 => if f == 2 then 0 else -831635348538708260502375000000000
    | 18 => if f == 2 then 0 else -1433450875001630336031875000000000
    | 19 => if f == 2 then 0 else -1959521750783440006289625000000000
    | 20 => if f == 2 then 0 else -2413191187368200399634125000000000
    | 21 => if f == 2 then 0 else -2798720178420019718799187500000000
    | 22 => if f == 2 then 0 else -3121418346324865992298250000000000
    | _ => 0
  | 16 => match h with
    | 0 => if f == 2 then 0 else 8209558911280718708328187500000000
    | 1 => match f with | 0 => 7777871109278259045968937500000000 | 1 => 7777871109278259045969000000000000 | _ => 7777871109278259045968937500000000
    | 2 => match f with | 0 => 7345551621178944843523125000000000 | 1 => 7345551621178944843523187500000000 | _ => 7345551621178944843523125000000000
    | 3 => match f with | 0 => 6912377108577196749604375000000000 | 1 => 6912377108577196749604437500000000 | _ => 6912377108577196749604375000000000
    | 4 => match f with | 0 => 6478064485087640675130625000000000 | 1 => 6478064485087640675130687500000000 | _ => 6478064485087640675130625000000000
    | 5 => match f with | 0 => 6042265484457329090753375000000000 | 1 => 6042265484457329090753437500000000 | _ => 6042265484457329090753375000000000
    | 6 => match f with | 0 => 5604567276574086555363250000000000 | 1 => 5604567276574086555363312500000000 | _ => 5604567276574086555363250000000000
    | 7 => match f with | 0 => 5164503569276909086874750000000000 | 1 => 5164503569276909086874812500000000 | _ => 5164503569276909086874750000000000
    | 8 => match f with | 0 => 4721581820663889466882312500000000 | 1 => 4721581820663889466882375000000000 | _ => 4721581820663889466882312500000000
    | 9 => match f with | 0 => 4275332824247981059087250000000000 | 1 => 4275332824247981059087312500000000 | _ => 4275332824247981059087250000000000
    | 10 => match f with | 0 => 3825388229648695979180062500000000 | 1 => 3825388229648695979180125000000000 | _ => 3825388229648695979180062500000000
    | 11 => match f with | 0 => 3371588394705465777924687500000000 | 1 => 3371588394705465777924750000000000 | _ => 3371588394705465777924687500000000
    | 12 => match f with | 0 => 2914115979092085026257562500000000 | 1 => 2914115979092085026257625000000000 | _ => 2914115979092085026257562500000000
    | 13 => match f with | 0 => 2453638724748581096980750000000000 | 1 => 2453638724748581096980812500000000 | _ => 2453638724748581096980750000000000
    | 14 => 1991427851466463984547937500000000
    | 15 => 1529398959196652507668691406250000
    | 16 => match f with | 0 => 678398206236351998836500000000000 | 1 => 678398206236351998836562500000000 | _ => 678398206236351998836500000000000
    | 17 => if f == 2 then 0 else -96083038417359057077562500000000
    | 18 => if f == 2 then 0 else -790475360157196294605875000000000
    | 19 => if f == 2 then 0 else -1405036883846510636646437500000000
    | 20 => if f == 2 then 0 else -1941989087193754565099125000000000
    | 21 => if f == 2 then 0 else -2404311306536318717856062500000000
    | 22 => if f == 2 then 0 else -2795587425904956209948250000000000
    | _ => 0
  | 17 => match h with
    | 0 => if f == 2 then 0 else 8737177335950391628989312500000000
    | 1 => match f with | 0 => 8306261594732976404513562500000000 | 1 => 8306261594732976404513625000000000 | _ => 8306261594732976404513562500000000
    | 2 => match f with | 0 => 7874987136581081402757000000000000 | 1 => 7874987136581081402757062500000000 | _ => 7874987136581081402757000000000000
    | 3 => match f with | 0 => 7443203648397765285072125000000000 | 1 => 7443203648397765285072187500000000 | _ => 7443203648397765285072125000000000
    | 4 => match f with | 0 => 7010707708080243722702562500000000 | 1 => 7010707708080243722702625000000000 | _ => 7010707708080243722702562500000000
    | 5 => match f with | 0 => 6577229960759069967341125000000000 | 1 => 6577229960759069967341187500000000 | _ => 6577229960759069967341125000000000
    | 6 => match f with | 0 => 6142422918826192350182250000000000 | 1 => 6142422918826192350182312500000000 | _ => 6142422918826192350182250000000000
    | 7 => match f with | 0 => 5705852373137266400198562500000000 | 1 => 5705852373137266400198625000000000 | _ => 5705852373137266400198562500000000
    | 8 => match f with | 0 => 5266997260727777520853812500000000 | 1 => 5266997260727777520853875000000000 | _ => 5266997260727777520853812500000000
    | 9 => match f with | 0 => 4825265106535996156751375000000000 | 1 => 4825265106535996156751437500000000 | _ => 4825265106535996156751375000000000
    | 10 => match f with | 0 => 4380032472357088447380812500000000 | 1 => 4380032472357088447380875000000000 | _ => 4380032472357088447380812500000000
    | 11 => match f with | 0 => 3930721347121820029962062500000000 | 1 => 3930721347121820029962125000000000 | _ => 3930721347121820029962062500000000
    | 12 => match f with | 0 => 3476921512178589828706750000000000 | 1 => 3476921512178589828706812500000000 | _ => 3476921512178589828706750000000000
    | 13 => match f with | 0 => 3018563125426724234398500000000000 | 1 => 3018563125426724234398562500000000 | _ => 3018563125426724234398500000000000
    | 14 => match f with | 0 => 2556129830907344678511375000000000 | 1 => 2556129830907344678511437500000000 | _ => 2556129830907344678511375000000000
    | 15 => match f with | 0 => 2090877480099596192739500000000000 | 1 => 2090877480099596192739562500000000 | _ => 2090877480099596192739500000000000
    | 16 => 1624986394146443289397984619140625
    | 17 => match f with | 0 => 752618688153553122123562500000000 | 1 => 752618688153553122123625000000000 | _ => 752618688153553122123562500000000
    | 18 => if f == 2 then 0 else -39344608981367654334187500000000
    | 19 => if f == 2 then 0 else -748761968644323612982125000000000
    | 20 => if f == 2 then 0 else -1376928596886176156174062500000000
    | 21 => if f == 2 then 0 else -1926084938419095116410187500000000
    | 22 => if f == 2 then 0 else -2397956216940378501210625000000000
    | _ => 0
  | 18 => match h with
    | 0 => if f == 2 then 0 else 9263852130771676903348312500000000
    | 1 => match f with | 0 => 8833374821363070295549187500000000 | 1 => 8833374821363070295549250000000000 | _ => 8833374821363070295549187500000000
    | 2 => match f with | 0 => 8402722511027356657704937500000000 | 1 => 8402722511027356657705000000000000 | _ => 8402722511027356657704937500000000
    | 3 => match f with | 0 => 7971809797674736083523625000000000 | 1 => 7971809797674736083523687500000000 | _ => 7971809797674736083523625000000000
    | 4 => match f with | 0 => 7540513843695011645921875000000000 | 1 => 7540513843695011645921937500000000 | _ => 7540513843695011645921875000000000
    | 5 => match f with | 0 => 7108660789788142610535062500000000 | 1 => 7108660789788142610535125000000000 | _ => 7108660789788142610535062500000000
    | 6 => match f with | 0 => 6676009141334879622384375000000000 | 1 => 6676009141334879622384437500000000 | _ => 6676009141334879622384375000000000
    | 7 => match f with | 0 => 6242230843859975030508562500000000 | 1 => 6242230843859975030508625000000000 | _ => 6242230843859975030508562500000000
    | 8 => match f with | 0 => 5806892115851065854756562500000000 | 1 => 5806892115851065854756625000000000 | _ => 5806892115851065854756562500000000
    | 9 => match f with | 0 => 5369438326087994468204000000000000 | 1 => 5369438326087994468204062500000000 | _ => 5369438326087994468204000000000000
    | 10 => match f with | 0 => 4929190514311305402003500000000000 | 1 => 4929190514311305402003562500000000 | _ => 4929190514311305402003500000000000
    | 11 => match f with | 0 => 4485365589830212498162812500000000 | 1 => 4485365589830212498162875000000000 | _ => 4485365589830212498162812500000000
    | 12 => match f with | 0 => 4037137318208647777305562500000000 | 1 => 4037137318208647777305625000000000 | _ => 4037137318208647777305562500000000
    | 13 => match f with | 0 => 3583759374283743691593687500000000 | 1 => 3583759374283743691593750000000000 | _ => 3583759374283743691593687500000000
    | 14 => match f with | 0 => 3124771593005703938899000000000000 | 1 => 3124771593005703938899062500000000 | _ => 3124771593005703938899000000000000
    | 15 => match f with | 0 => 2660299918486783074601250000000000 | 1 => 2660299918486783074601312500000000 | _ => 2660299918486783074601250000000000
    | 16 => match f with | 0 => 2191430085992158321619562500000000 | 1 => 2191430085992158321619625000000000 | _ => 2191430085992158321619562500000000
    | 17 => 1720573829096234071127277832031250
    | 18 => match f with | 0 => 827721052828911850679812500000000 | 1 => 827721052828911850679875000000000 | _ => 827721052828911850679812500000000
    | 19 => if f == 2 then 0 else 18997243651273939807812500000000
    | 20 => if f == 2 then 0 else -705737512790386315885562500000000
    | 21 => if f == 2 then 0 else -1349353375781970979432062500000000
    | 22 => if f == 2 then 0 else -1913310478560909012064937500000000
    | _ => 0
  | 19 => match h with
    | 0 => if f == 2 then 0 else 9789991064493307201769250000000000
    | 1 => match f with | 0 => 9359727645106720297358562500000000 | 1 => 9359727645106720297358625000000000 | _ => 9359727645106720297358562500000000
    | 2 => match f with | 0 => 8929393605125004026148500000000000 | 1 => 8929393605125004026148562500000000 | _ => 8929393605125004026148500000000000
    | 3 => match f with | 0 => 8498949296983288173925500000000000 | 1 => 8498949296983288173925562500000000 | _ => 8498949296983288173925500000000000
    | 4 => match f with | 0 => 8068334242914518244727812500000000 | 1 => 8068334242914518244727875000000000 | _ => 8068334242914518244727812500000000
    | 5 => match f with | 0 => 7637457249008797373830187500000000 | 1 => 7637457249008797373830250000000000 | _ => 7637457249008797373830187500000000
    | 6 => match f with | 0 => 7206182616026429679121250000000000 | 1 => 7206182616026429679121312500000000 | _ => 7206182616026429679121250000000000
    | 7 => match f with | 0 => 6774311511426419578649687500000000 | 1 => 6774311511426419578649750000000000 | _ => 6774311511426419578649687500000000
    | 8 => match f with | 0 => 6341557858894819771653937500000000 | 1 => 6341557858894819771654000000000000 | _ => 6341557858894819771653937500000000
    | 9 => match f with | 0 => 5907518984926169993560000000000000 | 1 => 5907518984926169993560062500000000 | _ => 5907518984926169993560000000000000
    | 10 => match f with | 0 => 5471643199788196728919625000000000 | 1 => 5471643199788196728919687500000000 | _ => 5471643199788196728919625000000000
    | 11 => match f with | 0 => 5033200144034347156988125000000000 | 1 => 5033200144034347156988187500000000 | _ => 5033200144034347156988125000000000
    | 12 => match f with | 0 => 4591265916339086104286500000000000 | 1 => 4591265916339086104286562500000000 | _ => 4591265916339086104286500000000000
    | 13 => match f with | 0 => 4144744440290236722664687500000000 | 1 => 4144744440290236722664750000000000 | _ => 4144744440290236722664687500000000
    | 14 => match f with | 0 => 3692459195195496106373750000000000 | 1 => 3692459195195496106373812500000000 | _ => 3692459195195496106373750000000000
    | 15 => match f with | 0 => 3233363047091324439356375000000000 | 1 => 3233363047091324439356437500000000 | _ => 3233363047091324439356375000000000
    | 16 => match f with | 0 => 2766921066642732405554375000000000 | 1 => 2766921066642732405554437500000000 | _ => 2766921066642732405554375000000000
    | 17 => match f with | 0 => 2293704619854772466514812500000000 | 1 => 2293704619854772466514875000000000 | _ => 2293704619854772466514812500000000
    | 18 => 1816161264046024852856571044921875
    | 19 => match f with | 0 => 904784168191080918988437500000000 | 1 => 904784168191080918988500000000000 | _ => 904784168191080918988437500000000
    | 20 => if f == 2 then 0 else 80904097532661606226750000000000
    | 21 => if f == 2 then 0 else -660072472385491161769750000000000
    | 22 => if f == 2 then 0 else -1323961157132947387998687500000000
    | _ => 0
  | 20 => match h with
    | 0 => if f == 2 then 0 else 10315868577076913418270937500000000
    | 1 => match f with | 0 => 9885691471751040184392875000000000 | 1 => 9885691471751040184392937500000000 | _ => 9885691471751040184392875000000000
    | 2 => match f with | 0 => 9455492203964878956643062500000000 | 1 => 9455492203964878956643125000000000 | _ => 9455492203964878956643062500000000
    | 3 => match f with | 0 => 9025256585289562531833500000000000 | 1 => 9025256585289562531833562500000000 | _ => 9025256585289562531833500000000000
    | 4 => match f with | 0 => 8594961679910399309158000000000000 | 1 => 8594961679910399309158062500000000 | _ => 8594961679910399309158000000000000
    | 5 => match f with | 0 => 8164570689320580111807625000000000 | 1 => 8164570689320580111807687500000000 | _ => 8164570689320580111807625000000000
    | 6 => match f with | 0 => 7734025077204219801919562500000000 | 1 => 7734025077204219801919625000000000 | _ => 7734025077204219801919562500000000
    | 7 => match f with | 0 => 7303232642298374898310875000000000 | 1 => 7303232642298374898310937500000000 | _ => 7303232642298374898310875000000000
    | 8 => match f with | 0 => 6872049815967613944879625000000000 | 1 => 6872049815967613944879687500000000 | _ => 6872049815967613944879625000000000
    | 9 => match f with | 0 => 6440256055650359539231375000000000 | 1 => 6440256055650359539231437500000000 | _ => 6440256055650359539231375000000000
    | 10 => match f with | 0 => 6007518045709568427946750000000000 | 1 => 6007518045709568427946812500000000 | _ => 6007518045709568427946750000000000
    | 11 => match f with | 0 => 5573341977884110665845500000000000 | 1 => 5573341977884110665845562500000000 | _ => 5573341977884110665845500000000000
    | 12 => match f with | 0 => 5137014387065457570712937500000000 | 1 => 5137014387065457570713000000000000 | _ => 5137014387065457570712937500000000
    | 13 => match f with | 0 => 4697537517628253031464562500000000 | 1 => 4697537517628253031464625000000000 | _ => 4697537517628253031464562500000000
    | 14 => match f with | 0 => 4253576709545039254950375000000000 | 1 => 4253576709545039254950437500000000 | _ => 4253576709545039254950375000000000
    | 15 => match f with | 0 => 3803458800972936925114125000000000 | 1 => 3803458800972936925114187500000000 | _ => 3803458800972936925114125000000000
    | 16 => match f with | 0 => 3345296723828016775491375000000000 | 1 => 3345296723828016775491437500000000 | _ => 3345296723828016775491375000000000
    | 17 => match f with | 0 => 2877368721398797327652500000000000 | 1 => 2877368721398797327652562500000000 | _ => 2877368721398797327652500000000000
    | 18 => match f with | 0 => 2398941548185260741990125000000000 | 1 => 2398941548185260741990187500000000 | _ => 2398941548185260741990125000000000
    | 19 => 1911748698995815634585864257812500
    | 20 => match f with | 0 => 986542127432626100444562500000000 | 1 => 986542127432626100444625000000000 | _ => 986542127432626100444562500000000
    | 21 => if f == 2 then 0 else 151347031194733114732187500000000
    | 22 => if f == 2 then 0 else -610301919664823863277187500000000
    | _ => 0
  | 21 => match h with
    | 0 => if f == 2 then 0 else 10841640594697425148566062500000000
    | 1 => match f with | 0 => 10411490576823015018309125000000000 | 1 => 10411490576823015018309187500000000 | _ => 10411490576823015018309125000000000
    | 2 => match f with | 0 => 9981335737901376809187875000000000 | 1 => 9981335737901376809187937500000000 | _ => 9981335737901376809187875000000000
    | 3 => match f with | 0 => 9551172580752984248436625000000000 | 1 => 9551172580752984248436687500000000 | _ => 9551172580752984248436625000000000
    | 4 => match f with | 0 => 9120995112853511661474875000000000 | 1 => 9120995112853511661474937500000000 | _ => 9120995112853511661474875000000000
    | 5 => match f with | 0 => 8690793104129464935003875000000000 | 1 => 8690793104129464935003937500000000 | _ => 8690793104129464935003875000000000
    | 6 => match f with | 0 => 8260549164311363572996625000000000 | 1 => 8260549164311363572996687500000000 | _ => 8260549164311363572996625000000000
    | 7 => match f with | 0 => 7830233874480416063615562500000000 | 1 => 7830233874480416063615625000000000 | _ => 7830233874480416063615562500000000
    | 8 => match f with | 0 => 7399797745244258218449437500000000 | 1 => 7399797745244258218449500000000000 | _ => 7399797745244258218449437500000000
    | 9 => match f with | 0 => 6969158067800215341912312500000000 | 1 => 6969158067800215341912375000000000 | _ => 6969158067800215341912312500000000
    | 10 => match f with | 0 => 6538177684162905692737000000000000 | 1 => 6538177684162905692737062500000000 | _ => 6538177684162905692737000000000000
    | 11 => match f with | 0 => 6106631255551353337674000000000000 | 1 => 6106631255551353337674062500000000 | _ => 6106631255551353337674000000000000
    | 12 => match f with | 0 => 5674152783044263118682937500000000 | 1 => 5674152783044263118683000000000000 | _ => 5674152783044263118682937500000000
    | 13 => match f with | 0 => 5240156283063292091648312500000000 | 1 => 5240156283063292091648375000000000 | _ => 5240156283063292091648312500000000
    | 14 => match f with | 0 => 4803720820022053213638875000000000 | 1 => 4803720820022053213638937500000000 | _ => 4803720820022053213638875000000000
    | 15 => match f with | 0 => 4363434673038950441319500000000000 | 1 => 4363434673038950441319562500000000 | _ => 4363434673038950441319500000000000
    | 16 => match f with | 0 => 3917208726797062767294187500000000 | 1 => 3917208726797062767294250000000000 | _ => 3917208726797062767294187500000000
    | 17 => match f with | 0 => 3462113044215342043461875000000000 | 1 => 3462113044215342043461937500000000 | _ => 3462113044215342043461875000000000
    | 18 => match f with | 0 => 2994399474972360317706312500000000 | 1 => 2994399474972360317706375000000000 | _ => 2994399474972360317706312500000000
    | 19 => match f with | 0 => 2510124123952340402500875000000000 | 1 => 2510124123952340402500937500000000 | _ => 2510124123952340402500875000000000
    | 20 => 2007336133945606416315157470703125
    | 21 => match f with | 0 => 1082251304467524976743500000000000 | 1 => 1082251304467524976743562500000000 | _ => 1082251304467524976743500000000000
    | 22 => if f == 2 then 0 else 247155815390174977497125000000000
    | _ => 0
  | 22 => match h with
    | 0 => if f == 2 then 0 else 11367379505432815307768812500000000
    | 1 => match f with | 0 => 10937235379949461718346000000000000 | 1 => 10937235379949461718346062500000000 | _ => 10937235379949461718346000000000000
    | 2 => match f with | 0 => 10507090707749412161216937500000000 | 1 => 10507090707749412161217000000000000 | _ => 10507090707749412161216937500000000
    | 3 => match f with | 0 => 10076945041519006299167375000000000 | 1 => 10076945041519006299167437500000000 | _ => 10076945041519006299167375000000000
    | 4 => match f with | 0 => 9646797567960679882717000000000000 | 1 => 9646797567960679882717062500000000 | _ => 9646797567960679882717000000000000
    | 5 => match f with | 0 => 9216646808351588821901375000000000 | 1 => 9216646808351588821901437500000000 | _ => 9216646808351588821901375000000000
    | 6 => match f with | 0 => 8786490074104743862239875000000000 | 1 => 8786490074104743862239937500000000 | _ => 8786490074104743862239875000000000
    | 7 => match f with | 0 => 8356322476880164541040562500000000 | 1 => 8356322476880164541040625000000000 | _ => 8356322476880164541040562500000000
    | 8 => match f with | 0 => 7926135128786977289772375000000000 | 1 => 7926135128786977289772437500000000 | _ => 7926135128786977289772375000000000
    | 9 => match f with | 0 => 7495911870023593802015250000000000 | 1 => 7495911870023593802015312500000000 | _ => 7495911870023593802015250000000000
    | 10 => match f with | 0 => 7065623319132580793369312500000000 | 1 => 7065623319132580793369375000000000 | _ => 7065623319132580793369312500000000
    | 11 => match f with | 0 => 6635216055282241383107312500000000 | 1 => 6635216055282241383107375000000000 | _ => 6635216055282241383107312500000000
    | 12 => match f with | 0 => 6204592949687672151725062500000000 | 1 => 6204592949687672151725125000000000 | _ => 6204592949687672151725062500000000
    | 13 => match f with | 0 => 5773577404558139609215250000000000 | 1 => 5773577404558139609215312500000000 | _ => 5773577404558139609215250000000000
    | 14 => match f with | 0 => 5341848333001401046473437500000000 | 1 => 5341848333001401046473500000000000 | _ => 5341848333001401046473437500000000
    | 15 => match f with | 0 => 4908821940667924265128000000000000 | 1 => 4908821940667924265128062500000000 | _ => 4908821940667924265128000000000000
    | 16 => match f with | 0 => 4473436783285832540866812500000000 | 1 => 4473436783285832540866875000000000 | _ => 4473436783285832540866812500000000
    | 17 => match f with | 0 => 4033762962178986374940687500000000 | 1 => 4033762962178986374940750000000000 | _ => 4033762962178986374940687500000000
    | 18 => match f with | 0 => 3586291570663495769623812500000000 | 1 => 3586291570663495769623875000000000 | _ => 3586291570663495769623812500000000
    | 19 => match f with | 0 => 3124642778405015274505562500000000 | 1 => 3124642778405015274505625000000000 | _ => 3124642778405015274505562500000000
    | 20 => match f with | 0 => 2637216893886553161566562500000000 | 1 => 2637216893886553161566625000000000 | _ => 2637216893886553161566562500000000
    | 21 => 2102923568895397198044450683593750
    | 22 => match f with | 0 => 1262287615851378695241562500000000 | 1 => 1262287615851378695241625000000000 | _ => 1262287615851378695241562500000000
    | _ => 0
  | _ => 0
private def cert_9_20_0_1CoreUQ (a h f : Nat) : UQ := ⟨cert_9_20_0_1Num a h f, cert_9_20_0_1Den⟩

private def cert_9_20_0_1Params : CertParams :=
  ⟨⟨9, 20⟩, ⟨0, 1⟩, ⟨84517146627, 125000000000⟩, ⟨904078712822026438717143491969, 1152921504606846976000000000000⟩,
   ⟨11, 20⟩, ⟨9, 11⟩, ⟨40482853373, 12500000000⟩, ⟨40482853373, 125000000000⟩,
   ⟨0, 1⟩, ⟨11, 20⟩, 22, 295147905179352825856000000000000⟩

private theorem cert_9_20_0_1_chk : checkCertUQ cert_9_20_0_1Params cert_9_20_0_1CoreUQ = true := by decide +kernel

/-- Global upper bound at (9/20, 0): global infinite-state upper bound and asymptotic UpperRate. -/
theorem cert_9_20_0_1_global :
    (∀ r w, Policy (9 / 20 : Rat) (0 : Rat) 0 0 0 r w → r ≤ (84517146627 / 125000000000 : Rat) * w) ∧
    (∀ R W : Nat → Rat, (∀ n, Policy (9 / 20 : Rat) (0 : Rat) 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W (84517146627 / 125000000000 : Rat)) := by
  have h := (cert_uq_sound cert_9_20_0_1Params cert_9_20_0_1CoreUQ (fun _ _ _ => rfl) cert_9_20_0_1_chk).2
  have hα : cert_9_20_0_1Params.α.toRat = (9 / 20 : Rat) := by decide +kernel
  have hγ : cert_9_20_0_1Params.γ.toRat = (0 : Rat) := by decide +kernel
  have hρ : cert_9_20_0_1Params.ρ.toRat = (84517146627 / 125000000000 : Rat) := by decide +kernel
  rw [hα, hγ, hρ] at h
  exact h

private def cert_9_20_1_2Den : Nat := 295147905179352825856000000000000
private def cert_9_20_1_2Num (a h f : Nat) : Int :=
  match a with
  | 0 => match h with
    | 0 => 0
    | 1 => if f == 2 then 0 else -224750305427724904216766569250816
    | 2 => if f == 2 then 0 else -449500610855449808433533138501632
    | 3 => if f == 2 then 0 else -674250916283174712650299707752448
    | 4 => if f == 2 then 0 else -899001221710899616867066277003264
    | 5 => if f == 2 then 0 else -1123751527138624521083832846254080
    | 6 => if f == 2 then 0 else -1348501832566349425300599415504896
    | 7 => if f == 2 then 0 else -1573252137994074329517365984755712
    | 8 => if f == 2 then 0 else -1798002443421799233734132554006528
    | 9 => if f == 2 then 0 else -2022752748849524137950899123257344
    | 10 => if f == 2 then 0 else -2247503054277249042167665692508160
    | 11 => if f == 2 then 0 else -2472253359704973946384432261758976
    | 12 => if f == 2 then 0 else -2697003665132698850601198831009792
    | 13 => if f == 2 then 0 else -2921753970560423754817965400260608
    | 14 => if f == 2 then 0 else -3146504275988148659034731969511424
    | 15 => if f == 2 then 0 else -3371254581415873563251498538762240
    | 16 => if f == 2 then 0 else -3596004886843598467468265108013056
    | 17 => if f == 2 then 0 else -3820755192271323371685031677263872
    | 18 => if f == 2 then 0 else -4045505497699048275901798246514688
    | 19 => if f == 2 then 0 else -4270255803126773180118564815765504
    | 20 => if f == 2 then 0 else -4495006108554498084335331385016320
    | 21 => if f == 2 then 0 else -4719756413982222988552097954267136
    | 22 => if f == 2 then 0 else -4944506719409947892768864523517952
    | _ => 0
  | 1 => match h with
    | 0 => if f == 2 then 0 else 274694817739415244850437500000000
    | 1 => match f with | 0 => -111738995285003153061250000000000 | 1 => -20670697767940701745000000000000 | _ => -20670697767940701745000000000000
    | 2 => if f == 2 then 0 else -449500610855449808433500000000000
    | 3 => if f == 2 then 0 else -674250916283174712650250000000000
    | 4 => if f == 2 then 0 else -899001221710899616867066162109375
    | 5 => if f == 2 then 0 else -1123751527138624521083832763671875
    | 6 => if f == 2 then 0 else -1348501832566349425300599365234375
    | 7 => if f == 2 then 0 else -1573252137994074329517365966796875
    | 8 => if f == 2 then 0 else -1798002443421799233734062500000000
    | 9 => if f == 2 then 0 else -2022752748849524137950812500000000
    | 10 => if f == 2 then 0 else -2247503054277249042167625000000000
    | 11 => if f == 2 then 0 else -2472253359704973946384375000000000
    | 12 => if f == 2 then 0 else -2697003665132698850601198730468750
    | 13 => if f == 2 then 0 else -2921753970560423754817965332031250
    | 14 => if f == 2 then 0 else -3146504275988148659034731933593750
    | 15 => if f == 2 then 0 else -3371254581415873563251498535156250
    | 16 => if f == 2 then 0 else -3596004886843598467468187500000000
    | 17 => if f == 2 then 0 else -3820755192271323371685000000000000
    | 18 => if f == 2 then 0 else -4045505497699048275901750000000000
    | 19 => if f == 2 then 0 else -4270255803126773180118564697265625
    | 20 => if f == 2 then 0 else -4495006108554498084335331298828125
    | 21 => if f == 2 then 0 else -4719756413982222988552097900390625
    | 22 => if f == 2 then 0 else -4944506719409947892768864501953125
    | _ => 0
  | 2 => match h with
    | 0 => if f == 2 then 0 else 635697114470628068466937500000000
    | 1 => match f with | 0 => 301080757078876092393687500000000 | 1 => 323086587284965923962250000000000 | _ => 323086587284965923962250000000000
    | 2 => match f with | 0 => -181413571285340522780125000000000 | 1 => -20309185892227241152250000000000 | _ => -20309185892227241152250000000000
    | 3 => if f == 2 then 0 else -601534011029290230314250000000000
    | 4 => if f == 2 then 0 else -899001221710899616867066162109375
    | 5 => if f == 2 then 0 else -1123751527138624521083832763671875
    | 6 => if f == 2 then 0 else -1348501832566349425300599365234375
    | 7 => if f == 2 then 0 else -1573252137994074329517365966796875
    | 8 => if f == 2 then 0 else -1798002443421799233734062500000000
    | 9 => if f == 2 then 0 else -2022752748849524137950812500000000
    | 10 => if f == 2 then 0 else -2247503054277249042167625000000000
    | 11 => if f == 2 then 0 else -2472253359704973946384375000000000
    | 12 => if f == 2 then 0 else -2697003665132698850601198730468750
    | 13 => if f == 2 then 0 else -2921753970560423754817965332031250
    | 14 => if f == 2 then 0 else -3146504275988148659034731933593750
    | 15 => if f == 2 then 0 else -3371254581415873563251498535156250
    | 16 => if f == 2 then 0 else -3596004886843598467468187500000000
    | 17 => if f == 2 then 0 else -3820755192271323371685000000000000
    | 18 => if f == 2 then 0 else -4045505497699048275901750000000000
    | 19 => if f == 2 then 0 else -4270255803126773180118564697265625
    | 20 => if f == 2 then 0 else -4495006108554498084335331298828125
    | 21 => if f == 2 then 0 else -4719756413982222988552097900390625
    | 22 => if f == 2 then 0 else -4944506719409947892768864501953125
    | _ => 0
  | 3 => match h with
    | 0 => if f == 2 then 0 else 1017776647697548467305875000000000
    | 1 => match f with | 0 => 693890687376891277838625000000000 | 1 => 699992700799587621795937500000000 | _ => 699992700799587621795937500000000
    | 2 => match f with | 0 => 332066966179486897539187500000000 | 1 => 373778491711236808760437500000000 | _ => 373778491711236808760437500000000
    | 3 => match f with | 0 => -237962975751767646749812500000000 | 1 => -13385088248771108002250000000000 | _ => -13385088248771108002312500000000
    | 4 => if f == 2 then 0 else -735547640216107933444062500000000
    | 5 => if f == 2 then 0 else -1115548896391894355032687500000000
    | 6 => if f == 2 then 0 else -1348501832566349425300599365234375
    | 7 => if f == 2 then 0 else -1573252137994074329517365966796875
    | 8 => if f == 2 then 0 else -1798002443421799233734062500000000
    | 9 => if f == 2 then 0 else -2022752748849524137950812500000000
    | 10 => if f == 2 then 0 else -2247503054277249042167625000000000
    | 11 => if f == 2 then 0 else -2472253359704973946384375000000000
    | 12 => if f == 2 then 0 else -2697003665132698850601198730468750
    | 13 => if f == 2 then 0 else -2921753970560423754817965332031250
    | 14 => if f == 2 then 0 else -3146504275988148659034731933593750
    | 15 => if f == 2 then 0 else -3371254581415873563251498535156250
    | 16 => if f == 2 then 0 else -3596004886843598467468187500000000
    | 17 => if f == 2 then 0 else -3820755192271323371685000000000000
    | 18 => if f == 2 then 0 else -4045505497699048275901750000000000
    | 19 => if f == 2 then 0 else -4270255803126773180118564697265625
    | 20 => if f == 2 then 0 else -4495006108554498084335331298828125
    | 21 => if f == 2 then 0 else -4719756413982222988552097900390625
    | 22 => if f == 2 then 0 else -4944506719409947892768864501953125
    | _ => 0
  | 4 => match h with
    | 0 => if f == 2 then 0 else 1406179249461722834040187500000000
    | 1 => match f with | 0 => 1085138926523802295600750000000000 | 1 => 1086656586986520426325312500000000 | _ => 1086656586986520426325250000000000
    | 2 => match f with | 0 => 754286143814024459867437500000000 | 1 => 765389228894304887865187500000000 | _ => 765389228894304887865187500000000
    | 3 => match f with | 0 => 370196058593537148098625000000000 | 1 => 428041837795977526671062500000000 | _ => 428041837795977526671062500000000
    | 4 => match f with | 0 => -271101660445702307058125000000000 | 1 => 5244369287515518456625000000000 | _ => 5244369287515518456562500000000
    | 5 => if f == 2 then 0 else -830828641067560380260812500000000
    | 6 => if f == 2 then 0 else -1273004333418292970842937500000000
    | 7 => if f == 2 then 0 else -1573252137994074329517365966796875
    | 8 => if f == 2 then 0 else -1798002443421799233734062500000000
    | 9 => if f == 2 then 0 else -2022752748849524137950812500000000
    | 10 => if f == 2 then 0 else -2247503054277249042167625000000000
    | 11 => if f == 2 then 0 else -2472253359704973946384375000000000
    | 12 => if f == 2 then 0 else -2697003665132698850601198730468750
    | 13 => if f == 2 then 0 else -2921753970560423754817965332031250
    | 14 => if f == 2 then 0 else -3146504275988148659034731933593750
    | 15 => if f == 2 then 0 else -3371254581415873563251498535156250
    | 16 => if f == 2 then 0 else -3596004886843598467468187500000000
    | 17 => if f == 2 then 0 else -3820755192271323371685000000000000
    | 18 => if f == 2 then 0 else -4045505497699048275901750000000000
    | 19 => if f == 2 then 0 else -4270255803126773180118564697265625
    | 20 => if f == 2 then 0 else -4495006108554498084335331298828125
    | 21 => if f == 2 then 0 else -4719756413982222988552097900390625
    | 22 => if f == 2 then 0 else -4944506719409947892768864501953125
    | _ => 0
  | 5 => match h with
    | 0 => if f == 2 then 0 else 1796706948042525776802625000000000
    | 1 => match f with | 0 => 1475944112515410238388562500000000 | 1 => 1476260480864449572705812500000000 | _ => 1476260480864449572705750000000000
    | 2 => match f with | 0 => 1153029184502748489329500000000000 | 1 => 1155800515852555737865375000000000 | _ => 1155800515852555737865312500000000
    | 3 => match f with | 0 => 816248123300896917660937500000000 | 1 => 831569018517780926051062500000000 | _ => 831569018517780926051062500000000
    | 4 => match f with | 0 => 413009093647679782411625000000000 | 1 => 484647155215396128632625000000000 | _ => 484647155215396128632625000000000
    | 5 => match f with | 0 => -290391683749998325105000000000000 | 1 => 30798157561468529742625000000000 | _ => 30798157561468529742562500000000
    | 6 => if f == 2 then 0 else -906034794492337976907625000000000
    | 7 => if f == 2 then 0 else -1410414915051281679491812500000000
    | 8 => if f == 2 then 0 else -1788161790384137981362562500000000
    | 9 => if f == 2 then 0 else -2022752748849524137950812500000000
    | 10 => if f == 2 then 0 else -2247503054277249042167625000000000
    | 11 => if f == 2 then 0 else -2472253359704973946384375000000000
    | 12 => if f == 2 then 0 else -2697003665132698850601198730468750
    | 13 => if f == 2 then 0 else -2921753970560423754817965332031250
    | 14 => if f == 2 then 0 else -3146504275988148659034731933593750
    | 15 => if f == 2 then 0 else -3371254581415873563251498535156250
    | 16 => if f == 2 then 0 else -3596004886843598467468187500000000
    | 17 => if f == 2 then 0 else -3820755192271323371685000000000000
    | 18 => if f == 2 then 0 else -4045505497699048275901750000000000
    | 19 => if f == 2 then 0 else -4270255803126773180118564697265625
    | 20 => if f == 2 then 0 else -4495006108554498084335331298828125
    | 21 => if f == 2 then 0 else -4719756413982222988552097900390625
    | 22 => if f == 2 then 0 else -4944506719409947892768864501953125
    | _ => 0
  | 6 => match h with
    | 0 => if f == 2 then 0 else 2188363741260174470698562500000000
    | 1 => if f == 2 then 1867167639226679886894437500000000 else 1867230730658899072361250000000000
    | 2 => match f with | 0 => 1545924942928819955558625000000000 | 1 => 1546449695948631178457312500000000 | _ => 1546449695948631178457312500000000
    | 3 => match f with | 0 => 1221538195405397882028750000000000 | 1 => 1225253821189085169411312500000000 | _ => 1225253821189085169411250000000000
    | 4 => match f with | 0 => 880155793308604646784687500000000 | 1 => 898721653434189471400250000000000 | _ => 898721653434189471400250000000000
    | 5 => match f with | 0 => 462061007157305693764687500000000 | 1 => 544371911957772066217437500000000 | _ => 544371911957772066217375000000000
    | 6 => match f with | 0 => -289570202698073451527000000000000 | 1 => 66407698244646290098687500000000 | _ => 66407698244646290098625000000000
    | 7 => if f == 2 then 0 else -948724289644457310538812500000000
    | 8 => if f == 2 then 0 else -1501439507815332678865937500000000
    | 9 => if f == 2 then 0 else -1938648664236446068743562500000000
    | 10 => if f == 2 then 0 else -2247503054277249042167625000000000
    | 11 => if f == 2 then 0 else -2472253359704973946384375000000000
    | 12 => if f == 2 then 0 else -2697003665132698850601198730468750
    | 13 => if f == 2 then 0 else -2921753970560423754817965332031250
    | 14 => if f == 2 then 0 else -3146504275988148659034731933593750
    | 15 => if f == 2 then 0 else -3371254581415873563251498535156250
    | 16 => if f == 2 then 0 else -3596004886843598467468187500000000
    | 17 => if f == 2 then 0 else -3820755192271323371685000000000000
    | 18 => if f == 2 then 0 else -4045505497699048275901750000000000
    | 19 => if f == 2 then 0 else -4270255803126773180118564697265625
    | 20 => if f == 2 then 0 else -4495006108554498084335331298828125
    | 21 => if f == 2 then 0 else -4719756413982222988552097900390625
    | 22 => if f == 2 then 0 else -4928088637985586289478625000000000
    | _ => 0
  | 7 => match h with
    | 0 => if f == 2 then 0 else 2580859643106177735332937500000000
    | 1 => if f == 2 then 2259028890380855559719437500000000 else 2259296439749226498243750000000000
    | 2 => if f == 2 then 1937679230748765072729125000000000 else 1937856313944051360849625000000000
    | 3 => match f with | 0 => 1616091746703541495019062500000000 | 1 => 1616731897732674296510875000000000 | _ => 1616731897732674296510812500000000
    | 4 => match f with | 0 => 1290558314959622245255562500000000 | 1 => 1294962680923657356217000000000000 | _ => 1294962680923657356216937500000000
    | 5 => match f with | 0 => 945637273606111631578562500000000 | 1 => 966661193707088082591375000000000 | _ => 966661193707088082591312500000000
    | 6 => match f with | 0 => 516062570236395709487312500000000 | 1 => 606571493998467396559250000000000 | _ => 606571493998467396559187500000000
    | 7 => match f with | 0 => -273183467435609638139000000000000 | 1 => 109799867108393265249312500000000 | _ => 109799867108393265249250000000000
    | 8 => if f == 2 then 0 else -967072761078416313460062500000000
    | 9 => if f == 2 then 0 else -1561159965297686879003125000000000
    | 10 => if f == 2 then 0 else -2053367852200400212263812500000000
    | 11 => if f == 2 then 0 else -2436871804788711073175875000000000
    | 12 => if f == 2 then 0 else -2697003665132698850601198730468750
    | 13 => if f == 2 then 0 else -2921753970560423754817965332031250
    | 14 => if f == 2 then 0 else -3146504275988148659034731933593750
    | 15 => if f == 2 then 0 else -3371254581415873563251498535156250
    | 16 => if f == 2 then 0 else -3596004886843598467468187500000000
    | 17 => if f == 2 then 0 else -3820755192271323371685000000000000
    | 18 => if f == 2 then 0 else -4045505497699048275901750000000000
    | 19 => if f == 2 then 0 else -4270255803126773180118564697265625
    | 20 => if f == 2 then 0 else -4495006108554498084335331298828125
    | 21 => if f == 2 then 0 else -4719756413982222988552097900390625
    | 22 => if f == 2 then 0 else -4874496038666313506630250000000000
    | _ => 0
  | 8 => match h with
    | 0 => if f == 2 then 0 else 2973881336098007025108562500000000
    | 1 => if f == 2 then 2651712473740770026968062500000000 else 2652167704622218332836437500000000
    | 2 => if f == 2 then 2329750326158134781761937500000000 else 2330341711535734439485687500000000
    | 3 => if f == 2 then 2008241287249516379909562500000000 else 2008582827101177664665937500000000
    | 4 => match f with | 0 => 1686432574268275110733875000000000 | 1 => 1687101111572290719349437500000000 | _ => 1687101111572290719349375000000000
    | 5 => match f with | 0 => 1360051004237676807713125000000000 | 1 => 1364907825990345615986437500000000 | _ => 1364907825990345615986437500000000
    | 6 => match f with | 0 => 1012605874059509808000250000000000 | 1 => 1035344295199237490868250000000000 | _ => 1035344295199237490868187500000000
    | 7 => match f with | 0 => 574903447016709631697812500000000 | 1 => 671190735279329668788437500000000 | _ => 671190735279329668788375000000000
    | 8 => match f with | 0 => -240966178143752288907500000000000 | 1 => 161107317423084247954500000000000 | _ => 161107317423084247954437500000000
    | 9 => if f == 2 then 0 else -959572547972148360573562500000000
    | 10 => if f == 2 then 0 else -1584640799036909160038062500000000
    | 11 => if f == 2 then 0 else -2118932864368281567434000000000000
    | 12 => if f == 2 then 0 else -2561969637482911631874875000000000
    | 13 => if f == 2 then 0 else -2908813300652291015186000000000000
    | 14 => if f == 2 then 0 else -3146504275988148659034731933593750
    | 15 => if f == 2 then 0 else -3371254581415873563251498535156250
    | 16 => if f == 2 then 0 else -3596004886843598467468187500000000
    | 17 => if f == 2 then 0 else -3820755192271323371685000000000000
    | 18 => if f == 2 then 0 else -4045505497699048275901750000000000
    | 19 => if f == 2 then 0 else -4270255803126773180118564697265625
    | 20 => if f == 2 then 0 else -4495006108554498084335331298828125
    | 21 => if f == 2 then 0 else -4719756413982222988552097900390625
    | 22 => if f == 2 then 0 else -4808994431821003533311437500000000
    | _ => 0
  | 9 => match h with
    | 0 => if f == 2 then 0 else 3367086885679526537885562500000000
    | 1 => if f == 2 then 3044894760457129090314750000000000 else 3045510585061254202487250000000000
    | 2 => if f == 2 then 2722628706468262938172937500000000 else 2723602570289081608709750000000000
    | 3 => if f == 2 then 2400530732298488364982187500000000 else 2401504923858706153386000000000000
    | 4 => if f == 2 then 2078852307281915208689875000000000 else 2079407266607966715425187500000000
    | 5 => match f with | 0 => 1756914759729102639412375000000000 | 1 => 1757541005404845150555187500000000 | _ => 1757541005404845150555125000000000
    | 6 => match f with | 0 => 1429891043679729978148000000000000 | 1 => 1435026648675266960348937500000000 | _ => 1435026648675266960348875000000000
    | 7 => match f with | 0 => 1080654272075585100717312500000000 | 1 => 1104567300782847654278187500000000 | _ => 1104567300782847654278125000000000
    | 8 => match f with | 0 => 637330496090954020906437500000000 | 1 => 737603072565484373700937500000000 | _ => 737603072565484373700875000000000
    | 9 => match f with | 0 => -195600241115218494561500000000000 | 1 => 218464228814881828040437500000000 | _ => 218464228814881828040437500000000
    | 10 => if f == 2 then 0 else -931617163631898439887562500000000
    | 11 => if f == 2 then 0 else -1577443475005955933117500000000000
    | 12 => if f == 2 then 0 else -2138049604720336830050250000000000
    | 13 => if f == 2 then 0 else -2618302108575131672704375000000000
    | 14 => if f == 2 then 0 else -3021791531646805642833062500000000
    | 15 => if f == 2 then 0 else -3349242912762327462222000000000000
    | 16 => if f == 2 then 0 else -3596004886843598467468187500000000
    | 17 => if f == 2 then 0 else -3820755192271323371685000000000000
    | 18 => if f == 2 then 0 else -4045505497699048275901750000000000
    | 19 => if f == 2 then 0 else -4270255803126773180118564697265625
    | 20 => if f == 2 then 0 else -4495006108554498084335331298828125
    | 21 => if f == 2 then 0 else -4631130808063266667041000000000000
    | 22 => if f == 2 then 0 else -4728937932319750813196625000000000
    | _ => 0
  | 10 => match h with
    | 0 => if f == 2 then 0 else 3760124586435192725594500000000000
    | 1 => if f == 2 then 3438219099832942062086000000000000 else 3438953714227242928215187500000000
    | 2 => if f == 2 then 3115977003583746893495812500000000 else 3117277471481762720772062500000000
    | 3 => if f == 2 then 2793616140566682751085625000000000 else 2795179838276276577560250000000000
    | 4 => if f == 2 then 2471376752957929879977625000000000 else 2472799363634004183599500000000000
    | 5 => if f == 2 then 2149514257643033837701687500000000 else 2150333562128235136045375000000000
    | 6 => match f with | 0 => 1827508951664808373988750000000000 | 1 => 1828036908110913752719375000000000 | _ => 1828036908110913752719375000000000
    | 7 => match f with | 0 => 1499939071476819322626125000000000 | 1 => 1505249477337977940589375000000000 | _ => 1505249477337977940589312500000000
    | 8 => match f with | 0 => 1149278156095042256631500000000000 | 1 => 1174078071275542525251687500000000 | _ => 1174078071275542525251687500000000
    | 9 => match f with | 0 => 703975997516279216392375000000000 | 1 => 804958274268886981360000000000000 | _ => 804958274268886981359937500000000
    | 10 => match f with | 0 => -142273894174717059273375000000000 | 1 => 279084598740777813730375000000000 | _ => 279084598740777813730375000000000
    | 11 => if f == 2 then 0 else -892258205355045947977562500000000
    | 12 => if f == 2 then 0 else -1551074322231143133473062500000000
    | 13 => if f == 2 then 0 else -2125148369265307931436125000000000
    | 14 => if f == 2 then 0 else -2621573176950056752468937500000000
    | 15 => if f == 2 then 0 else -3047644944440774011365687500000000
    | 16 => if f == 2 then 0 else -3410572769405749090491500000000000
    | 17 => if f == 2 then 0 else -3717329055194868313638125000000000
    | 18 => if f == 2 then 0 else -3974596372068137879269187500000000
    | 19 => if f == 2 then 0 else -4188755981102330493087250000000000
    | 20 => if f == 2 then 0 else -4365864909031904251910500000000000
    | 21 => if f == 2 then 0 else -4511588767305341599517562500000000
    | 22 => if f == 2 then 0 else -4631093366210104951691562500000000
    | _ => 0
  | 11 => match h with
    | 0 => if f == 2 then 0 else 4152666763578242477946875000000000
    | 1 => if f == 2 then 3831317876337588288308562500000000 else 3832113566471718737312187500000000
    | 2 => if f == 2 then 3509417220940589858300250000000000 else 3510952356510690229142000000000000
    | 3 => if f == 2 then 3187137277424891729391875000000000 else 3189200418394609503512125000000000
    | 4 => if f == 2 then 2864687139365949464139187500000000 else 2866924232141055241721187500000000
    | 5 => if f == 2 then 2542301724480712291012812500000000 else 2544251694816072382332500000000000
    | 6 => if f == 2 then 2220237112958868069140125000000000 else 2221381642508712237032312500000000
    | 7 => match f with | 0 => 1898213627278379852750375000000000 | 1 => 1898588078878740891101500000000000 | _ => 1898588078878740891101437500000000
    | 8 => match f with | 0 => 1570113567215898704185500000000000 | 1 => 1575535588654781219292750000000000 | _ => 1575535588654781219292687500000000
    | 9 => match f with | 0 => 1218103713525572307071562500000000 | 1 => 1243689760257950376681812500000000 | _ => 1243689760257950376681750000000000
    | 10 => match f with | 0 => 774373597267907138031625000000000 | 1 => 872596755309028919057562500000000 | _ => 872596755309028919057500000000000
    | 11 => match f with | 0 => -87038506950927165705437500000000 | 1 => 340675265168292549165812500000000 | _ => 340675265168292549165812500000000
    | 12 => if f == 2 then 0 else -849428264744941713740625000000000
    | 13 => if f == 2 then 0 else -1518406937650614927951687500000000
    | 14 => if f == 2 then 0 else -2100818794461402324928562500000000
    | 15 => if f == 2 then 0 else -2604066491705804470212000000000000
    | 16 => if f == 2 then 0 else -3035648420107936706645750000000000
    | 17 => if f == 2 then 0 else -3402891223460872177867000000000000
    | 18 => if f == 2 then 0 else -3712845738804124684602875000000000
    | 19 => if f == 2 then 0 else -3972289513632851454525625000000000
    | 20 => if f == 2 then 0 else -4187757971142147493724250000000000
    | 21 => if f == 2 then 0 else -4365527590866186391305062500000000
    | 22 => if f == 2 then 0 else -4511510600107443261140375000000000
    | _ => 0
  | 12 => match h with
    | 0 => if f == 2 then 0 else 4544454004486215938722500000000000
    | 1 => if f == 2 then 4223854148784353314632250000000000 else 4224643934201864691742312500000000
    | 2 => if f == 2 then 3902562255837404404997312500000000 else 3904204725319233338245062500000000
    | 3 => if f == 2 then 3580686611155329913413625000000000 else 3583093534926731379034375000000000
    | 4 => if f == 2 then 3258386761408225684838937500000000 else 3261301777760478736529500000000000
    | 5 => if f == 2 then 2935859160446957308168000000000000 else 2938870647636179226588250000000000
    | 6 => if f == 2 then 2613328265420676935307375000000000 else 2615907109167566104280937500000000
    | 7 => if f == 2 then 2291044113456664865335375000000000 else 2292597896707222626976187500000000
    | 8 => match f with | 0 => 1969075997942279993356562500000000 | 1 => 1969218205356392982455500000000000 | _ => 1969218205356392982455437500000000
    | 9 => match f with | 0 => 1640389995790236447977437500000000 | 1 => 1645872848131828197320437500000000 | _ => 1645872848131828197320375000000000
    | 10 => match f with | 0 => 1287001811073664111452125000000000 | 1 => 1313337999904345281130750000000000 | _ => 1313337999904345281130687500000000
    | 11 => match f with | 0 => 844771197019535059670801269531250 | 1 => 940270294926892013656375000000000 | _ => 940270294926892013656375000000000
    | 12 => match f with | 0 => -31787664526896674149437500000000 | 1 => 402301682111624163894187500000000 | _ => 402301682111624163894125000000000
    | 13 => if f == 2 then 0 else -806570223770763664980062500000000
    | 14 => if f == 2 then 0 else -1485738275607133036249000000000000
    | 15 => if f == 2 then 0 else -2076577468103198403459750000000000
    | 16 => if f == 2 then 0 else -2586796104898793352931000000000000
    | 17 => if f == 2 then 0 else -3024057926930230225190000000000000
    | 18 => if f == 2 then 0 else -3395747791791236410253000000000000
    | 19 => if f == 2 then 0 else -3708939176677045184394062500000000
    | 20 => if f == 2 then 0 else -3970483991479433285570062500000000
    | 21 => if f == 2 then 0 else -4187103912904650217062062500000000
    | 22 => if f == 2 then 0 else -4365365079138054099008625000000000
    | _ => 0
  | 13 => match h with
    | 0 => if f == 2 then 0 else 4935332979278200796142562500000000
    | 1 => if f == 2 then 4615571730244764034229312500000000 else 4616291856169525234905500000000000
    | 2 => if f == 2 then 4295067961014813585782437500000000 else 4296673958021180177280250000000000
    | 3 => if f == 2 then 3973855981298356266292437500000000 else 3976394571463262386540125000000000
    | 4 => if f == 2 then 3652030788467501427097687500000000 else 3655384270134622582013062500000000
    | 5 => if f == 2 then 3329736632969668778266062500000000 else 3333603861320039709408250000000000
    | 6 => if f == 2 then 3007154118455127549521750000000000 else 3011062813285763687653375000000000
    | 7 => if f == 2 then 2684493544942332030023250000000000 else 2687839741691569970279062500000000
    | 8 => if f == 2 then 2361995313878368185214500000000000 else 2364102069932832188511625000000000
    | 9 => if f == 2 then 2039939657895483428796375000000000 else 2040120212984103429678750000000000
    | 10 => match f with | 0 => 1710784775253052230980062500000000 | 1 => 1716269906620239030617062500000000 | _ => 1716269906620239030617000000000000
    | 11 => match f with | 0 => 1356010238206240143916437500000000 | 1 => 1383042299963787996903687500000000 | _ => 1383042299963787996903625000000000
    | 12 => match f with | 0 => 915168796771162981310034667968750 | 1 => 1008006107690747508919562500000000 | _ => 1008006107690747508919500000000000
    | 13 => match f with | 0 => 23524061807021122126312500000000 | 1 => 464007935152585862128500000000000 | _ => 464007935152585862128500000000000
    | 14 => if f == 2 then 0 else -763601484778608698547125000000000
    | 15 => if f == 2 then 0 else -1452976912019693465217250000000000
    | 16 => if f == 2 then 0 else -2052364989082592731281312500000000
    | 17 => if f == 2 then 0 else -2569770314322333776779875000000000
    | 18 => if f == 2 then 0 else -3012958321375247908525125000000000
    | 19 => if f == 2 then 0 else -3389273291918570838512437500000000
    | 20 => if f == 2 then 0 else -3705726309737501480413312500000000
    | 21 => if f == 2 then 0 else -3969229154174934361349750000000000
    | 22 => if f == 2 then 0 else -4186767649411214539582875000000000
    | _ => 0
  | 14 => match h with
    | 0 => if f == 2 then 0 else 5325272129744359815432125000000000
    | 1 => if f == 2 then 5006333266559397815105125000000000 else 5006935953906391416447312500000000
    | 2 => if f == 2 then 4686687873820663155158750000000000 else 4688126541591968588184750000000000
    | 3 => if f == 2 then 4366300035119444923616187500000000 else 4368740495309377703184187500000000
    | 4 => if f == 2 then 4045193235524121972273875000000000 else 4048671436463557204085437500000000
    | 5 => if f == 2 then 3723447868636634067505312500000000 else 3727820697806377069330687500000000
    | 6 => if f == 2 then 3401190286597160999940500000000000 else 3406113234123111564444187500000000
    | 7 => if f == 2 then 3078581433906049298061437500000000 else 3083519118285582814661375000000000
    | 8 => if f == 2 then 2755813119147632626560875000000000 else 2760079895092389560418312500000000
    | 9 => if f == 2 then 2433112917262989937955812500000000 else 2435937254095493250754125000000000
    | 10 => if f == 2 then 2110759737985186557703625000000000 else 2111358911717708517073250000000000
    | 11 => match f with | 0 => 1781348619947397808912500000000000 | 1 => 1786753487992871866449812500000000 | _ => 1786753487992871866449812500000000
    | 12 => match f with | 0 => 1425192488502876941623937500000000 | 1 => 1452836196065773218676875000000000 | _ => 1452836196065773218676812500000000
    | 13 => match f with | 0 => 985566396522790902949268066406250 | 1 => 1075851685216128406729562500000000 | _ => 1075851685216128406729500000000000
    | 14 => match f with | 0 => 78968481849383794049500000000000 | 1 => 525868362484143961588250000000000 | _ => 525868362484143961588187500000000
    | 15 => if f == 2 then 0 else -720391484498372140028000000000000
    | 16 => if f == 2 then 0 else -1419980702678464786783250000000000
    | 17 => if f == 2 then 0 else -2028096083479883171313562500000000
    | 18 => if f == 2 then 0 else -2553017801822297660762937500000000
    | 19 => if f == 2 then 0 else -3002497381250988942855937500000000
    | 20 => if f == 2 then 0 else -3383667277647305737046750000000000
    | 21 => if f == 2 then 0 else -3703348771108369699065000000000000
    | 22 => if f == 2 then 0 else -3968537176812169830807500000000000
    | _ => 0
  | 15 => match h with
    | 0 => if f == 2 then 0 else 5714349677990765636413375000000000
    | 1 => if f == 2 then 5396130816096198522898875000000000 else 5396591902290685984323687500000000
    | 2 => if f == 2 then 5077307724092613643671937500000000 else 5078487264826246336518562500000000
    | 3 => if f == 2 then 4757791421149224454176562500000000 else 4759936011676491646527000000000000
    | 4 => if f == 2 then 4437539805529079464767875000000000 else 4440822339266777368785562500000000
    | 5 => if f == 2 then 4116565819338766865211437500000000 else 4121018708974812686414062500000000
    | 6 => if f == 2 then 3794934157127399141497375000000000 else 3800394931257868925289750000000000
    | 7 => if f == 2 then 3472750138450491406164062500000000 else 3478833724410596792069437500000000
    | 8 => if f == 2 then 3150149341970207355772875000000000 else 3156254234088596161118937500000000
    | 9 => if f == 2 then 2827296722039149682687625000000000 else 2832644117001674591919562500000000
    | 10 => if f == 2 then 2504396817886393094850125000000000 else 2508098874048064423390625000000000
    | 11 => if f == 2 then 2181717338013829271913562500000000 else 2182863804691605641422687500000000
    | 12 => match f with | 0 => 1852164581408902928716937500000000 | 1 => 1857369093216889191838000000000000 | _ => 1857369093216889191837937500000000
    | 13 => match f with | 0 => 1494658915790314508559687500000000 | 1 => 1522779796238005978694000000000000 | _ => 1522779796238005978693937500000000
    | 14 => match f with | 0 => 1055963996274418824588501464843750 | 1 => 1143892434822340334320937500000000 | _ => 1143892434822340334320875000000000
    | 15 => match f with | 0 => 134662004388407761561562500000000 | 1 => 588011610395357547792125000000000 | _ => 588011610395357547792062500000000
    | 16 => if f == 2 then 0 else -676728570587842316801875000000000
    | 17 => if f == 2 then 0 else -1386525094394709906431125000000000
    | 18 => if f == 2 then 0 else -2003653871409452760427187500000000
    | 19 => if f == 2 then 0 else -2536623063433268416622812500000000
    | 20 => if f == 2 then 0 else -2992945452306005339024625000000000
    | 21 => if f == 2 then 0 else -3379229608581502871379875000000000
    | 22 => if f == 2 then 0 else -3701933876624160316305312500000000
    | _ => 0
  | 16 => match h with
    | 0 => if f == 2 then 0 else 6102720292735307433411750000000000
    | 1 => if f == 2 then 5785066868917834360849875000000000 else 5785386459191667776085375000000000
    | 2 => if f == 2 then 5466947512381252543058687500000000 else 5467827685342613179841500000000000
    | 3 => if f == 2 then 5148244835889455227064375000000000 else 5149963833510586874877437500000000
    | 4 => if f == 2 then 4828869044565539132088750000000000 else 4831693442956956425017187500000000
    | 5 => if f == 2 then 4508773871493050473874562500000000 else 4512892215073299505565875000000000
    | 6 => if f == 2 then 4187963183183231216198937500000000 else 4193414184071201532558875000000000
    | 7 => if f == 2 then 3866486057295852602601625000000000 else 3873097545915264229897625000000000
    | 8 => if f == 2 then 3544424376466951396381375000000000 else 3551777710528166967918125000000000
    | 9 => if f == 2 then 3221882269687679145108250000000000 else 3229310525056087020121500000000000
    | 10 => if f == 2 then 2898987200092224725459687500000000 else 2905608403261514045795875000000000
    | 11 => if f == 2 then 2575905637131593697688687500000000 else 2580690674271814635359437500000000
    | 12 => if f == 2 then 2252876838558175133986000000000000 else 2254745985506665867633812500000000
    | 13 => match f with | 0 => 1923373503640060721518062500000000 | 1 => 1928198102325393195124062500000000 | _ => 1928198102325393195124000000000000
    | 14 => match f with | 0 => 1564605924124086629669187500000000 | 1 => 1592984277346740451881812500000000 | _ => 1592984277346740451881750000000000
    | 15 => match f with | 0 => 1126361596026046746227812500000000 | 1 => 1212284894053718570689562500000000 | _ => 1212284894053718570689562500000000
    | 16 => match f with | 0 => 190800514064995848300375000000000 | 1 => 650664481531582706922437500000000 | _ => 650664481531582706922375000000000
    | 17 => if f == 2 then 0 else -632256589154468640436062500000000
    | 18 => if f == 2 then 0 else -1352247081158122513966062500000000
    | 19 => if f == 2 then 0 else -1978895699255478844798562500000000
    | 20 => if f == 2 then 0 else -2520820372413730577257250000000000
    | 21 => if f == 2 then 0 else -2984813280973810438693250000000000
    | 22 => if f == 2 then 0 else -3376358360813483543274375000000000
    | _ => 0
  | 17 => match h with
    | 0 => if f == 2 then 0 else 6490572755955311459032750000000000
    | 1 => if f == 2 then 6173315871971065360563562500000000 else 6173513849451623393716625000000000
    | 2 => if f == 2 then 5855736424395973680095062500000000 else 5856327948692867552575187500000000
    | 3 => if f == 2 then 5537713019632399411629437500000000 else 5538960977520579646928687500000000
    | 4 => if f == 2 then 5219131652862396142279625000000000 else 5221339388148092659902000000000000
    | 5 => if f == 2 then 4899904534300575572013375000000000 else 4903365364075863694796500000000000
    | 6 => if f == 2 then 4579984549008568171140375000000000 else 4584912297372902680255875000000000
    | 7 => if f == 2 then 4259369769970840070187937500000000 else 4265821789166160883428000000000000
    | 8 => if f == 2 then 3938095875226302214914625000000000 else 3945904270549598015225000000000000
    | 9 => if f == 2 then 3616220841054325309867187500000000 else 3624946451693898433186125000000000
    | 10 => if f == 2 then 3293812032042892602952375000000000 else 3302730072026702214107000000000000
    | 11 => if f == 2 then 2970946932513027752525750000000000 else 2979067516095885351468437500000000
    | 12 => if f == 2 then 2647732710704503881506437500000000 else 2653860064950443578478875000000000
    | 13 => if f == 2 then 2324351142717962566671750000000000 else 2327182557998563273295687500000000
    | 14 => match f with | 0 => 1995220516432314257310937500000000 | 1 => 1999391913188521594536562500000000 | _ => 1999391913188521594536500000000000
    | 15 => match f with | 0 => 1635386443203347900082562500000000 | 1 => 1663658898985004094453062500000000 | _ => 1663658898985004094453062500000000
    | 16 => match f with | 0 => 1196759195777674667867000000000000 | 1 => 1281315419187829058864937500000000 | _ => 1281315419187829058864937500000000
    | 17 => match f with | 0 => 247731789961108316100500000000000 | 1 => 714224569562390359211062500000000 | _ => 714224569562390359211000000000000
    | 18 => if f == 2 then 0 else -586343214594686998504312500000000
    | 19 => if f == 2 then 0 else -1316543320950948949571375000000000
    | 20 => if f == 2 then 0 else -1953717928618077413280000000000000
    | 21 => if f == 2 then 0 else -2506258183391987755316437500000000
    | 22 => if f == 2 then 0 else -2979039313037968401482250000000000
    | _ => 0
  | 18 => match h with
    | 0 => if f == 2 then 0 else 6878089197237596872196812500000000
    | 1 => if f == 2 then 6561077933046934370513562500000000 else 6561185505934547199556000000000000
    | 2 => if f == 2 then 6243868227965511721331250000000000 else 6244220913458997215031937500000000
    | 3 => if f == 2 then 5926353957271829456180000000000000 else 5927165142309174853294500000000000
    | 4 => if f == 2 then 5608419016818052161796375000000000 else 5609974306458594728364187500000000
    | 5 => if f == 2 then 5289955268797835894355312500000000 else 5292585778935038268123812500000000
    | 6 => if f == 2 then 4970880636928811566071187500000000 else 4974911807403364876378625000000000
    | 7 => if f == 2 then 4651152099189611247969562500000000 else 4656832089697515500120437500000000
    | 8 => if f == 2 then 4330767712589008472217937500000000 else 4338186049151008615494625000000000
    | 9 => if f == 2 then 4009755317979095674223562500000000 else 4018766471287138256504937500000000
    | 10 => if f == 2 then 3688152321930022355052437500000000 else 3698317640386589490665062500000000
    | 11 => if f == 2 then 3365987165492853467968875000000000 else 3376543289718091962900125000000000
    | 12 => if f == 2 then 3043275101859562683214500000000000 else 3053132573447186173702625000000000
    | 13 => if f == 2 then 2720036413461680424609812500000000 else 2727815568321947547334500000000000
    | 14 => if f == 2 then 2396348809342203053904250000000000 else 2400462493312360011914937500000000
    | 15 => match f with | 0 => 2068139917000093150459562500000000 | 1 => 2071240551621156216474937500000000 | _ => 2071240551621156216474875000000000
    | 16 => match f with | 0 => 1707627146075719107687625000000000 | 1 => 1735197034527094550775812500000000 | _ => 1735197034527094550775812500000000
    | 17 => match f with | 0 => 1267156795529302589506250000000000 | 1 => 1351481130510429108435250000000000 | _ => 1351481130510429108435250000000000
    | 18 => match f with | 0 => 306123582062966497244187500000000 | 1 => 779447037449614557378937500000000 | _ => 779447037449614557378875000000000
    | 19 => if f == 2 then 0 else -537774356024458605038812500000000
    | 20 => if f == 2 then 0 else -1278390950561075884124437500000000
    | 21 => if f == 2 then 0 else -1928414580491344743336000000000000
    | 22 => if f == 2 then 0 else -2494775105000686494158812500000000
    | _ => 0
  | 19 => match h with
    | 0 => if f == 2 then 0 else 7265415931052435360979875000000000
    | 1 => if f == 2 then 6948536740699591165904187500000000 else 6948586674515774958418562500000000
    | 2 => if f == 2 then 6631550794865299203000375000000000 else 6631733522642113434933062500000000
    | 3 => if f == 2 then 6314378289045964944085375000000000 else 6314842830570995005987000000000000
    | 4 => if f == 2 then 5996918179021929521635812500000000 else 5997893617876274846435625000000000
    | 5 => if f == 2 then 5679061248126228269995937500000000 else 5680853966362639080256687500000000
    | 6 => if f == 2 then 5360708201702879872453687500000000 else 5363675906821625225138437500000000
    | 7 => if f == 2 then 5041787389714394392871375000000000 else 5046288361476579470218562500000000
    | 8 => if f == 2 then 4722266538042160486252312500000000 else 4728587755429072387593000000000000
    | 9 => if f == 2 then 4402152214657021227887937500000000 else 4410426153498920081420250000000000
    | 10 => if f == 2 then 4081474220376578309371062500000000 else 4091597402314753135710937500000000
    | 11 => if f == 2 then 3760258772478145600499750000000000 else 3771823054049199038585750000000000
    | 12 => if f == 2 then 3438500645465461603085937500000000 else 3450742246378033383708062500000000
    | 13 => if f == 2 then 3116147058779973264397375000000000 else 3127913771111443423958250000000000
    | 14 => if f == 2 then 2793102971514054397384625000000000 else 2802844866490497984119187500000000
    | 15 => if f == 2 then 2469273945401896538346125000000000 else 2475070106689313661184062500000000
    | 16 => match f with | 0 => 2142916720655517995662750000000000 | 1 => 2144314384947106803675250000000000 | _ => 2144314384947106803675187500000000
    | 17 => match f with | 0 => 1782235992307933372558750000000000 | 1 => 1808241907242462809938875000000000 | _ => 1808241907242462809938812500000000
    | 18 => match f with | 0 => 1337554395280930511145435302734375 | 1 => 1423718223507570689577687500000000 | _ => 1423718223507570689577625000000000
    | 19 => match f with | 0 => 367423703964740291621312500000000 | 1 => 847896778915107235539312500000000 | _ => 847896778915107235539250000000000
    | 20 => if f == 2 then 0 else -483917625090747278421500000000000
    | 21 => if f == 2 then 0 else -1236196161646593714552687500000000
    | 22 => if f == 2 then 0 else -1905892098435398581208625000000000
    | _ => 0
  | 20 => match h with
    | 0 => if f == 2 then 0 else 7652651689041686964110187500000000
    | 1 => if f == 2 then 7335832595354026251042000000000000 else 7335851637916916820456312500000000
    | 2 => if f == 2 then 7018964506657075080400625000000000 else 7019044368506813736978125000000000
    | 3 => if f == 2 then 6701996106793750416754875000000000 else 6702225201642319645438500000000000
    | 4 => if f == 2 then 6384851567589943144606687500000000 else 6385386525281829671765250000000000
    | 5 => if f == 2 then 6067436192816745114013062500000000 else 6068516039134989347623312500000000
    | 6 => if f == 2 then 5749650227244477795199562500000000 else 5751594017798903370040375000000000
    | 7 => if f == 2 then 5431407323431117659774750000000000 else 5434589102201310348982937500000000
    | 8 => if f == 2 then 5112651990214785296654500000000000 else 5117451935565925206248375000000000
    | 9 => if f == 2 then 4793370218272651565002500000000000 else 4800105738279568570620312500000000
    | 10 => if f == 2 then 4473586822898281963484625000000000 else 4482432716861541476641562500000000
    | 11 => if f == 2 then 4153346214898670923313937500000000 else 4164255152313957061213937500000000
    | 12 => if f == 2 then 3832679462885344962379687500000000 else 3845310382814976667846562500000000
    | 13 => if f == 2 then 3511566334337376120011062500000000 else 3525220210092598961539312500000000
    | 14 => if f == 2 then 3189902890873337799453000000000000 else 3203458461803056601039812500000000
    | 15 => if f == 2 then 2867481842543741940742437500000000 else 2879327099929788709250187500000000
    | 16 => if f == 2 then 2544000952951955732745375000000000 else 2551963714827029889325062500000000
    | 17 => if f == 2 then 2219470678745899350115250000000000 else 2220424376397265540646562500000000
    | 18 => match f with | 0 => 1860592879331172013449812500000000 | 1 => 1883917627603425957044375000000000 | _ => 1883917627603425957044312500000000
    | 19 => match f with | 0 => 1407951995032558432784668701171875 | 1 => 1499895558012069322666187500000000 | _ => 1499895558012069322666125000000000
    | 20 => match f with | 0 => 435533919588620587961000000000000 | 1 => 922903140535526285374062500000000 | _ => 922903140535526285374062500000000
    | 21 => if f == 2 then 0 else -417678905571387766417750000000000
    | 22 => if f == 2 then 0 else -1192802801354987370073437500000000
    | _ => 0
  | 21 => match h with
    | 0 => if f == 2 then 0 else 8039851751527517139687062500000000
    | 1 => if f == 2 then 7723054930202481514126875000000000 else 7723060522751487255818437500000000
    | 2 => if f == 2 then 7406239738244536313612250000000000 else 7406267794674528737748625000000000
    | 3 => if f == 2 then 7089378853215461751988750000000000 else 7089472472749585168816750000000000
    | 4 => if f == 2 then 6772424490718492715074687500000000 else 6772672675016856734605250000000000
    | 5 => if f == 2 then 6455307478074710331797687500000000 else 6455865176323538875780125000000000
    | 6 => if f == 2 then 6137943993832608308892125000000000 else 6139044470195961506888187500000000
    | 7 => if f == 2 then 5820249780404411198448562500000000 else 5822201194755669967880562500000000
    | 8 => if f == 2 then 5502158024064021604218750000000000 else 5505319510027027760904812500000000
    | 9 => if f == 2 then 5183635402157168666906812500000000 else 5188372764457157241038687500000000
    | 10 => if f == 2 then 4864691078405500404186000000000000 else 4871316406864144651053000000000000
    | 11 => if f == 2 then 4545372687742295491140875000000000 else 4554076537257155319773937500000000
    | 12 => if f == 2 then 4225746015907551255592875000000000 else 4236531705031216086666437500000000
    | 13 => if f == 2 then 3905860705107618772995125000000000 else 3918484569113150735483000000000000
    | 14 => if f == 2 then 3585708285372624802663937500000000 else 3599619015203717357671500000000000
    | 15 => if f == 2 then 3265177977229155359826812500000000 else 3279437903944271711380750000000000
    | 16 => if f == 2 then 2944009442476114970256562500000000 else 2957178461796741871043187500000000
    | 17 => if f == 2 then 2621747910213800182823750000000000 else 2631710402700847253938000000000000
    | 18 => if f == 2 then 2298065375280406782460625000000000 else 2301445160943408635518500000000000
    | 19 => match f with | 0 => 1945005045168550090071500000000000 | 1 => 1964342616774949770229187500000000 | _ => 1964342616774949770229125000000000
    | 20 => match f with | 0 => 1478349594784186354423902099609375 | 1 => 1583076388725174890628312500000000 | _ => 1583076388725174890628250000000000
    | 21 => match f with | 0 => 529694744830789526939125000000000 | 1 => 1008842498565600204789062500000000 | _ => 1008842498565600204789000000000000
    | 22 => if f == 2 then 0 else -336041660107192468126875000000000
    | _ => 0
  | 22 => match h with
    | 0 => if f == 2 then 0 else 8427041031142664775526375000000000
    | 1 => if f == 2 then 8110250547351414015932625000000000 else 8110251634845547666792500000000000
    | 2 => if f == 2 then 7793455095295926492713187500000000 else 7793462077027237544220750000000000
    | 3 => if f == 2 then 7476644074797183632760000000000000 else 7476672225534031032852937500000000
    | 4 => if f == 2 then 7159795330896738615910812500000000 else 7159881840086467450946875000000000
    | 5 => if f == 2 then 6842871717410275303835500000000000 else 6843090483812800104425750000000000
    | 6 => if f == 2 then 6525821894565943002958187500000000 else 6526297362400762276786250000000000
    | 7 => if f == 2 then 6208586996224082612269312500000000 else 6209501031646232665295250000000000
    | 8 => if f == 2 then 5891112297640227768283875000000000 else 5892698865723536174074312500000000
    | 9 => if f == 2 then 5573360553286082203513250000000000 else 5575886090404172628798812500000000
    | 10 => if f == 2 then 5255323112362407231065312500000000 else 5259054025272687167060562500000000
    | 11 => if f == 2 then 4937025462661210664643750000000000 else 4942186887755525493571875000000000
    | 12 => if f == 2 then 4618522820731595013870187500000000 else 4625255982264407071446000000000000
    | 13 => if f == 2 then 4299884306763148084989250000000000 else 4308209135002458197252437500000000
    | 14 => if f == 2 then 3981167959584767326013562500000000 else 3990951484520817592026750000000000
    | 15 => if f == 2 then 3662389667396419830286000000000000 else 3673310555457919294015437500000000
    | 16 => if f == 2 then 3343484467974434417148562500000000 else 3354972756247279736393875000000000
    | 17 => if f == 2 then 3024247001542687015896125000000000 else 3035367920404383343117312500000000
    | 18 => if f == 2 then 2704233431504112861198812500000000 else 2713459381593747248649875000000000
    | 19 => if f == 2 then 2382934088155344790337000000000000 else 2387362291932675333835250000000000
    | 20 => match f with | 0 => 2039928248230300908166750000000000 | 1 => 2053649655270811018389562500000000 | _ => 2053649655270811018389500000000000
    | 21 => match f with | 0 => 1587817017532767520908562500000000 | 1 => 1681142556715669410482125000000000 | _ => 1681142556715669410482062500000000
    | 22 => match f with | 0 => 678238747922984213272562500000000 | 1 => 1118313299987511508775375000000000 | _ => 1118313299987511508775375000000000
    | _ => 0
  | _ => 0
private def cert_9_20_1_2CoreUQ (a h f : Nat) : UQ := ⟨cert_9_20_1_2Num a h f, cert_9_20_1_2Den⟩

private def cert_9_20_1_2Params : CertParams :=
  ⟨⟨9, 20⟩, ⟨1, 2⟩, ⟨761483654411, 1000000000000⟩, ⟨55107641934266851560624269439, 72057594037927936000000000000⟩,
   ⟨11, 20⟩, ⟨9, 11⟩, ⟨238516345589, 100000000000⟩, ⟨238516345589, 1000000000000⟩,
   ⟨11, 40⟩, ⟨11, 40⟩, 22, 295147905179352825856000000000000⟩

private theorem cert_9_20_1_2_chk : checkCertUQ cert_9_20_1_2Params cert_9_20_1_2CoreUQ = true := by decide +kernel

/-- Global upper bound at (9/20, 1/2): global infinite-state upper bound and asymptotic UpperRate. -/
theorem cert_9_20_1_2_global :
    (∀ r w, Policy (9 / 20 : Rat) (1 / 2 : Rat) 0 0 0 r w → r ≤ (761483654411 / 1000000000000 : Rat) * w) ∧
    (∀ R W : Nat → Rat, (∀ n, Policy (9 / 20 : Rat) (1 / 2 : Rat) 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W (761483654411 / 1000000000000 : Rat)) := by
  have h := (cert_uq_sound cert_9_20_1_2Params cert_9_20_1_2CoreUQ (fun _ _ _ => rfl) cert_9_20_1_2_chk).2
  have hα : cert_9_20_1_2Params.α.toRat = (9 / 20 : Rat) := by decide +kernel
  have hγ : cert_9_20_1_2Params.γ.toRat = (1 / 2 : Rat) := by decide +kernel
  have hρ : cert_9_20_1_2Params.ρ.toRat = (761483654411 / 1000000000000 : Rat) := by decide +kernel
  rw [hα, hγ, hρ] at h
  exact h

/-- All 5 `gamma = 1` regimes in Table 3 certified globally via `gamma1_global_optimality`. -/
theorem all_5_gamma1_table3_global :
    (∀ r w, Policy (1/4 : Rat) 1 0 0 0 r w → r ≤ (1/3 : Rat) * w) ∧
    (∀ r w, Policy (3/10 : Rat) 1 0 0 0 r w → r ≤ (3/7 : Rat) * w) ∧
    (∀ r w, Policy (7/20 : Rat) 1 0 0 0 r w → r ≤ (7/13 : Rat) * w) ∧
    (∀ r w, Policy (2/5 : Rat) 1 0 0 0 r w → r ≤ (2/3 : Rat) * w) ∧
    (∀ r w, Policy (9/20 : Rat) 1 0 0 0 r w → r ≤ (9/11 : Rat) * w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := (gamma1_global_optimality (1/4) (by grind) (by grind)).2.1
    rw [show (1/4 : Rat) / (1 - 1/4) = 1/3 by grind] at h; exact h
  · have h := (gamma1_global_optimality (3/10) (by grind) (by grind)).2.1
    rw [show (3/10 : Rat) / (1 - 3/10) = 3/7 by grind] at h; exact h
  · have h := (gamma1_global_optimality (7/20) (by grind) (by grind)).2.1
    rw [show (7/20 : Rat) / (1 - 7/20) = 7/13 by grind] at h; exact h
  · have h := (gamma1_global_optimality (2/5) (by grind) (by grind)).2.1
    rw [show (2/5 : Rat) / (1 - 2/5) = 2/3 by grind] at h; exact h
  · have h := (gamma1_global_optimality (9/20) (by grind) (by grind)).2.1
    rw [show (9/20 : Rat) / (1 - 9/20) = 9/11 by grind] at h; exact h

end Nakamoto2.GlobalCerts
