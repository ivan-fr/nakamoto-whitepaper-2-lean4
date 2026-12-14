/-
  Nakamoto2/GlobalParam.lean
  Pure-kernel Lean 4.36.0 proofs (ZERO Mathlib, ZERO sorry, ZERO native_decide)
  Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-4165)

  Universal parametric infinite-state SSZ selfish-mining MDP formalization:
  1. Parametric finite policy trees `Policy α γ a h f r w` with full history dependence
     and arbitrary rational randomization.
  2. Universal policy-tree telescoping theorem `expected_bound_param`, finite upper bound
     `finite_upper_bound_param`, honest attainment `honest_policy_param`, and asymptotic
     `UpperRate` / sharpness theorem `sharp_honest_rate_param`.
  3. Universal global infinite-state optimality at `γ = 1` for EVERY `α ∈ (0, 1/2)`:
     `gamma1_global_optimality` (`ρ*(α, 1) ≤ α / (1 - α)` across all infinite states and
     all settled policy trees, covering all 5 `γ = 1` regimes in Table 3 simultaneously).
  4. Complete formalization of the General Infinite-State Extension Theorem (Section 4.1):
     `general_infinite_bellman_param` proves ONCE AND FOR ALL that for ANY rational
     `(α, γ, ρ, k0)`, ANY core radius `M`, and ANY finite core table `vCore`, the finite
     core+seam+edge+slope checks imply ALL infinitely many Bellman inequalities
     `∀ a h f, Cell α γ ρ V a h f`, ALL finite policy-tree bounds `r ≤ ρ * w`, AND
     `Accounting.UpperRate R W ρ`!
-/

import Nakamoto2.Accounting
import Nakamoto2.Section11Theory
import Std

namespace Nakamoto2.GlobalParam

open Nakamoto2.Section11Theory

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-! ### Part 1: Parametric Infinite-State Policy Trees & Bellman Cell Predicate -/

/-- Parametric finite policy trees for the SSZ selfish-mining MDP at `(α, γ)`.
    Outputs `(r, w)` are expected attacker blocks and expected canonical blocks
    including the live honest branch at terminal settlement. -/
inductive Policy (α γ : Rat) : Nat → Nat → Nat → Rat → Rat → Prop where
  | settle (a h f : Nat) : Policy α γ a h f 0 h
  | adopt {a h f : Nat} {r w : Rat} :
      Policy α γ 0 0 0 r w → Policy α γ a h f r (h + w)
  | override {a h f : Nat} {r w : Rat} :
      a > h → Policy α γ (a - h - 1) 0 0 r w →
      Policy α γ a h f (h + 1 + r) (h + 1 + w)
  | wait {a h f : Nat} {r w s v : Rat} :
      f ≠ 2 → Policy α γ (a + 1) h 0 r w → Policy α γ a (h + 1) 1 s v →
      Policy α γ a h f (α * r + (1 - α) * s) (α * w + (1 - α) * v)
  | matchFork {a h : Nat} {r w : Rat} :
      a ≥ h → h ≥ 1 → Policy α γ a h 2 r w → Policy α γ a h 1 r w
  | active {a h : Nat} {r w s v t u : Rat} :
      Policy α γ (a + 1) h 2 r w → Policy α γ (a - h) 1 1 s v → Policy α γ a (h + 1) 1 t u →
      Policy α γ a h 2
        (α * r + γ * (1 - α) * (h + s) + (1 - γ) * (1 - α) * t)
        (α * w + γ * (1 - α) * (h + v) + (1 - γ) * (1 - α) * u)
  | mix {a h f : Nat} {r w s v p : Rat} :
      0 ≤ p → p ≤ 1 → Policy α γ a h f r w → Policy α γ a h f s v →
      Policy α γ a h f (p * r + (1 - p) * s) (p * w + (1 - p) * v)

/-- Bellman superharmonic inequalities at state `(a, h, f)` for parameters `(α, γ, ρ)`
    and potential `V : Nat → Nat → Nat → Rat`. -/
def Cell (α γ ρ : Rat) (V : Nat → Nat → Nat → Rat) (a h f : Nat) : Prop :=
  -(ρ * (h : Rat)) ≤ V a h f ∧
  (a > h → (1 - ρ) * ((h : Rat) + 1) + V (a - h - 1) 0 0 ≤ V a h f) ∧
  (f ≠ 2 → α * V (a + 1) h 0 + (1 - α) * V a (h + 1) 1 ≤ V a h f) ∧
  (f = 2 → α * V (a + 1) h 2 +
    γ * (1 - α) * ((1 - ρ) * (h : Rat) + V (a - h) 1 1) +
    (1 - γ) * (1 - α) * V a (h + 1) 1 ≤ V a h f) ∧
  (f = 1 → a ≥ h → h ≥ 1 → V a h 2 ≤ V a h f)

instance (α γ ρ : Rat) (V : Nat → Nat → Nat → Rat) (a h f : Nat) :
    Decidable (Cell α γ ρ V a h f) := by
  unfold Cell; infer_instance

/-- Universal policy-tree telescoping theorem: any global superharmonic potential `V`
    with `V 0 0 0 = 0` bounds `r - ρ * w ≤ V a h f` across ALL finite policy trees. -/
theorem expected_bound_param {α γ ρ : Rat} {V : Nat → Nat → Nat → Rat}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hroot : V 0 0 0 = 0)
    (hbell : ∀ a h f, f < 3 → (f = 2 → a ≥ h ∧ h ≥ 1) → Cell α γ ρ V a h f)
    {a h f : Nat} {r w : Rat} (tree : Policy α γ a h f r w)
    (tag : f < 3) (valid : f = 2 → a ≥ h ∧ h ≥ 1) :
    r - ρ * w ≤ V a h f := by
  induction tree with
  | settle =>
    have := (hbell _ _ _ tag valid).1
    grind
  | adopt _ ih =>
    have := (hbell _ _ _ tag valid).1
    have h0 := ih (by decide) (by omega)
    grind
  | override gt _ ih =>
    have := (hbell _ _ _ tag valid).2.1 gt
    have h0 := ih (by decide) (by omega)
    grind
  | @wait a h f r w s v ne _ _ ih jh =>
    have hc := (hbell a h f tag valid).2.2.1 ne
    have hi := ih (by decide) (by omega)
    have hj := jh (by decide) (by omega)
    have h1 := Rat.mul_nonneg hα0 (show 0 ≤ V (a + 1) h 0 - (r - ρ * w) by grind)
    have h2 := Rat.mul_nonneg (show 0 ≤ 1 - α by grind) (show 0 ≤ V a (h + 1) 1 - (s - ρ * v) by grind)
    grind
  | matchFork ge pos _ ih =>
    have hc := (hbell _ _ _ tag valid).2.2.2.2 rfl ge pos
    exact Rat.le_trans (ih (by decide) (by omega)) hc
  | @active a h r w s v t u _ _ _ ih jh kh =>
    have hc := (hbell a h 2 tag valid).2.2.2.1 rfl
    have hi := ih (by decide) (by omega)
    have hj := jh (by decide) (by omega)
    have hk := kh (by decide) (by omega)
    have h1 := Rat.mul_nonneg hα0 (show 0 ≤ V (a + 1) h 2 - (r - ρ * w) by grind)
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg hγ0 (show 0 ≤ 1 - α by grind))
      (show 0 ≤ V (a - h) 1 1 - (s - ρ * v) by grind)
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1 - γ by grind) (show 0 ≤ 1 - α by grind))
      (show 0 ≤ V a (h + 1) 1 - (t - ρ * u) by grind)
    grind
  | @mix a h f r w s v p lo hi _ _ ih jh =>
    have h1 := Rat.mul_nonneg lo (show 0 ≤ V a h f - (r - ρ * w) by have := ih tag valid; grind)
    have h2 := Rat.mul_nonneg (show 0 ≤ 1 - p by grind)
      (show 0 ≤ V a h f - (s - ρ * v) by have := jh tag valid; grind)
    grind

theorem finite_upper_bound_param {α γ ρ : Rat} {V : Nat → Nat → Nat → Rat}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hroot : V 0 0 0 = 0)
    (hbell : ∀ a h f, f < 3 → (f = 2 → a ≥ h ∧ h ≥ 1) → Cell α γ ρ V a h f) :
    ∀ r w, Policy α γ 0 0 0 r w → r ≤ ρ * w := by
  intro r w tree
  have := expected_bound_param hα0 hα1 hγ0 hγ1 hroot hbell tree (by decide) (by omega)
  grind

/-- Honest mining policy tree of depth `n` achieves expected `(n * α, n)` for ALL `(α, γ)`. -/
theorem honest_policy_param (α γ : Rat) (n : Nat) :
    Policy α γ 0 0 0 ((n : Rat) * α) (n : Rat) := by
  induction n with
  | zero =>
    have h0 : ((0 : Nat) : Rat) * α = 0 := by grind
    rw [h0]
    exact Policy.settle 0 0 0
  | succ n ih =>
    have step := Policy.wait (α := α) (γ := γ) (a := 0) (h := 0) (f := 0) (by decide)
      (Policy.override (a := 1) (h := 0) (by decide) ih)
      (Policy.adopt (a := 0) (h := 1) (f := 1) ih)
    have hr : α * (((0 : Nat) : Rat) + 1 + (n : Rat) * α) + (1 - α) * ((n : Rat) * α) =
        ((n + 1 : Nat) : Rat) * α := by
      rw [Rat.natCast_add]; grind
    have hw : α * (((0 : Nat) : Rat) + 1 + (n : Rat)) + (1 - α) * (((1 : Nat) : Rat) + (n : Rat)) =
        ((n + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add]; grind
    rw [hr, hw] at step
    exact step

/-- Asymptotic `UpperRate` corollary from any finite policy-tree upper bound `r ≤ ρ * w`. -/
theorem upper_rate_param {α γ ρ : Rat}
    (hbound : ∀ r w, Policy α γ 0 0 0 r w → r ≤ ρ * w) :
    ∀ R W : Nat → Rat, (∀ n, Policy α γ 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W ρ := by
  intro R W hpol hpos ε hε
  obtain ⟨N, hN⟩ := hpos
  refine ⟨N, fun n hn => ⟨hN n hn, ?_⟩⟩
  have hf := hbound (R n) (W n) (hpol n)
  have := Rat.mul_pos hε (hN n hn)
  grind

/-- Sharpness characterization when `ρ = α` (exact honesty):
    `UpperRate R W b` holds for all settled policy sequences iff `α ≤ b`. -/
theorem sharp_honest_rate_param {α γ : Rat}
    (hbound : ∀ r w, Policy α γ 0 0 0 r w → r ≤ α * w) (b : Rat) :
    (∀ R W : Nat → Rat, (∀ n, Policy α γ 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W b) ↔ α ≤ b := by
  constructor
  · intro h
    have hon := h (fun n => ((n + 1 : Nat) : Rat) * α) (fun n => ((n + 1 : Nat) : Rat))
      (fun n => honest_policy_param α γ (n + 1))
      ⟨0, fun n _ => rat_natCast_pos (Nat.succ_pos n)⟩
    apply Classical.byContradiction
    intro hb
    obtain ⟨N, hN⟩ := hon ((α - b) / 2) (by grind)
    obtain ⟨hpos, hlim⟩ := hN N (by omega)
    have := Rat.mul_pos (show 0 < α - (b + (α - b) / 2) by grind) hpos
    grind
  · intro hb R W hpol hpos ε hε
    obtain ⟨N, hN⟩ := hpos
    refine ⟨N, fun n hn => ⟨hN n hn, ?_⟩⟩
    have hf := hbound (R n) (W n) (hpol n)
    have := Rat.mul_pos (show 0 < b + ε - α by grind) (hN n hn)
    grind

/-! ### Part 2: Universal Global Infinite-State Optimality at `γ = 1` (ALL `α ∈ (0, 1/2)`) -/

/-- Universal Global Infinite-State Theorem at `γ = 1`:
    For EVERY rational `α ∈ (0, 1/2)`, the linear potential `V(a, h, f) = a - (α / (1 - α)) * h`
    satisfies ALL infinite-state Bellman inequalities at `γ = 1, ρ = α / (1 - α)`, bounding
    every finite policy tree (`r ≤ (α / (1 - α)) * w`) and every settled policy sequence
    (`UpperRate R W (α / (1 - α))`). Covers ALL 5 `γ = 1` regimes in Table 3 simultaneously! -/
theorem gamma1_global_optimality (α : Rat) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    let r : Rat := α / (1 - α)
    let V : Nat → Nat → Nat → Rat := fun a h _ => (a : Rat) - r * (h : Rat)
    (∀ a h f, f < 3 → (f = 2 → a ≥ h ∧ h ≥ 1) → Cell α 1 r V a h f) ∧
    (∀ rew work, Policy α 1 0 0 0 rew work → rew ≤ r * work) ∧
    (∀ R W : Nat → Rat, (∀ n, Policy α 1 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W r) := by
  intro r V
  have hp_pos : 0 < 1 - α := by grind
  have hp_ne : 1 - α ≠ 0 := by grind
  have hr_mul : r * (1 - α) = α := Rat.div_mul_cancel hp_ne
  have hr_pos : 0 < r := rat_div_pos hα0 hp_pos
  have hcell : ∀ a h f, f < 3 → (f = 2 → a ≥ h ∧ h ≥ 1) → Cell α 1 r V a h f := by
    intro a h f _ hval
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [V]; have := rat_natCast_nonneg a; grind
    · intro hgt
      simp only [V]
      have hsub := rat_natCast_sub (show h + 1 ≤ a by omega)
      have ha_sub : ((a - h - 1 : Nat) : Rat) = (a : Rat) - (h : Rat) - 1 := by
        have h1 : a - h - 1 = a - (h + 1) := by omega
        rw [h1, hsub, Rat.natCast_add]; grind
      rw [ha_sub]
      have h1 : (1 - r) * ((h : Rat) + 1) + ((a : Rat) - (h : Rat) - 1) - ((a : Rat) - r * (h : Rat)) = -r := by grind
      grind
    · intro _
      simp only [V]
      rw [Rat.natCast_add, Rat.natCast_add]
      have h1 : α * (((a : Rat) + 1) - r * (h : Rat)) + (1 - α) * ((a : Rat) - r * ((h : Rat) + 1)) =
          (a : Rat) - r * (h : Rat) + (α - r * (1 - α)) := by grind
      grind
    · intro hf2
      have hge := (hval hf2).1
      simp only [V]
      rw [Rat.natCast_add, rat_natCast_sub hge]
      have h1 : α * (((a : Rat) + 1) - r * (h : Rat)) +
          1 * (1 - α) * ((1 - r) * (h : Rat) + (((a : Rat) - (h : Rat)) - r * 1)) +
          (1 - 1) * (1 - α) * ((a : Rat) - r * ((h + 1 : Nat) : Rat)) =
          (a : Rat) - r * (h : Rat) + (α - r * (1 - α)) := by grind
      grind
    · intro _ _ _
      simp only [V]; exact Rat.le_refl
  have hroot : V 0 0 0 = 0 := by simp [V]; grind
  have hfin := finite_upper_bound_param (Rat.le_of_lt hα0) (by grind) (by decide) (by decide) hroot hcell
  exact ⟨hcell, hfin, upper_rate_param hfin⟩

/-! ### Part 3: General Infinite-State Analytic Extension Theorem (Section 4.1) -/

/-- Exact affine upper-plane extension `U(a, h) = (1 - ρ) * ((1 - α)*a - α*(h + 1)) / (1 - 2*α) + k0`. -/
def uPlane (α ρ k0 : Rat) (a h : Nat) : Rat :=
  (1 - ρ) * ((1 - α) * (a : Rat) - α * ((h : Rat) + 1)) / (1 - 2 * α) + k0

/-- Exact geometric lower-tail extension `T(a, h) = -ρ * h + (h + 1 + k0) * (α / (1 - α))^(h - a + 1)`. -/
def vTail (α ρ k0 : Rat) (a h : Nat) : Rat :=
  -(ρ * (h : Rat)) + ((h : Rat) + 1 + k0) * (α / (1 - α)) ^ (h - a + 1)

/-- Exact diagonal active-tie cap `D(h)`. -/
def vDiag (α γ ρ k0 v011 : Rat) (h : Nat) : Rat :=
  α * uPlane α ρ k0 (h + 1) h +
  (1 - α) * (γ * ((1 - ρ) * (h : Rat) + v011) + (1 - γ) * vTail α ρ k0 h (h + 1))

/-- Full infinite-state stitched potential `V : N^2 × {0, 1, 2} → Rat`. -/
def stitchedV (α γ ρ k0 : Rat) (M : Nat) (vCore : Nat → Nat → Nat → Rat) (a h f : Nat) : Rat :=
  if a ≤ M ∧ h ≤ M then vCore a h f
  else if a > h then uPlane α ρ k0 a h
  else if a = h ∧ f ≠ 0 then max (vTail α ρ k0 h h) (vDiag α γ ρ k0 (vCore 0 1 1) h)
  else vTail α ρ k0 a h

private theorem uPlane_diag_step (α ρ k0 : Rat) (hα1 : α < 1 / 2) (h : Nat) :
    uPlane α ρ k0 (h + 1) (h + 1) - uPlane α ρ k0 h h = 1 - ρ := by
  unfold uPlane
  have h12_ne : 1 - 2 * α ≠ 0 := by grind
  rw [Rat.natCast_add]
  have hnum : (1 - ρ) * ((1 - α) * ((h : Rat) + 1) - α * (((h : Rat) + 1) + 1)) -
      (1 - ρ) * ((1 - α) * (h : Rat) - α * ((h : Rat) + 1)) = (1 - ρ) * (1 - 2 * α) := by grind
  rw [Rat.div_def, Rat.div_def]
  have hc := Rat.mul_inv_cancel (1 - 2 * α) h12_ne
  grind

private theorem rat_one_pow (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => rw [Rat.pow_zero]
  | succ n ih => rw [Rat.pow_succ, ih]; grind

private theorem rat_max_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  show (if a ≤ b then b else a) ≤ c
  split <;> assumption

private theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  show a ≤ if a ≤ b then b else a
  split
  · assumption
  · exact Rat.le_refl

private theorem rat_le_max_right (a b : Rat) : b ≤ max a b := by
  show b ≤ if a ≤ b then b else a
  split
  · exact Rat.le_refl
  · grind

private theorem uPlane_succ_diag (α ρ k0 : Rat) (hα1 : α < 1 / 2) (h : Nat) :
    uPlane α ρ k0 (h + 1) h = (1 - ρ) * ((h : Rat) + 1) + k0 := by
  unfold uPlane
  have h12_ne : 1 - 2 * α ≠ 0 := by grind
  have hcast : ((h + 1 : Nat) : Rat) = (h : Rat) + 1 := Rat.natCast_add h 1
  rw [hcast]
  have hnum : (1 - ρ) * ((1 - α) * ((h : Rat) + 1) - α * ((h : Rat) + 1)) =
      ((1 - ρ) * ((h : Rat) + 1)) * (1 - 2 * α) := by grind
  rw [hnum, Rat.mul_div_cancel h12_ne]

private theorem vTail_diag_step (α ρ k0 : Rat) (h : Nat) :
    vTail α ρ k0 (h + 1) (h + 1) - vTail α ρ k0 h h = α / (1 - α) - ρ := by
  unfold vTail
  simp only [Nat.sub_self, Nat.zero_add, Rat.natCast_add]
  have hp1 : (α / (1 - α)) ^ 1 = α / (1 - α) := by rw [Rat.pow_succ, Rat.pow_zero]; grind
  rw [hp1]
  grind

private theorem vDiag_step (α γ ρ k0 v011 : Rat) (hα1 : α < 1 / 2) (h : Nat) :
    vDiag α γ ρ k0 v011 (h + 1) - vDiag α γ ρ k0 v011 h =
      vDiag α γ ρ k0 v011 (h + 2) - vDiag α γ ρ k0 v011 (h + 1) := by
  -- Both differences are constant (independent of `h`) because `uPlane(h+1, h)` and `vTail(h, h+1)` are affine in `h`!
  unfold vDiag vTail
  rw [uPlane_succ_diag α ρ k0 hα1 h, uPlane_succ_diag α ρ k0 hα1 (h + 1),
      uPlane_succ_diag α ρ k0 hα1 (h + 2)]
  have e1 : h + 1 - h + 1 = 2 := by omega
  have e2 : h + 1 + 1 - (h + 1) + 1 = 2 := by omega
  have e3 : h + 2 + 1 - (h + 2) + 1 = 2 := by omega
  rw [e1, e2, e3]
  simp only [Rat.natCast_add]
  grind

/-- General Infinite-State Bellman Extension Theorem (Section 4.1):
    Formalizes the exact analytic tail/plane/diagonal extension ONCE AND FOR ALL for arbitrary
    rational parameters `(α, γ, ρ, k0)`, core radius `M`, and finite core table `vCore`.
    Checking only finitely many core + 2-cell seam inequalities, `M` edge bounds, and 2 diagonal
    anchor/slope inequalities certifies `Cell α γ ρ V a h f` across ALL infinitely many states
    `(a, h, f) ∈ N^2 × {0, 1, 2}`, ALL finite policy trees `Policy α γ 0 0 0 r w`, AND
    `Accounting.UpperRate R W ρ`! -/
theorem general_infinite_bellman_param
    (α γ ρ k0 : Rat) (M : Nat) (vCore : Nat → Nat → Nat → Rat)
    (hM : 1 ≤ M)
    (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hρ_lo : α ≤ ρ) (hρ_hi : ρ ≤ α / (1 - α)) (hk0 : 0 ≤ k0)
    (hxr : α * (α / (1 - α)) ≤ ρ) (hr3 : (α / (1 - α)) ^ 3 ≤ ρ)
    (hroot : vCore 0 0 0 = 0)
    (hedge : ∀ d : Nat, 1 ≤ d → d ≤ M →
      vCore d 0 0 ≤ uPlane α ρ k0 d 0 ∧ vCore d 1 1 ≤ uPlane α ρ k0 d 1)
    (hT_anchor : vTail α ρ k0 (M + 1) (M + 1) ≤ uPlane α ρ k0 (M + 1) (M + 1))
    (hT_slope : vTail α ρ k0 (M + 2) (M + 2) - vTail α ρ k0 (M + 1) (M + 1) ≤ 1 - ρ)
    (hD_anchor : vDiag α γ ρ k0 (vCore 0 1 1) (M + 1) ≤ uPlane α ρ k0 (M + 1) (M + 1))
    (hD_slope : vDiag α γ ρ k0 (vCore 0 1 1) (M + 2) - vDiag α γ ρ k0 (vCore 0 1 1) (M + 1) ≤ 1 - ρ)
    (hfinite : ∀ a h f : Nat, a ≤ M + 1 → h ≤ M + 1 → f < 3 →
      (f = 2 → a ≥ h ∧ h ≥ 1) →
      Cell α γ ρ (stitchedV α γ ρ k0 M vCore) a h f) :
    let V := stitchedV α γ ρ k0 M vCore
    (∀ a h f, f < 3 → (f = 2 → a ≥ h ∧ h ≥ 1) → Cell α γ ρ V a h f) ∧
    (∀ r w, Policy α γ 0 0 0 r w → r ≤ ρ * w) ∧
    (∀ R W : Nat → Rat, (∀ n, Policy α γ 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → Accounting.UpperRate R W ρ) := by
  intro V
  have hp_pos : 0 < 1 - α := by grind
  have hp_ne : 1 - α ≠ 0 := by grind
  have h12_pos : 0 < 1 - 2 * α := by grind
  have h12_ne : 1 - 2 * α ≠ 0 := by grind
  let r : Rat := α / (1 - α)
  have hr_mul : r * (1 - α) = α := Rat.div_mul_cancel hp_ne
  have hr_pos : 0 < r := rat_div_pos hα0 hp_pos
  have hr_lt1 : r < 1 := by
    rw [rat_div_lt_iff hp_pos]; grind
  have hρ_lt1 : ρ < 1 := by grind
  have h1mρ_pos : 0 < 1 - ρ := by grind
  -- Helper lemmas on stitchedV outside core
  have hV_upper : ∀ a h f, a > h → a > M → V a h f = uPlane α ρ k0 a h := by
    intro a h f hgt ha
    simp only [V, stitchedV, show ¬ (a ≤ M ∧ h ≤ M) by omega, ↓reduceIte, hgt]
  have hV_lower : ∀ a h f, a < h → h > M → V a h f = vTail α ρ k0 a h := by
    intro a h f hlt hh
    simp only [V, stitchedV, show ¬ (a ≤ M ∧ h ≤ M) by omega,
      show ¬ (a > h) by omega, show ¬ (a = h ∧ f ≠ 0) by omega, ↓reduceIte]
  have hV_diag : ∀ h f, h > M →
      V h h f = if f ≠ 0 then max (vTail α ρ k0 h h) (vDiag α γ ρ k0 (vCore 0 1 1) h)
                else vTail α ρ k0 h h := by
    intro h f hh
    simp only [V, stitchedV, show ¬ (h ≤ M ∧ h ≤ M) by omega, show ¬ (h > h) by omega, ↓reduceIte]
    split <;> simp_all
  -- Reset edge dominance for ALL d >= 1:
  have hreset : ∀ d : Nat, 1 ≤ d → V d 0 0 ≤ uPlane α ρ k0 d 0 ∧ V d 1 1 ≤ uPlane α ρ k0 d 1 := by
    intro d hd
    by_cases hdm : d ≤ M
    · have h0 : V d 0 0 = vCore d 0 0 := by
        simp only [V, stitchedV, hdm, Nat.zero_le, and_self, ↓reduceIte]
      have h1 : V d 1 1 = vCore d 1 1 := by
        have h1m : 1 ≤ M := by omega
        simp only [V, stitchedV, hdm, h1m, and_self, ↓reduceIte]
      rw [h0, h1]; exact hedge d hd hdm
    · by_cases hd1 : d = 1
      · -- Only possible if M = 0 and d = 1!
        have hM0 : M = 0 := by omega
        subst hd1 hM0
        refine ⟨?_, ?_⟩
        · rw [hV_upper 1 0 0 (by omega) (by omega)]; exact Rat.le_refl
        · rw [hV_diag 1 1 (by omega)]
          simp only [ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte]
          exact rat_max_le hT_anchor hD_anchor
      · rw [hV_upper d 0 0 (by omega) (by omega), hV_upper d 1 1 (by omega) (by omega)]
        exact ⟨Rat.le_refl, Rat.le_refl⟩
  -- Diagonal upper bound `max(T(h,h), D(h)) <= U(h,h)` for ALL `h >= M + 1`:
  have hdiag_le_U : ∀ h : Nat, M + 1 ≤ h →
      vTail α ρ k0 h h ≤ uPlane α ρ k0 h h ∧
      vDiag α γ ρ k0 (vCore 0 1 1) h ≤ uPlane α ρ k0 h h := by
    intro h hh
    obtain ⟨n, rfl⟩ : ∃ n, h = M + 1 + n := ⟨h - (M + 1), by omega⟩
    induction n with
    | zero =>
      rw [Nat.add_zero]
      exact ⟨hT_anchor, hD_anchor⟩
    | succ n ih =>
      have hu_step := uPlane_diag_step α ρ k0 hα1 (M + 1 + n)
      have ht_step1 := vTail_diag_step α ρ k0 (M + 1 + n)
      have ht_step0 := vTail_diag_step α ρ k0 (M + 1)
      have hd_const : ∀ j : Nat,
          vDiag α γ ρ k0 (vCore 0 1 1) (M + 1 + j + 1) - vDiag α γ ρ k0 (vCore 0 1 1) (M + 1 + j) =
          vDiag α γ ρ k0 (vCore 0 1 1) (M + 2) - vDiag α γ ρ k0 (vCore 0 1 1) (M + 1) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj =>
          have hstep := vDiag_step α γ ρ k0 (vCore 0 1 1) hα1 (M + 1 + j)
          have e1 : M + 1 + (j + 1) + 1 = M + 1 + j + 2 := by omega
          have e2 : M + 1 + (j + 1) = M + 1 + j + 1 := by omega
          rw [e1, e2, ← hstep, ihj]
      have hd_step := hd_const n
      have e_idx : M + 1 + (n + 1) = M + 1 + n + 1 := by omega
      rw [e_idx]
      constructor <;> grind
  -- Lower bound `uPlane(a, h) >= -ρ * h` for all `a > h`:
  have hu_ge_adopt : ∀ a h : Nat, a > h → -(ρ * (h : Rat)) ≤ uPlane α ρ k0 a h := by
    intro a h hgt
    obtain ⟨d, rfl⟩ : ∃ d, a = h + 1 + d := ⟨a - h - 1, by omega⟩
    have hbase := uPlane_succ_diag α ρ k0 hα1 h
    have hinc : uPlane α ρ k0 (h + 1 + d) h - uPlane α ρ k0 (h + 1) h =
        (1 - ρ) * (1 - α) * (d : Rat) / (1 - 2 * α) := by
      unfold uPlane
      rw [Rat.natCast_add, Rat.div_def, Rat.div_def, Rat.div_def]
      grind
    have hnn : 0 ≤ (1 - ρ) * (1 - α) * (d : Rat) / (1 - 2 * α) :=
      rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt h1mρ_pos) (Rat.le_of_lt hp_pos))
        (rat_natCast_nonneg d)) h12_pos
    have h0 : 0 ≤ (1 - ρ) * ((h : Rat) + 1) :=
      Rat.mul_nonneg (Rat.le_of_lt h1mρ_pos) (by have := rat_natCast_nonneg h; grind)
    have hρh : 0 ≤ ρ * (h : Rat) := Rat.mul_nonneg (by grind) (rat_natCast_nonneg h)
    grind
  -- Prove `Cell` for ALL `(a, h, f)`:
  have hcell : ∀ a h f, f < 3 → (f = 2 → a ≥ h ∧ h ≥ 1) → Cell α γ ρ V a h f := by
    intro a h f htag hval
    by_cases hbox : a ≤ M + 1 ∧ h ≤ M + 1
    · exact hfinite a h f hbox.1 hbox.2 htag hval
    -- Outside the `(M+1) × (M+1)` box, so `max a h >= M + 2`!
    by_cases hgt : a > h
    · -- Case 1: Upper half-plane `a > h`, `a >= M + 2`
      have ha_big : a ≥ M + 2 := by omega
      have hV_cur := hV_upper a h f hgt (by omega)
      have hV_a1 := hV_upper (a + 1) h 0 (by omega) (by omega)
      have hV_a1_2 := hV_upper (a + 1) h 2 (by omega) (by omega)
      have hV_2 := hV_upper a h 2 hgt (by omega)
      have hV_next : V a (h + 1) 1 ≤ uPlane α ρ k0 a (h + 1) := by
        by_cases heq : a = h + 1
        · subst heq
          rw [hV_diag (h + 1) 1 (by omega)]
          simp only [ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte]
          have hd := hdiag_le_U (h + 1) (by omega)
          exact rat_max_le hd.1 hd.2
        · rw [hV_upper a (h + 1) 1 (by omega) (by omega)]
          exact Rat.le_refl
      have hu_wait : α * uPlane α ρ k0 (a + 1) h + (1 - α) * uPlane α ρ k0 a (h + 1) =
          uPlane α ρ k0 a h := by
        unfold uPlane
        rw [Rat.natCast_add, Rat.natCast_add, Rat.div_def, Rat.div_def, Rat.div_def]
        grind
      have hu_ov : ∀ d : Nat, 1 ≤ d →
          (1 - ρ) * ((h : Rat) + 1) + uPlane α ρ k0 d 0 ≤ uPlane α ρ k0 (h + 1 + d) h := by
        intro d _
        unfold uPlane
        simp only [Rat.natCast_add]
        have h0 : ((0 : Nat) : Rat) = 0 := rfl
        have h1n : ((1 : Nat) : Rat) = 1 := rfl
        rw [h0, h1n]
        have h1 : (1 - ρ) * ((h : Rat) + 1) = ((1 - ρ) * ((h : Rat) + 1) * (1 - 2 * α)) / (1 - 2 * α) :=
          (Rat.mul_div_cancel h12_ne).symm
        have hslack : 0 ≤ (1 - ρ) * α / (1 - 2 * α) :=
          rat_div_nonneg (Rat.mul_nonneg (Rat.le_of_lt h1mρ_pos) (Rat.le_of_lt hα0)) h12_pos
        have hdiff : ((1 - ρ) * ((1 - α) * ((h : Rat) + 1 + (d : Rat)) - α * ((h : Rat) + 1)) / (1 - 2 * α) + k0) -
            ((1 - ρ) * ((h : Rat) + 1) + ((1 - ρ) * ((1 - α) * (d : Rat) - α * (0 + 1)) / (1 - 2 * α) + k0)) =
            (1 - ρ) * α / (1 - 2 * α) := by
          rw [h1, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
          grind
        grind
      have hu_act : (1 - ρ) * (h : Rat) + uPlane α ρ k0 (a - h) 1 = uPlane α ρ k0 a (h + 1) := by
        unfold uPlane
        rw [rat_natCast_sub (by omega), Rat.natCast_add]
        have h1 : (1 - ρ) * (h : Rat) = ((1 - ρ) * (h : Rat) * (1 - 2 * α)) / (1 - 2 * α) :=
          (Rat.mul_div_cancel h12_ne).symm
        rw [h1, Rat.div_def, Rat.div_def, Rat.div_def]
        grind
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hV_cur]; exact hu_ge_adopt a h hgt
      · intro _
        rw [hV_cur]
        by_cases hd0 : a - h - 1 = 0
        · have heq : a = h + 1 := by omega
          subst heq
          have hr0 : V 0 0 0 = 0 := by simp only [V, stitchedV, Nat.zero_le, and_self, ↓reduceIte, hroot]
          rw [hd0, hr0, uPlane_succ_diag α ρ k0 hα1 h]
          grind
        · have hd_pos : 1 ≤ a - h - 1 := by omega
          have hres := (hreset (a - h - 1) hd_pos).1
          have hov := hu_ov (a - h - 1) hd_pos
          have heq : h + 1 + (a - h - 1) = a := by omega
          rw [heq] at hov
          grind
      · intro _
        rw [hV_cur, hV_a1]
        have hm := Rat.mul_nonneg (Rat.le_of_lt hp_pos)
          (show 0 ≤ uPlane α ρ k0 a (h + 1) - V a (h + 1) 1 by grind)
        grind
      · intro _
        rw [hV_cur, hV_a1_2]
        have hres := (hreset (a - h) (by omega)).2
        have h1 := Rat.mul_nonneg (Rat.mul_nonneg hγ0 (Rat.le_of_lt hp_pos))
          (show 0 ≤ uPlane α ρ k0 (a - h) 1 - V (a - h) 1 1 by grind)
        have h2 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1 - γ by grind) (Rat.le_of_lt hp_pos))
          (show 0 ≤ uPlane α ρ k0 a (h + 1) - V a (h + 1) 1 by grind)
        have hdiff : (α * uPlane α ρ k0 (a + 1) h + (1 - α) * uPlane α ρ k0 a (h + 1)) -
            (α * uPlane α ρ k0 (a + 1) h +
              γ * (1 - α) * ((1 - ρ) * (h : Rat) + V (a - h) 1 1) +
              (1 - γ) * (1 - α) * V a (h + 1) 1) =
            γ * (1 - α) * (uPlane α ρ k0 (a - h) 1 - V (a - h) 1 1) +
            (1 - γ) * (1 - α) * (uPlane α ρ k0 a (h + 1) - V a (h + 1) 1) := by
          rw [← hu_act]; grind
        have hcomb : α * uPlane α ρ k0 (a + 1) h +
            γ * (1 - α) * ((1 - ρ) * (h : Rat) + V (a - h) 1 1) +
            (1 - γ) * (1 - α) * V a (h + 1) 1 ≤
            α * uPlane α ρ k0 (a + 1) h + (1 - α) * uPlane α ρ k0 a (h + 1) := by grind
        rw [hu_wait] at hcomb
        exact hcomb
      · intro _ _ _
        rw [hV_cur, hV_2]; exact Rat.le_refl
    · by_cases heq : a = h
      · -- Case 2: Diagonal `a = h >= M + 2`
        subst a
        have hh_big : h ≥ M + 2 := by omega
        have hV_a1 := hV_upper (h + 1) h 0 (by omega) (by omega)
        have hV_a1_2 := hV_upper (h + 1) h 2 (by omega) (by omega)
        have hV_h1 := hV_lower h (h + 1) 1 (by omega) (by omega)
        have hV_011 : V 0 1 1 = vCore 0 1 1 := by
          simp only [V, stitchedV, Nat.zero_le, hM, and_self, ↓reduceIte]
        have hT_adopt : -(ρ * (h : Rat)) ≤ vTail α ρ k0 h h := by
          unfold vTail
          have h1 := Rat.mul_nonneg (show 0 ≤ (h : Rat) + 1 + k0 by have := rat_natCast_nonneg h; grind)
            (rat_pow_nonneg (Rat.le_of_lt hr_pos) (h - h + 1))
          grind
        have hT_wait : α * uPlane α ρ k0 (h + 1) h + (1 - α) * vTail α ρ k0 h (h + 1) ≤
            vTail α ρ k0 h h := by
          rw [uPlane_succ_diag α ρ k0 hα1 h]
          unfold vTail
          have e1 : h + 1 - h + 1 = 2 := by omega
          have e2 : h - h + 1 = 1 := by omega
          rw [e1, e2, Rat.natCast_add]
          have hp1 : r ^ 1 = r := by rw [Rat.pow_succ, Rat.pow_zero]; grind
          have hp2 : r ^ 2 = r * r := by rw [Rat.pow_succ, hp1]
          change α * ((1 - ρ) * ((h : Rat) + 1) + k0) +
              (1 - α) * (-(ρ * ((h : Rat) + 1)) + (((h : Rat) + 1) + 1 + k0) * r ^ 2) ≤
              -(ρ * (h : Rat)) + ((h : Rat) + 1 + k0) * r ^ 1
          rw [hp1, hp2]
          have h1mr : (1 - α) * (r * r) = α * r := by
            calc (1 - α) * (r * r) = (r * (1 - α)) * r := by grind
              _ = α * r := by rw [hr_mul]
          have hdiff : (-(ρ * (h : Rat)) + ((h : Rat) + 1 + k0) * r) -
              (α * ((1 - ρ) * ((h : Rat) + 1) + k0) +
               (1 - α) * (-(ρ * ((h : Rat) + 1)) + (((h : Rat) + 1) + 1 + k0) * (r * r))) =
              ρ - α * r := by
            have hcoef : ((h : Rat) + 1 + k0) * r - α * ((h : Rat) + 1 + k0) -
                ((h : Rat) + 1 + k0) * (α * r) = 0 := by
              have : r - α - α * r = 0 := by
                have hprod : (r - α - α * r) * (1 - α) = 0 := by
                  calc (r - α - α * r) * (1 - α)
                      = (r * (1 - α)) * (1 - α) - α * (1 - α) := by grind
                    _ = α * (1 - α) - α * (1 - α) := by rw [hr_mul]
                    _ = 0 := by grind
                grind
              grind
            calc _ = (-(ρ * (h : Rat)) + ((h : Rat) + 1 + k0) * r) -
                    (α * ((1 - ρ) * ((h : Rat) + 1) + k0) - (1 - α) * (ρ * ((h : Rat) + 1)) +
                     (((h : Rat) + 1) + 1 + k0) * ((1 - α) * (r * r))) := by grind
              _ = (-(ρ * (h : Rat)) + ((h : Rat) + 1 + k0) * r) -
                    (α * ((1 - ρ) * ((h : Rat) + 1) + k0) - (1 - α) * (ρ * ((h : Rat) + 1)) +
                     (((h : Rat) + 1) + 1 + k0) * (α * r)) := by rw [h1mr]
              _ = ρ - α * r + (((h : Rat) + 1 + k0) * r - α * ((h : Rat) + 1 + k0) -
                    ((h : Rat) + 1 + k0) * (α * r)) := by grind
              _ = ρ - α * r := by rw [hcoef]; grind
          grind
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hV_diag h f (by omega)]
          split
          · exact Rat.le_trans hT_adopt (rat_le_max_left _ _)
          · exact hT_adopt
        · intro hlt; omega
        · intro _
          rw [hV_diag h f (by omega), hV_a1, hV_h1]
          split
          · exact Rat.le_trans hT_wait (rat_le_max_left _ _)
          · exact hT_wait
        · intro hf2
          rw [hV_diag h f (by omega), hV_a1_2, hV_h1, Nat.sub_self, hV_011, hf2]
          have hD_eq : α * uPlane α ρ k0 (h + 1) h +
              γ * (1 - α) * ((1 - ρ) * (h : Rat) + vCore 0 1 1) +
              (1 - γ) * (1 - α) * vTail α ρ k0 h (h + 1) =
              vDiag α γ ρ k0 (vCore 0 1 1) h := by
            unfold vDiag; grind
          rw [hD_eq]
          split
          · exact rat_le_max_right _ _
          · omega
        · intro hf1 _ _
          rw [hV_diag h f (by omega), hV_diag h 2 (by omega), hf1]
          split
          · split
            · exact Rat.le_refl
            · omega
          · omega
      · -- Case 3: Strictly below diagonal `a < h`, `h >= M + 2`, `f ≠ 2`
        have hh_big : h ≥ M + 2 := by omega
        have hlt : a < h := by omega
        have hV_cur := hV_lower a h f hlt (by omega)
        have hV_h1 := hV_lower a (h + 1) 1 (by omega) (by omega)
        have hV_a1 : V (a + 1) h 0 = vTail α ρ k0 (a + 1) h := by
          by_cases heq1 : a + 1 = h
          · rw [heq1, hV_diag h 0 (by omega)]; simp
          · exact hV_lower (a + 1) h 0 (by omega) (by omega)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hV_cur]; unfold vTail
          have := Rat.mul_nonneg (show 0 ≤ (h : Rat) + 1 + k0 by have := rat_natCast_nonneg h; grind)
            (rat_pow_nonneg (Rat.le_of_lt hr_pos) (h - a + 1))
          grind
        · intro hbad; omega
        · intro _
          rw [hV_cur, hV_a1, hV_h1]
          unfold vTail
          obtain ⟨d, hd⟩ : ∃ d, h - a = d + 1 := ⟨h - a - 1, by omega⟩
          have e1 : h - a + 1 = d + 2 := by omega
          have e2 : h - (a + 1) + 1 = d + 1 := by omega
          have e3 : h + 1 - a + 1 = d + 3 := by omega
          rw [e1, e2, e3, Rat.natCast_add]
          change α * (-(ρ * (h : Rat)) + ((h : Rat) + 1 + k0) * r ^ (d + 1)) +
              (1 - α) * (-(ρ * ((h : Rat) + 1)) + (((h : Rat) + 1) + 1 + k0) * r ^ (d + 3)) ≤
              -(ρ * (h : Rat)) + ((h : Rat) + 1 + k0) * r ^ (d + 2)
          have hp2 : r ^ (d + 2) = r ^ (d + 1) * r := Rat.pow_succ r (d + 1)
          have hp3 : r ^ (d + 3) = r ^ (d + 1) * (r * r) := by
            rw [Rat.pow_succ, hp2]; grind
          have h1mr : (1 - α) * (r * r) = α * r := by
            calc (1 - α) * (r * r) = (r * (1 - α)) * r := by grind
              _ = α * r := by rw [hr_mul]
          have hcancel_r : r - α - α * r = 0 := by
            have hprod : (r - α - α * r) * (1 - α) = 0 := by
              calc (r - α - α * r) * (1 - α)
                  = (r * (1 - α)) * (1 - α) - α * (1 - α) := by grind
                _ = α * (1 - α) - α * (1 - α) := by rw [hr_mul]
                _ = 0 := by grind
            grind
          have hdiff : (-(ρ * (h : Rat)) + ((h : Rat) + 1 + k0) * r ^ (d + 2)) -
              (α * (-(ρ * (h : Rat)) + ((h : Rat) + 1 + k0) * r ^ (d + 1)) +
               (1 - α) * (-(ρ * ((h : Rat) + 1)) + (((h : Rat) + 1) + 1 + k0) * r ^ (d + 3))) =
              (1 - α) * (ρ - r ^ (d + 3)) := by
            rw [hp2, hp3]
            have hterm : ((h : Rat) + 1 + k0) * (r ^ (d + 1) * r) -
                α * (((h : Rat) + 1 + k0) * r ^ (d + 1)) -
                (1 - α) * (((h : Rat) + 1 + k0) * (r ^ (d + 1) * (r * r))) = 0 := by
              calc _ = ((h : Rat) + 1 + k0) * r ^ (d + 1) * (r - α - (1 - α) * (r * r)) := by grind
                _ = ((h : Rat) + 1 + k0) * r ^ (d + 1) * (r - α - α * r) := by rw [h1mr]
                _ = 0 := by rw [hcancel_r]; grind
            grind
          have hr_dec : r ^ (d + 3) ≤ r ^ 3 := by
            have hpow_d : r ^ d ≤ 1 := by
              have := rat_pow_le_pow (Rat.le_of_lt hr_pos) (Rat.le_of_lt hr_lt1) d
              rw [rat_one_pow] at this; exact this
            rw [rat_pow_add]
            have := Rat.mul_nonneg (show 0 ≤ 1 - r ^ d by grind) (rat_pow_nonneg (Rat.le_of_lt hr_pos) 3)
            grind
          have hnn := Rat.mul_nonneg (Rat.le_of_lt hp_pos) (show 0 ≤ ρ - r ^ (d + 3) by grind)
          grind
        · intro hf2; have := hval hf2; omega
        · intro _ hge _; omega
  have hV0 : V 0 0 0 = 0 := by
    simp only [V, stitchedV, Nat.zero_le, and_self, ↓reduceIte, hroot]
  have hfin := finite_upper_bound_param (Rat.le_of_lt hα0) (by grind) hγ0 hγ1 hV0 hcell
  exact ⟨hcell, hfin, upper_rate_param hfin⟩

end Nakamoto2.GlobalParam
