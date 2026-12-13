import Nakamoto2.Section6Bellman
import Std

namespace Nakamoto2.Global

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- Work in units of 1/24 of a block. Fork tags 0,1,2 denote I,R,A.
def U (a h : Nat) : Rat := 27*a - 9*h - 9
def decay : Nat → Rat
  | 0 => 8
  | n+1 => decay n / 3

def V (a h f : Nat) : Rat :=
  if a ≤ 6 ∧ h ≤ 6 then
    let x := vCore6C a h f
    24 * Rat.divInt x.num x.den
  else if a > h then U a h
  else if a = h ∧ f ≠ 0 then 10*h + 2
  else -6*(h : Rat) + ((h : Rat)+1)*decay (h-a)

def Cell (a h f : Nat) : Prop :=
  -6*(h : Rat) ≤ V a h f ∧
  (a > h → 18*((h : Rat)+1) + V (a-h-1) 0 0 ≤ V a h f) ∧
  (f ≠ 2 → V (a+1) h 0 + 3*V a (h+1) 1 ≤ 4*V a h f) ∧
  (f = 2 → 2*V (a+1) h 2 + 3*(18*(h : Rat)+V (a-h) 1 1) +
    3*V a (h+1) 1 ≤ 8*V a h f) ∧
  (f = 1 → a ≥ h → h ≥ 1 → V a h 2 ≤ V a h f)

instance (a h f : Nat) : Decidable (Cell a h f) := by unfold Cell; infer_instance

private theorem finite : ∀ a h : Fin 7, ∀ f : Fin 3,
    (f.val = 2 → a.val ≥ h.val ∧ h.val ≥ 1) → Cell a h f := by decide +kernel

private theorem edge : ∀ d : Fin 7, d.val ≥ 1 →
    V d 0 0 ≤ U d 0 ∧ V d 1 1 ≤ U d 1 := by decide +kernel

private theorem decay_bounds (n : Nat) : 0 ≤ decay n ∧ decay n ≤ 8 := by
  induction n with
  | zero => decide
  | succ n ih => rw [decay]; grind

private theorem outside (a h f : Nat) (ha : a > h) (hb : a > 6) :
    V a h f = U a h := by simp [V, ha, show ¬ a ≤ 6 by omega]

private theorem below (a h f : Nat) (ha : a < h) (hb : h > 6) :
    V a h f = -6*(h : Rat) + ((h : Rat)+1)*decay (h-a) := by
  simp [V, show ¬ h ≤ 6 by omega, show ¬ a > h by omega, show a ≠ h by omega]

private theorem diagonal (h f : Nat) (hb : h > 6) :
    V h h f = if f ≠ 0 then 10*(h : Rat)+2 else 2*(h : Rat)+8 := by
  simp [V, show ¬ h ≤ 6 by omega, decay]
  split <;> grind

private theorem reset (d : Nat) (hd : d ≥ 1) :
    V d 0 0 ≤ U d 0 ∧ V d 1 1 ≤ U d 1 := by
  by_cases b : d ≤ 6
  · exact edge ⟨d, by omega⟩ hd
  rw [outside d 0 0 (by omega) (by omega), outside d 1 1 (by omega) (by omega)]
  exact ⟨Rat.le_refl, Rat.le_refl⟩

private theorem upper (h d f : Nat) (b : h+d+1 > 6) : Cell (h+d+1) h f := by
  have next : V (h+d+1) (h+1) 1 ≤ U (h+d+1) (h+1) := by
    cases d with
    | zero =>
      rw [Nat.add_zero, diagonal _ _ (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, h = k+6 := ⟨h-6, by omega⟩
      simp [U, hk]
      grind
    | succ k =>
      rw [outside _ _ _ (by omega) (by omega)]
      exact Rat.le_refl
  have ov : V d 0 0 ≤ 27*(d : Rat) := by
    cases d with
    | zero => decide +kernel
    | succ k =>
      have e := (reset (k+1) (by omega)).1
      unfold U at e
      grind
  have act := (reset (d+1) (by omega)).2
  unfold Cell
  rw [outside _ _ f (by omega) b, outside (h+d+1+1) h 0 (by omega) (by omega),
    outside _ _ 2 (by omega) (by omega), outside _ h 2 (by omega) b,
    show h+d+1-h = d+1 by omega, Nat.add_sub_cancel]
  unfold U at *
  grind

private theorem equal (h f : Nat) (b : h > 6) : Cell h h f := by
  have e : V 0 1 1 = -6 := by decide +kernel
  obtain ⟨k, hk⟩ : ∃ k, h = k+7 := ⟨h-7, by omega⟩
  unfold Cell
  rw [diagonal _ f b, diagonal _ 2 b, outside (h+1) h 0 (by omega) (by omega),
      outside _ _ 2 (by omega) (by omega), below _ _ 1 (by omega) (by omega),
      Nat.sub_self, e, show h+1-h = 1 by omega]
  simp [U, decay, hk]
  split <;> grind

private theorem lower (a d f : Nat) (b : a+d+1 > 6) (nf : f ≠ 2) :
    Cell a (a+d+1) f := by
  have suc : V (a+1) (a+d+1) 0 =
      -6*((a+d+1 : Nat) : Rat) + (((a+d+1 : Nat) : Rat)+1)*decay d := by
    cases d with
    | zero => rw [Nat.add_zero, diagonal _ _ b]; simp [decay]; grind
    | succ k => rw [below _ _ _ (by omega) b, show a+k.succ+1-(a+1) = k.succ by omega]
  have pos := Rat.mul_nonneg (a := ((a+d+1 : Nat) : Rat)+1) (by grind) (decay_bounds d).1
  have bd := (decay_bounds d).2
  unfold Cell
  rw [below _ _ f (by omega) b, suc, below _ _ 1 (by omega) (by omega),
    show a+d+1-a = d+1 by omega, show a+d+1+1-a = d+2 by omega]
  simp only [decay]
  grind

theorem global_bellman (a h f : Nat) (tag : f < 3)
    (valid : f = 2 → a ≥ h ∧ h ≥ 1) : Cell a h f := by
  by_cases core : a ≤ 6 ∧ h ≤ 6
  · exact finite ⟨a, by omega⟩ ⟨h, by omega⟩ ⟨f, tag⟩ valid
  by_cases gt : a > h
  · obtain ⟨d, rfl⟩ : ∃ d, a = h+d+1 := ⟨a-h-1, by omega⟩
    exact upper h d f (by omega)
  by_cases eq : a = h
  · subst a; exact equal h f (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, h = a+d+1 := ⟨h-a-1, by omega⟩
  exact lower a d f (by omega) (by omega)

end Nakamoto2.Global

namespace Nakamoto2.Global

/-- Finite policy trees. The two outputs are expected attacker blocks and
expected canonical blocks including the honest branch at settlement.
Different subtrees can be selected after every observed history. -/
inductive Policy : Nat → Nat → Nat → Rat → Rat → Prop where
  | settle (a h f : Nat) : Policy a h f 0 h
  | adopt {a h f : Nat} {r w} : Policy 0 0 0 r w → Policy a h f r (h+w)
  | override {a h f : Nat} {r w} : a > h → Policy (a-h-1) 0 0 r w →
      Policy a h f (h+1+r) (h+1+w)
  | wait {a h f : Nat} {r w s v} : f ≠ 2 →
      Policy (a+1) h 0 r w → Policy a (h+1) 1 s v →
      Policy a h f ((r+3*s)/4) ((w+3*v)/4)
  | matchFork {a h : Nat} {r w} : a ≥ h → h ≥ 1 → Policy a h 2 r w → Policy a h 1 r w
  | active {a h : Nat} {r w s v t u} :
      Policy (a+1) h 2 r w → Policy (a-h) 1 1 s v → Policy a (h+1) 1 t u →
      Policy a h 2 ((2*r+3*(h+s)+3*t)/8) ((2*w+3*(h+v)+3*u)/8)
  | mix {a h f : Nat} {r w s v p : Rat} : 0 ≤ p → p ≤ 1 →
      Policy a h f r w → Policy a h f s v →
      Policy a h f (p*r+(1-p)*s) (p*w+(1-p)*v)

theorem expected_bound {a h f : Nat} {r w : Rat} (tree : Policy a h f r w)
    (tag : f < 3) (valid : f = 2 → a ≥ h ∧ h ≥ 1) : 24*r - 6*w ≤ V a h f := by
  have root : V 0 0 0 = 0 := by decide +kernel
  induction tree with
  | settle => exact (by have := (global_bellman _ _ _ tag valid).1; grind)
  | adopt _ ih =>
    have := (global_bellman _ _ _ tag valid).1
    specialize ih (by decide) (by omega)
    grind
  | override gt _ ih =>
    have := (global_bellman _ _ _ tag valid).2.1 gt
    specialize ih (by decide) (by omega)
    grind
  | wait ne _ _ ih jh =>
    have := (global_bellman _ _ _ tag valid).2.2.1 ne
    specialize ih (by decide) (by omega)
    specialize jh (by decide) (by omega)
    grind
  | matchFork ge pos _ ih =>
    have := (global_bellman _ _ _ tag valid).2.2.2.2 rfl ge pos
    exact Rat.le_trans (ih (by decide) (by omega)) this
  | active _ _ _ ih jh kh =>
    have := (global_bellman _ _ _ tag valid).2.2.2.1 rfl
    specialize ih (by decide) (by omega)
    specialize jh (by decide) (by omega)
    specialize kh (by decide) (by omega)
    grind
  | @mix a h f r w s v p lo hi _ _ ih jh =>
    have diff {x y : Rat} (b : x ≤ y) : 0 ≤ y-x := by grind
    have l := Rat.mul_nonneg lo (diff (ih tag valid))
    have u := Rat.mul_nonneg (diff hi) (diff (jh tag valid))
    grind

theorem honest (n : Nat) : Policy 0 0 0 ((n : Rat)/4) n := by
  induction n with
  | zero =>
    rw [show ((0:Nat):Rat)/4 = 0 by decide +kernel]
    exact Policy.settle 0 0 0
  | succ n ih =>
    have step := Policy.wait (a:=0) (h:=0) (f:=0) (by decide)
      (Policy.override (a:=1) (h:=0) (by decide) ih)
      (Policy.adopt (a:=0) (h:=1) (f:=1) ih)
    rw [show ((0:Nat):Rat) = 0 by decide, show ((1:Nat):Rat) = 1 by decide] at step
    rw [show (0+1+(n:Rat)/4+3*(n/4 : Rat))/4 = (n.succ : Rat)/4 by grind,
        show (0+1+(n:Rat)+3*(1+n))/4 = (n.succ : Rat) by grind] at step
    exact step

theorem finite_optimality : (∀ r w, Policy 0 0 0 r w → 4*r ≤ w) ∧
    Policy 0 0 0 (1/4) 1 := by
  constructor
  · intro r w tree
    have := expected_bound tree (by decide) (by omega)
    have root : V 0 0 0 = 0 := by decide +kernel
    grind
  · have t := honest 1
    rw [show ((1:Nat):Rat) = 1 by decide] at t
    exact t

end Nakamoto2.Global
