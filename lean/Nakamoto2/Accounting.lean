import Nakamoto2.Global

namespace Nakamoto2.Accounting

/-- Heights are one-based within an epoch. A later reference to the last
height cannot satisfy the same-epoch rule, whatever the lookback. -/
def eligible (first last window stale block : Nat) : Prop :=
  first ≤ stale ∧ stale < block ∧ block ≤ last ∧ block ≤ stale + window

theorem last_ineligible (first last window block : Nat) :
    ¬ eligible first last window last block := by
  unfold eligible
  omega

/-- Start at the last height, then fill the first height of the next epoch.
H: publish normally. AA: publish both. AH: match, then A earns two,
an honest extension on A earns one for A, the other extension earns zero.
Every outcome has two canonical blocks. Each displaced sibling is final. -/
def pair (x g : Rat) (h aa aha ahhA ahhH : Rat) : Rat :=
  (1-x)*h + x*(x*aa + (1-x)*(x*aha + (1-x)*(g*ahhA + (1-g)*ahhH)))

def reward (x g : Rat) := pair x g x 2 2 1 0

theorem pair_work (x g : Rat) : pair x g 2 2 2 2 2 = 2 := by
  unfold pair
  grind

/-- Additional ordinary heights each earn x in expectation. -/
def cycleReward (x g : Rat) (extra : Nat) := reward x g + extra*x

theorem cycle_gain (x g : Rat) (extra : Nat) :
    cycleReward x g extra - (extra+2 : Rat)*x =
      x*(1-x)*(2*x+(1-x)*g-1) := by
  unfold cycleReward reward pair
  grind

theorem profitable (x g : Rat) (extra : Nat) (hx : 0 < x) (hp : x < 1)
    (win : 1 < 2*x+(1-x)*g) :
    (extra+2 : Rat)*x < cycleReward x g extra := by
  have pos := Rat.mul_pos (Rat.mul_pos hx (show 0 < 1-x by grind))
    (show 0 < 2*x+(1-x)*g-1 by grind)
  have := cycle_gain x g extra
  grind

theorem epoch_example :
    cycleReward (49/100) 1 2014 / 2016 - 49/100 = 5831/96000000 := by
  decide +kernel

/-- Finite discovery trees. An arbitrary rational lottery can select the
continuation, including the branch followed during a tie. A and H count
expected discoveries, irrespective of how a policy publishes them. -/
inductive Discoveries (x : Rat) : Rat → Rat → Prop where
  | stop : Discoveries x 0 0
  | mine {a h b k} : Discoveries x a h → Discoveries x b k →
      Discoveries x (x*(1+a)+(1-x)*b) (x*h+(1-x)*(1+k))
  | mix {a h b k p} : 0 ≤ p → p ≤ 1 → Discoveries x a h → Discoveries x b k →
      Discoveries x (p*a+(1-p)*b) (p*h+(1-p)*k)

theorem discovery_balance {x a h : Rat} (tree : Discoveries x a h) :
    (1-x)*a = x*h := by
  induction tree with
  | stop => grind
  | mine _ _ i j =>
    have l := congrArg (fun z : Rat => x*z) i
    have r := congrArg (fun z : Rat => (1-x)*z) j
    grind
  | @mix a h b k p _ _ _ _ i j =>
    have l := congrArg (fun z : Rat => p*z) i
    have r := congrArg (fun z : Rat => (1-p)*z) j
    grind

/-- Expected settled work must include each rewarded attacker block and
at least (1-c) of honest discoveries in expectation. No independence of
publication or stale inclusion is assumed. The inequality is cross-multiplied. -/
theorem conditional_credit {x a h c R W : Rat} (tree : Discoveries x a h)
    (hx : 0 < x) (hp : x < 1) (_hc : 0 ≤ c) (hl : c < 1)
    (paid : R ≤ a) (credit : R+(1-c)*h ≤ W) :
    0 < 1-c*(1-x) ∧ (1-c*(1-x))*R ≤ x*W := by
  have bal := discovery_balance tree
  have scaled := congrArg (fun z : Rat => (1-c)*z) bal
  have pos := Rat.mul_pos (show 0 < 1-c by grind) (show 0 < 1-x by grind)
  have l := Rat.mul_nonneg (show 0 ≤ (1-c)*(1-x) by grind) (show 0 ≤ a-R by grind)
  have r := Rat.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ W-(R+(1-c)*h) by grind)
  grind


/-- Rational upper cut for limsup of expected revenue divided by expected
work. Positive work is required eventually. This also handles vanishing
terminal work corrections without dividing by the finite horizon. -/
def UpperRate (R W : Nat → Rat) (b : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N, 0 < W n ∧ R n ≤ (b+ε)*W n

theorem limit_bridge {R W remainder : Nat → Rat} {b : Rat}
    (finite : ∀ n, R n ≤ b*W n + remainder n)
    (small : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n ≥ N,
      0 < W n ∧ remainder n ≤ ε*W n) : UpperRate R W b := by
  intro ε pos
  obtain ⟨N,h⟩ := small ε pos
  refine ⟨N, fun n hn => ?_⟩
  have := finite n
  have := h n hn
  grind

/-- The upper cut for settled policies at (1/4,1/2) is sharp. The honest
sequence with work n+1 rules out every smaller upper rate. -/
theorem sharp_settled_rate (b : Rat) :
    (∀ R W : Nat → Rat, (∀ n, Global.Policy 0 0 0 (R n) (W n)) →
      (∃ N : Nat, ∀ n ≥ N, 0 < W n) → UpperRate R W b) ↔ 1/4 ≤ b := by
  constructor
  · intro bound
    have honest := bound (fun n => ((n+1 : Nat) : Rat)/4)
      (fun n => ((n+1 : Nat) : Rat)) (fun n => Global.honest (n+1))
      ⟨0, fun n _ => by grind⟩
    apply Classical.byContradiction
    intro hb
    obtain ⟨N,h⟩ := honest ((1/4-b)/2) (by grind)
    obtain ⟨pos,lim⟩ := h N (by omega)
    have := Rat.mul_pos (show 0 < 1/4-(b+(1/4-b)/2) by grind) pos
    grind
  · intro hb R W policies positive ε he
    obtain ⟨N,h⟩ := positive
    refine ⟨N, fun n hn => ⟨h n hn, ?_⟩⟩
    have f := Global.finite_optimality.1 _ _ (policies n)
    have := Rat.mul_pos (show 0 < b+ε-1/4 by grind) (h n hn)
    grind

/-- Algebraic stationary variance identity given the two variance recursions
and a positive smoothing fraction less than one. -/
theorem variance_identity (p e fees reservoir payout : Rat)
    (hp : 0 < p) (hu : p < 1)
    (stationary : reservoir = (1-p)^2*reservoir + (1-e)^2*fees)
    (independent : payout = p^2*reservoir + e^2*fees) :
    (2-p)*payout = ((2-p)*e^2+p*(1-e)^2)*fees ∧ 0 < p*(2-p) := by
  have s := congrArg (fun z : Rat => p*z) stationary
  have t := congrArg (fun z : Rat => (2-p)*z) independent
  have := Rat.mul_pos hp (show 0 < 2-p by grind)
  grind


/-- At deterministic cycle boundaries, expected totals add. For any
finite number of ordinary heights the gamma-one strategy strictly
exceeds the honest rate in the upper-cut sense. -/
theorem boundary_counterexample (x : Rat) (extra : Nat) (hx : 0 < x) (hp : x < 1) :
    ¬ UpperRate (fun n => (n+1 : Rat)*cycleReward x 1 extra)
      (fun n => (n+1 : Rat)*(extra+2 : Rat)) x := by
  let gain := cycleReward x 1 extra - (extra+2 : Rat)*x
  have pos : 0 < gain := by
    have := profitable x 1 extra hx hp (by grind)
    unfold gain
    grind
  let size : Rat := extra + 2
  have hsize : 0 < size := by unfold size; grind
  have htwo := Rat.mul_pos (show (0:Rat) < 2 by decide) hsize
  let ε := gain / (2*size)
  have eq : ε * (2*size) = gain := Rat.div_mul_cancel (by grind)
  have he : 0 < ε := by
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_nonneg (show 0 ≤ -ε by grind) (show 0 ≤ 2*size by grind)
    grind
  intro bound
  obtain ⟨N,h⟩ := bound ε he
  have lim := (h N (by omega)).2
  have strict : 0 < cycleReward x 1 extra - (x+ε)*size := by
    unfold gain size at *
    grind
  have := Rat.mul_pos (show 0 < (N+1 : Rat) by grind) strict
  unfold size at *
  grind

end Nakamoto2.Accounting
