/-
  Nakamoto2/TwoMinerNash.lean
  Pure-kernel Lean 4.36.0 proofs (ZERO Mathlib, ZERO sorry, ZERO native_decide)
  Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-4165)

  Formally certifies the Section 6.2 two-miner game theory in pure-kernel Lean 4:
  1. Universal Eyal-Sirer (2014) SM1 threshold theorem (`eyal_sirer_sm1_threshold`):
     For ALL rational `α ∈ (0, 1/2)` and `γ ∈ [0, 1]`, the SM1 denominator is strictly
     positive and `rSM1 α γ > α ↔ (3 - 2*γ)*α > 1 - γ` (and `= α ↔ (3 - 2*γ)*α = 1 - γ`).
  2. Complete pure-kernel certification of ALL 6 two-miner 39-state Markov games in Table 4
     (`all_6_two_miner_games_verified`): exact positive invariant weights, exact row-sum = 1,
     exact stationarity `inflow = weights`, exact two-way BFS strong connectivity (all 39
     states mutually reachable on positive-probability edges), exact joint payoffs `(u1, u2)`,
     and exact normal-form Nash equilibrium classifications.
  3. Coexistence (bistability) of `(H, H)` and `(SM1, SM1)` pure Nash equilibria at
     `(1/4, 1/4, 1/2)` (`bistability_at_quarter_quarter_half`), where both pools strictly
     exceed honest revenue (`195892097 / 742161844 > 1/4`).
-/

import Nakamoto2.Section11Theory
import Nakamoto2.GlobalCerts
import Std

namespace Nakamoto2.TwoMinerNash

open Nakamoto2.Section11Theory
open Nakamoto2.GlobalCerts

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-! ### Part 1: Universal Eyal-Sirer (2014) SM1 Profitability Threshold Theorem -/

/-- Exact Eyal-Sirer (2014) SM1 relative revenue closed form. -/
def rSM1 (α γ : Rat) : Rat :=
  (α * (1 - α) ^ 2 * (4 * α + γ * (1 - 2 * α)) - α ^ 3) /
  (1 - α * (1 + (2 - α) * α))

/-- Universal Eyal-Sirer (2014) SM1 Threshold Theorem:
    For EVERY rational `α ∈ (0, 1/2)` and EVERY `γ ∈ [0, 1]`:
    (1) `0 < 1 - α * (1 + (2 - α) * α)`,
    (2) `rSM1 α γ - α = α * (1 - α)^2 * ((3 - 2 * γ) * α - (1 - γ)) / (1 - α * (1 + (2 - α) * α))`,
    (3) `α < rSM1 α γ ↔ 1 - γ < (3 - 2 * γ) * α`,
    (4) `rSM1 α γ = α ↔ (3 - 2 * γ) * α = 1 - γ`. -/
theorem eyal_sirer_sm1_threshold (α γ : Rat) (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    let den := 1 - α * (1 + (2 - α) * α)
    0 < den ∧
    rSM1 α γ - α = α * (1 - α) ^ 2 * ((3 - 2 * γ) * α - (1 - γ)) / den ∧
    (α < rSM1 α γ ↔ 1 - γ < (3 - 2 * γ) * α) ∧
    (rSM1 α γ = α ↔ (3 - 2 * γ) * α = 1 - γ) := by
  intro den
  have hden_eq : den = (1 - 2 * α) + α * (1 - α) * (1 - α) := by
    unfold den; grind
  have h1mα_pos : 0 < 1 - α := by grind
  have hden_pos : 0 < den := by
    rw [hden_eq]
    have hsq := Rat.mul_pos hα0 (Rat.mul_pos h1mα_pos h1mα_pos)
    grind
  have hden_ne : den ≠ 0 := by grind
  have hdiff : rSM1 α γ - α = α * (1 - α) ^ 2 * ((3 - 2 * γ) * α - (1 - γ)) / den := by
    unfold rSM1
    have hsq : (1 - α) ^ 2 = (1 - α) * (1 - α) := by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; grind
    have hcb : α ^ 3 = α * α * α := by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; grind
    have hαd : α = (α * den) / den := (Rat.mul_div_cancel hden_ne).symm
    rw [hsq, hcb]
    have hnum : (α * ((1 - α) * (1 - α)) * (4 * α + γ * (1 - 2 * α)) - α * α * α) - α * den =
        α * ((1 - α) * (1 - α)) * ((3 - 2 * γ) * α - (1 - γ)) := by
      unfold den; grind
    change (α * ((1 - α) * (1 - α)) * (4 * α + γ * (1 - 2 * α)) - α * α * α) / den - α =
        α * ((1 - α) * (1 - α)) * ((3 - 2 * γ) * α - (1 - γ)) / den
    rw [Rat.div_def, Rat.div_def]
    have hc := Rat.mul_inv_cancel den hden_ne
    grind
  have hfac_pos : 0 < α * (1 - α) ^ 2 := by
    have hsq : (1 - α) ^ 2 = (1 - α) * (1 - α) := by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; grind
    rw [hsq]; exact Rat.mul_pos hα0 (Rat.mul_pos h1mα_pos h1mα_pos)
  refine ⟨hden_pos, hdiff, ?_, ?_⟩
  · constructor
    · intro hlt
      have hpos : 0 < α * (1 - α) ^ 2 * ((3 - 2 * γ) * α - (1 - γ)) / den := by grind
      have hnum_pos : 0 < α * (1 - α) ^ 2 * ((3 - 2 * γ) * α - (1 - γ)) := by
        have := Rat.mul_pos hpos hden_pos
        rw [Rat.div_mul_cancel hden_ne] at this; exact this
      apply Classical.byContradiction; intro hle
      have := Rat.mul_nonneg (Rat.le_of_lt hfac_pos) (show 0 ≤ -((3 - 2 * γ) * α - (1 - γ)) by grind)
      grind
    · intro hlt
      have hpos := rat_div_pos (Rat.mul_pos hfac_pos (show 0 < (3 - 2 * γ) * α - (1 - γ) by grind)) hden_pos
      grind
  · constructor
    · intro heq
      have hz : α * (1 - α) ^ 2 * ((3 - 2 * γ) * α - (1 - γ)) / den = 0 := by grind
      have hz2 : α * (1 - α) ^ 2 * ((3 - 2 * γ) * α - (1 - γ)) = 0 := by
        have := congrArg (fun x => x * den) hz
        rw [Rat.div_mul_cancel hden_ne] at this; grind
      have hfac_ne : α * (1 - α) ^ 2 ≠ 0 := by grind
      grind
    · intro heq
      have hz : ((3 - 2 * γ) * α - (1 - γ)) = 0 := by grind
      rw [hz] at hdiff
      have h0 : α * (1 - α) ^ 2 * 0 / den = 0 := by rw [Rat.div_def]; grind
      grind

/-! ### Part 2: Complete Pure-Kernel Verification of All 6 Two-Miner 39-State Markov Games -/

/-- State indexing matching `verifiers/witness.py`:
    `0..35` represent `(i, j) = (idx / 6, idx % 6)` for `i, j ∈ {0..5}`,
    `36` = tie `(-1, 1)` (pool 1), `37` = tie `(-1, 2)` (pool 2), `38` = tie `(-1, 3)` (both). -/
def stateIdx (i j : Nat) : Nat := 6 * i + j

/-- Exact integer-cleared transition kernel of the 39-state capped two-miner SM1 model
    (matching `witness.py:game_edges` identically).
    Uses integer scaling `x = xN / D`, `y = yN / D`, `p = (D - xN - yN) / D`, `g = gN / gD`.
    Each edge returns `(dst, probNum, r1Num, r2Num, rTotNum)` where probabilities have common
    denominator `2 * D` and rewards have common denominator `2 * gD`! -/
def gameEdgesInt (xN yN D gN gD : Int) (s : Nat) : List (Nat × Int × Int × Int × Int) :=
  let pN : Int := D - xN - yN
  let R : Int := 2 * gD
  if s >= 36 then
    let mask := s - 35 -- 1, 2, or 3
    let u : Int := if mask == 1 || mask == 3 then 1 else 0
    let v : Int := if mask == 2 || mask == 3 then 1 else 0
    let uv : Int := u + v -- 1 or 2
    let r1Hon : Int := (2 * gN * u) / uv
    let r2Hon : Int := (2 * gN * v) / uv
    [(0, 2 * xN, (1 + u) * R, 0, 2 * R),
     (0, 2 * yN, 0, (1 + v) * R, 2 * R),
     (0, 2 * pN, r1Hon, r2Hon, 2 * R)]
  else
    let i := s / 6
    let j := s % 6
    let e1 := if i < 5 then (stateIdx (i + 1) j, 2 * xN, 0, 0, 0)
              else (stateIdx 5 0, 2 * xN, R, 0, R)
    let e2 := if j < 5 then (stateIdx i (j + 1), 2 * yN, 0, 0, 0)
              else (stateIdx 0 5, 2 * yN, 0, R, R)
    let k := max i j
    let tail :=
      if k == 0 then
        [(0, 2 * pN, 0, 0, R)]
      else if k == 1 then
        [(35 + i + 2 * j, 2 * pN, 0, 0, 0)]
      else if i == j then
        [(0, pN, (k : Int) * R, 0, (k : Int) * R),
         (0, pN, 0, (k : Int) * R, (k : Int) * R)]
      else
        let n := if k == 2 then 2 else 1
        if i > j then [(stateIdx (k - n) 0, 2 * pN, (n : Int) * R, 0, (n : Int) * R)]
        else [(stateIdx 0 (k - n), 2 * pN, 0, (n : Int) * R, (n : Int) * R)]
    [e1, e2] ++ tail

/-- Iterative BFS reachability over `n` states (returns `true` iff all `n` states are
    reachable from `start` along the adjacency list `adj`). -/
def bfsAllReached (n : Nat) (adj : Array (List Nat)) (start : Nat) : Bool :=
  let rec go (fuel : Nat) (visited : Array Bool) (frontier : List Nat) : Array Bool :=
    match fuel, frontier with
    | 0, _ => visited
    | _, [] => visited
    | fuel' + 1, u :: rest =>
      let nbrs := adj.getD u []
      let (vis', front') := nbrs.foldl (fun (acc : Array Bool × List Nat) v =>
        if v < n && !acc.1.getD v false then
          (acc.1.set! v true, v :: acc.2)
        else acc) (visited, rest)
      go fuel' vis' front'
  let init := (Array.replicate n false).set! start true
  let finalVis := go (n * n + n) init [start]
  (List.range n).all (fun i => finalVis.getD i false)

structure TwoMinerGameSpec where
  α1 : UQ
  α2 : UQ
  γ : UQ
  u1 : UQ
  u2 : UQ
  hh : Bool
  smH : Bool
  hSm : Bool
  smSm : Bool
  dilemma : Bool
  wDen : Nat
  wNums : Array Int

/-- Exact rational `rSM1` evaluated as `UQ` (zero GCD). -/
def rSM1UQ (a g : UQ) : UQ :=
  let one := UQ.ofNat 1
  let oma := UQ.sub one a
  let oma2 := UQ.mul oma oma
  let a2 := UQ.mul a a
  let a3 := UQ.mul a2 a
  let num := UQ.sub (UQ.mul (UQ.mul a oma2)
    (UQ.add (UQ.mul (UQ.ofNat 4) a) (UQ.mul g (UQ.sub one (UQ.mul (UQ.ofNat 2) a))))) a3
  let den := UQ.sub one (UQ.mul a (UQ.add one (UQ.mul (UQ.sub (UQ.ofNat 2) a) a)))
  -- `num / den = (num.num * den.den) / (num.den * den.num)` (valid when den.num > 0)
  ⟨num.num * (den.den : Int), num.den * den.num.toNat⟩

/-- Complete pure-kernel verifier for a 39-state two-miner game:
    checks weights > 0, weights[0] = 1, row sums = 1, stationarity `inflow = weights`,
    two-way BFS strong connectivity, exact joint payoffs `(u1, u2)`, and all 5 Nash flags! -/
def verifyTwoMinerGame (g : TwoMinerGameSpec) : Bool :=
  let n := 39
  if g.wNums.size != n || g.wDen == 0 then false
  else
    let D : Int := (g.α1.den : Int) * (g.α2.den : Int)
    let xN : Int := g.α1.num * (g.α2.den : Int)
    let yN : Int := g.α2.num * (g.α1.den : Int)
    let gN : Int := g.γ.num
    let gD : Int := (g.γ.den : Int)
    let probDen : Int := 2 * D
    let rewDen : Int := 2 * gD
    -- 1. Check weights strictly positive and normalized `w[0] = wDen`
    let okW := decide (g.wNums.getD 0 0 = (g.wDen : Int)) &&
      (List.range n).all (fun s => decide (0 < g.wNums.getD s 0))
    -- 2. Check edges, accumulate inflows, totals, and build forward & reverse adjacency lists
    let initInflow : Array Int := Array.replicate n 0
    let initAdj : Array (List Nat) := Array.replicate n []
    let (okEdges, inflow, tot1, tot2, totW, fwdAdj, revAdj) :=
      (List.range n).foldl (fun (st : Bool × Array Int × Int × Int × Int × Array (List Nat) × Array (List Nat)) s =>
        let (ok, inf, t1, t2, tw, fwd, rev) := st
        let ws := g.wNums.getD s 0
        let edges := gameEdgesInt xN yN D gN gD s
        let pSum := edges.foldl (fun acc e => acc + e.2.1) 0
        let okRow := decide (pSum = probDen) &&
          edges.all (fun e =>
            let (dst, p, r1, r2, rt) := e
            decide (dst < n) && decide (0 ≤ p) && decide (0 ≤ r1) &&
            decide (0 ≤ r2) && decide (r1 + r2 ≤ rt))
        let (inf', t1', t2', tw', fwd', rev') :=
          edges.foldl (fun (ac : Array Int × Int × Int × Int × Array (List Nat) × Array (List Nat)) e =>
            let (infA, a1, a2, aw, fA, rA) := ac
            let (dst, p, r1, r2, rt) := e
            if p > 0 then
              let wp := ws * p
              (infA.set! dst (infA.getD dst 0 + wp),
               a1 + wp * r1, a2 + wp * r2, aw + wp * rt,
               fA.set! s (dst :: fA.getD s []),
               rA.set! dst (s :: rA.getD dst []))
            else ac) (inf, t1, t2, tw, fwd, rev)
        (ok && okRow, inf', t1', t2', tw', fwd', rev'))
        (true, initInflow, 0, 0, 0, initAdj, initAdj)
    -- 3. Exact stationarity `inflow[s] == probDen * w[s]` for all 39 states
    let okStat := (List.range n).all (fun s =>
      decide (inflow.getD s 0 = probDen * g.wNums.getD s 0))
    -- 4. Exact two-way BFS strong connectivity from state 0
    let okConn := bfsAllReached n fwdAdj 0 && bfsAllReached n revAdj 0
    -- 5. Exact joint payoffs `u1 == tot1 / totW` and `u2 == tot2 / totW`
    let okPay := decide (0 < totW) &&
      decide (tot1 * (g.u1.den : Int) = g.u1.num * totW) &&
      decide (tot2 * (g.u2.den : Int) = g.u2.num * totW)
    -- 6. Exact normal-form Nash equilibrium classifications
    let one := UQ.ofNat 1
    let r1 := rSM1UQ g.α1 g.γ
    let r2 := rSM1UQ g.α2 g.γ
    -- Honest rival payoff when other plays SM1: `α2 / (1 - α1) * (1 - r1)`
    let oma1 := UQ.sub one g.α1
    let oma2 := UQ.sub one g.α2
    let u2_smH : UQ :=
      let num := UQ.mul g.α2 (UQ.sub one r1)
      ⟨num.num * (oma1.den : Int), num.den * oma1.num.toNat⟩
    let u1_hSm : UQ :=
      let num := UQ.mul g.α1 (UQ.sub one r2)
      ⟨num.num * (oma2.den : Int), num.den * oma2.num.toNat⟩
    let hhCalc := UQ.leB r1 g.α1 && UQ.leB r2 g.α2
    let smHCalc := UQ.leB g.α1 r1 && UQ.leB g.u2 u2_smH
    let hSmCalc := UQ.leB g.u1 u1_hSm && UQ.leB g.α2 r2
    let smSmCalc := UQ.leB u1_hSm g.u1 && UQ.leB u2_smH g.u2
    let dilCalc := smSmCalc && (UQ.ltB g.u1 g.α1 || UQ.ltB g.u2 g.α2)
    let okNash := (hhCalc == g.hh) && (smHCalc == g.smH) && (hSmCalc == g.hSm) &&
      (smSmCalc == g.smSm) && (dilCalc == g.dilemma)
    let _ := rewDen
    okW && okEdges && okStat && okConn && okPay && okNash

private def game0Spec : TwoMinerGameSpec := {
  α1 := ⟨1, 5⟩, α2 := ⟨1, 5⟩, γ := ⟨0, 1⟩,
  u1 := ⟨3980072075479, 24973201215455⟩, u2 := ⟨3980072075479, 24973201215455⟩,
  hh := true, smH := false,
  hSm := false, smSm := false,
  dilemma := false,
  wDen := 3424528394625,
  wNums := #[
    3424528394625, 684905678925, 202098415305, 62952351000, 20230410075, 6618062000,
    684905678925, 273962271570, 95212137375, 31632897675, 10372661550, 3398144710,
    202098415305, 95212137375, 38084854950, 13943550525, 4863242415, 1652277425,
    62952351000, 31632897675, 13943550525, 5577420210, 2088132525, 748081990,
    20230410075, 10372661550, 4863242415, 2088132525, 835253010, 316667000,
    6618062000, 3398144710, 1652277425, 748081990, 316667000, 126666800,
    410943407355, 410943407355, 164377362942
  ]
}
private def game1Spec : TwoMinerGameSpec := {
  α1 := ⟨1, 4⟩, α2 := ⟨1, 4⟩, γ := ⟨1, 2⟩,
  u1 := ⟨195892097, 742161844⟩, u2 := ⟨195892097, 742161844⟩,
  hh := true, smH := false,
  hSm := false, smSm := true,
  dilemma := false,
  wDen := 54961200,
  wNums := #[
    54961200, 13740300, 6020826, 2865944, 1414988, 708962,
    13740300, 6870150, 3222744, 1522172, 734290, 360813,
    6020826, 3222744, 1611372, 783386, 379419, 185058,
    2865944, 1522172, 783386, 391693, 192778, 94459,
    1414988, 734290, 379419, 192778, 96389, 47712,
    708962, 360813, 185058, 94459, 47712, 23856,
    6870150, 6870150, 3435075
  ]
}
private def game2Spec : TwoMinerGameSpec := {
  α1 := ⟨3, 10⟩, α2 := ⟨3, 10⟩, γ := ⟨1, 2⟩,
  u1 := ⟨209243399228251413, 594541779327966370⟩, u2 := ⟨209243399228251413, 594541779327966370⟩,
  hh := false, smH := false,
  hSm := false, smSm := true,
  dilemma := false,
  wDen := 213658957368281000,
  wNums := #[
    213658957368281000, 64097687210484300, 41502730776924420, 30223145225754000, 22869927837776700, 17458347111028875,
    64097687210484300, 38458612326290580, 23988402930964500, 16263464447015550, 11740017685437675, 8759509438939965,
    41502730776924420, 23988402930964500, 14393041758578700, 9196951861678275, 6281090864134785, 4512180090922425,
    30223145225754000, 16263464447015550, 9196951861678275, 5518171117006965, 3539778594342525, 2415587605579485,
    22869927837776700, 11740017685437675, 6281090864134785, 3539778594342525, 2123867156605515, 1361836428655500,
    17458347111028875, 8759509438939965, 4512180090922425, 2415587605579485, 1361836428655500, 817101857193300,
    25639074884193720, 25639074884193720, 15383444930516232
  ]
}
private def game3Spec : TwoMinerGameSpec := {
  α1 := ⟨7, 20⟩, α2 := ⟨7, 20⟩, γ := ⟨0, 1⟩,
  u1 := ⟨7416724645442096350790977, 17056152334516580055617330⟩, u2 := ⟨7416724645442096350790977, 17056152334516580055617330⟩,
  hh := false, smH := false,
  hSm := false, smSm := true,
  dilemma := false,
  wDen := 204442884807982648458000,
  wNums := #[
    204442884807982648458000, 71555009682793926960300, 68690998726920692387790, 78547129240450909017000, 93805890334717723232700, 112401597211670469358250,
    71555009682793926960300, 50088506777955748872210, 41572826926706754441000, 42041984658505182210300, 47546756247628016905050, 55981923710754470192155,
    68690998726920692387790, 41572826926706754441000, 29100978848694728108700, 24900037227519968611650, 25356377716301794930845, 28468405499469692793050,
    78547129240450909017000, 42041984658505182210300, 24900037227519968611650, 17430026059263978028155, 14975241321448020535650, 15205276387321199665045,
    93805890334717723232700, 47546756247628016905050, 25356377716301794930845, 14975241321448020535650, 10482668925013614374955, 8990780859317184914000,
    112401597211670469358250, 55981923710754470192155, 28468405499469692793050, 15205276387321199665045, 8990780859317184914000, 6293546601522029439800,
    21466502904838178088090, 21466502904838178088090, 15026552033386724661663
  ]
}
private def game4Spec : TwoMinerGameSpec := {
  α1 := ⟨7, 20⟩, α2 := ⟨7, 20⟩, γ := ⟨1, 2⟩,
  u1 := ⟨15007327964413381944095483, 34112304669033160111234660⟩, u2 := ⟨15007327964413381944095483, 34112304669033160111234660⟩,
  hh := false, smH := false,
  hSm := false, smSm := true,
  dilemma := false,
  wDen := 204442884807982648458000,
  wNums := #[
    204442884807982648458000, 71555009682793926960300, 68690998726920692387790, 78547129240450909017000, 93805890334717723232700, 112401597211670469358250,
    71555009682793926960300, 50088506777955748872210, 41572826926706754441000, 42041984658505182210300, 47546756247628016905050, 55981923710754470192155,
    68690998726920692387790, 41572826926706754441000, 29100978848694728108700, 24900037227519968611650, 25356377716301794930845, 28468405499469692793050,
    78547129240450909017000, 42041984658505182210300, 24900037227519968611650, 17430026059263978028155, 14975241321448020535650, 15205276387321199665045,
    93805890334717723232700, 47546756247628016905050, 25356377716301794930845, 14975241321448020535650, 10482668925013614374955, 8990780859317184914000,
    112401597211670469358250, 55981923710754470192155, 28468405499469692793050, 15205276387321199665045, 8990780859317184914000, 6293546601522029439800,
    21466502904838178088090, 21466502904838178088090, 15026552033386724661663
  ]
}
private def game5Spec : TwoMinerGameSpec := {
  α1 := ⟨2, 5⟩, α2 := ⟨1, 4⟩, γ := ⟨1, 2⟩,
  u1 := ⟨72156924307627830895950024388, 109787124700411374275409778781⟩, u2 := ⟨18417894798413747089461986521, 109787124700411374275409778781⟩,
  hh := false, smH := true,
  hSm := false, smSm := false,
  dilemma := false,
  wDen := 266750744774849107833790464000,
  wNums := #[
    266750744774849107833790464000, 66687686193712276958447616000, 34127409531868424437004892000, 22164893048898134075521750000, 16007804141606824502823437500, 12015824962942861110530059375,
    106700297909939643133516185600, 53350148954969821566758092800, 26988501051489825166491480000, 15613082482431709921831570000, 10306392277250657281587267500, 7382928054489808764608840625,
    116288669216245136407144427520, 50412226886049212728489344000, 23398457142108233248718928000, 12094847278499742280912360000, 7146268730525198482862997000, 4739738404427223126559285500,
    133900683205040575284749209600, 53640061555679828912583040000, 22769398245763250527633331200, 10530288472840709544273276800, 5491079610420256779213518000, 3268665264375953445427093700,
    155041278125133626042450206720, 60216344153555338075645767680, 24161845336694134729964774400, 10252576723309817500200504320, 4759576024995557086735533280, 2497360111999270649854720800,
    178855194064102275472250257408, 68800336177447704098320871424, 26864822179039579916566127616, 10817236234083821979221733632, 4608139468519178329499646720, 2150978911929502842316800000,
    37345104268478875096730664960, 23340690167799296935456665600, 18672552134239437548365332480
  ]
}

def all6Games : List TwoMinerGameSpec :=
  [game0Spec, game1Spec, game2Spec, game3Spec, game4Spec, game5Spec]

/-- Complete Machine-Checked Certification of ALL 6 Two-Miner 39-State Games in Table 4:
    exact positive weights, stationarity, two-way BFS strong connectivity, exact joint
    payoffs, and exact Nash equilibrium classifications. -/
theorem all_6_two_miner_games_verified :
    all6Games.all verifyTwoMinerGame = true := by
  decide +kernel

/-- Headline Bistability Theorem at `(α1, α2, γ) = (1/4, 1/4, 1/2)`:
    (1) Under Eyal-Sirer SM1, unilateral deviation from `(H, H)` gives exact tie `rSM1 (1/4) (1/2) = 1/4`,
        so `(H, H)` is a pure Nash equilibrium;
    (2) The 39-state joint `(SM1, SM1)` chain is strongly connected with exact stationary
        revenue `u1 = u2 = 195892097 / 742161844 > 1/4` (strictly exceeding honest mining),
        so `(SM1, SM1)` is simultaneously a pure Nash equilibrium (no Miner's Dilemma). -/
theorem bistability_at_quarter_quarter_half :
    rSM1 (1/4) (1/2) = 1/4 ∧
    verifyTwoMinerGame game1Spec = true ∧
    (1/4 : Rat) < 195892097 / 742161844 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (eyal_sirer_sm1_threshold (1/4) (1/2) (by grind) (by grind)).2.2.2
    exact h.mpr (by grind)
  · decide +kernel
  · grind

end Nakamoto2.TwoMinerNash
