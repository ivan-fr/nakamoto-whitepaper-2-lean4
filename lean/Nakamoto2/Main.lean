/-
  Nakamoto2/Main.lean
  Master entry module for the pure-kernel Lean 4.36.0 formalization of
  Confirmation Probabilities and Mining Incentives in Nakamoto Consensus.
  Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-1465)
-/

import Nakamoto2.Section11Exact
import Nakamoto2.Accounting

namespace Nakamoto2

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192

/-- Each pair checks the strict threshold at z and its failure at z-1. -/
def thresholdPair (q d z w : Nat) (eps : Int) : Bool :=
  nbTieLt q d z 1 eps && nbTieGe q d (z-1) 1 eps &&
  rosenfeldLt q d w 1 eps && rosenfeldGe q d (w-1) 1 eps

def allThresholds : List Bool := [
  thresholdPair 1 10 6 4 1000,
  thresholdPair 1 10 12 11 1000000,
  thresholdPair 1 10 19 17 1000000000,
  thresholdPair 3 20 9 7 1000,
  thresholdPair 3 20 19 17 1000000,
  thresholdPair 3 20 28 27 1000000000,
  thresholdPair 1 5 13 11 1000,
  thresholdPair 1 5 28 26 1000000,
  thresholdPair 1 5 43 41 1000000000,
  thresholdPair 1 4 20 17 1000,
  thresholdPair 1 4 42 40 1000000,
  thresholdPair 1 4 66 63 1000000000,
  thresholdPair 3 10 32 29 1000,
  thresholdPair 3 10 69 67 1000000,
  thresholdPair 3 10 108 105 1000000000,
  thresholdPair 7 20 58 55 1000,
  thresholdPair 7 20 128 124 1000000,
  thresholdPair 7 20 199 195 1000000000,
  thresholdPair 2 5 133 128 1000,
  thresholdPair 2 5 294 289 1000000,
  thresholdPair 2 5 458 453 1000000000,
  thresholdPair 9 20 539 530 1000,
  thresholdPair 9 20 1191 1181 1000000,
  thresholdPair 9 20 1858 1847 1000000000]

theorem all_threshold_pairs : allThresholds.all id = true := by decide +kernel

/-- Master Certificate Theorem bundling all headline machine-checked results:
    (1) Satoshi's 2008 page-8 table fails `P < 0.001` on all 8/8 rows under exact `NB_tie`;
    (2) 5/8 rows (`q >= 0.25`) fail even under Rosenfeld strict overtaking;
    (3) Exact minimum zero-delay confirmations `z*` certified for `q = 0.10..0.45`;
    (4) Exact infinite-state Bellman dual proof of `rho*(1/4, 1/2) <= 1/4`;
    (5) Exact 73-state rational stationary revenue above `1/3` at `gamma = 0`. -/
theorem nakamoto_2_0_master_certificate :
    (nbTieGt 1 10 5 1 1000 = true ∧
     nbTieGt 3 20 8 1 1000 = true ∧
     nbTieGt 1 5 11 1 1000 = true ∧
     nbTieGt 1 4 15 1 1000 = true ∧
     nbTieGt 3 10 24 1 1000 = true ∧
     nbTieGt 7 20 41 1 1000 = true ∧
     nbTieGt 2 5 89 1 1000 = true ∧
     nbTieGt 9 20 340 1 1000 = true) ∧
    (rosenfeldLt 1 10 5 1 1000 = true ∧
     rosenfeldLt 3 20 8 1 1000 = true ∧
     rosenfeldLt 1 5 11 1 1000 = true ∧
     rosenfeldGt 1 4 15 1 1000 = true ∧
     rosenfeldGt 3 10 24 1 1000 = true ∧
     rosenfeldGt 7 20 41 1 1000 = true ∧
     rosenfeldGt 2 5 89 1 1000 = true ∧
     rosenfeldGt 9 20 340 1 1000 = true) ∧
    allThresholds.all id = true ∧
    (Q.eqBool (vCore6C 0 0 0) (Q.ofInt 0) = true ∧
     Q.eqBool (vCore6C 0 1 1) ⟨-1, 4, by decide⟩ = true ∧
     checkAllCore6C = true ∧
     checkT3Core6C = true) ∧
    (∀ a h f, f < 3 → (f = 2 → a ≥ h ∧ h ≥ 1) → Global.Cell a h f) ∧
    ((∀ r w, Global.Policy 0 0 0 r w → 4*r ≤ w) ∧ Global.Policy 0 0 0 (1/4) 1) ∧
    (verifyStationaryAndStrictBeat6D = true) := by
  exact ⟨satoshi_page8_all8_fail_nb_tie,
         satoshi_page8_rosenfeld_audit,
         all_threshold_pairs,
         nakamoto_6c_core_and_seam_verified,
         Global.global_bellman, Global.finite_optimality,
         ssz_beats_one_third_at_gamma_zero⟩

end Nakamoto2
