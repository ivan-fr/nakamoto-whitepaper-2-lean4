/-
  Nakamoto2/Main.lean
  Master entry module for the pure-kernel Lean 4.36.0 formalization of
  Hardening Nakamoto Consensus (Nakamoto 2.0).
  Author: Ivan Besevic (Independent Researcher, ORCID: 0009-0004-4124-1465)
-/

import Nakamoto2.Section11Exact
import Nakamoto2.Section6Bellman

namespace Nakamoto2

/-- Master Certificate Theorem bundling all headline machine-checked results:
    (1) Satoshi's 2008 page-8 table fails `P < 0.001` on all 8/8 rows under exact `NB_tie`;
    (2) 5/8 rows (`q >= 0.25`) fail even under Rosenfeld strict overtaking;
    (3) Exact minimum zero-delay confirmations `z*` certified for `q = 0.10..0.40`;
    (4) Exact infinite-state Bellman dual proof of `rho*(1/4, 1/2) <= 1/4`;
    (5) Exact 73-state rational stationary refutation of Eyal-Sirer `1/3` at `gamma = 0`. -/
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
    (Q.eqBool (vCore6C 0 0 0) (Q.ofInt 0) = true ∧
     Q.eqBool (vCore6C 0 1 1) ⟨-1, 4, by decide⟩ = true ∧
     checkAllCore6C = true ∧
     checkT3Core6C = true) ∧
    (verifyStationaryAndStrictBeat6D = true) := by
  exact ⟨satoshi_page8_all8_fail_nb_tie,
         satoshi_page8_rosenfeld_audit,
         nakamoto_6c_core_and_seam_verified,
         ssz_beats_one_third_at_gamma_zero⟩

end Nakamoto2
