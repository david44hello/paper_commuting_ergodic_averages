-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Transfer
import TwoCommuting.Theorems

/-!
# The pointwise theorem for two commuting maps

The theorem of Guo, Xiao and Zhang, which was also proved by van Doorn, Durcik, Roos, Slavíková and
Thiele, is available in Lean in the library `TwoCommuting` by J. Roos.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PoissonSuspensions

/-- Theorem 1.1 of Guo, Xiao and Zhang. -/
theorem pairTheorem : PairTheorem := by
  intro X _ μ _ S Q hS hQ hcomm p q hp hq hpq F G hF hG
  have h := pointwise_convergence_two_commuting hS hQ hcomm hp hq hpq
    (hF.comp_measurePreserving hS) (hG.comp_measurePreserving hQ)
  filter_upwards [h] with x hx
  obtain ⟨L, hL⟩ := hx
  refine ⟨L, hL.congr fun N => ?_⟩
  simp only [average]
  congr 1
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun n => F (S^[n] x) * G (Q^[n] x)) 0 N 1 |>.symm.trans
    (Finset.sum_congr rfl fun n _ => ?_) |>.symm]
  · rfl
  · simp only [Function.comp_apply, Function.iterate_succ_apply']

end PoissonSuspensions
