-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AbelianAffine.Defs
public import AbelianAffine.Proofs.AffinePaths
public import AbelianAffine.Proofs.RecurrentGraph
public import AbelianAffine.Proofs.LabelRecovery

/-!
# Theorem 3: Assembly of Induction on Recurrence Order

Assembles `orderKStepOne_zero_of_Q`, `orderK_of_stepOne`, `orderKStepOne_succ`, and
`thm_3_fullabelian_of_orderK` to prove Theorem 3 (`thm:fullabelian`) from
`ScalarConvergenceProp (max 1 (max (k - 1) m))` and `CharacterSeparation G`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace AbelianAffine

/-- Induction on `k ≤ d + 1`: `Q(d)` (`d ≥ 1`) implies `OrderKConvergence d k` for all `k ≤ d + 1`. -/
theorem orderKConvergence_of_Q (d : ℕ) (hd : 1 ≤ d) (hQ : ScalarConvergenceProp d) :
    ∀ k : ℕ, k ≤ d + 1 → OrderKConvergence d k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact orderK_of_stepOne d 0 (orderKStepOne_zero_of_Q d hd hQ)
  | succ r ih =>
    intro hr
    have hprev : OrderKConvergence d r := ih (by omega)
    exact orderK_of_stepOne d (r + 1) (orderKStepOne_succ d (r + 1) (by omega) hr hprev)

/-- Theorem 3 (`thm:fullabelian`) conditional on `Q(d)` for `d = max(1, k - 1, m)`:
explicitly establishes the degree sufficiency stated at the end of Theorem 3 without
invoking Theorem 1. -/
theorem thm_3_fullabelian_of_Q
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (hSep : CharacterSeparation G)
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    (hQ : ScalarConvergenceProp (max 1 (max (k - 1) m)))
    (S : Fin k → AffineSkewProduct R G)
    (hcomm : ∀ i j, CommuteAE ν mG (S i) (S j))
    (f : Fin k → Z × G → ℂ)
    (hf_m : ∀ i, Measurable (f i))
    (hf_b : ∀ i, ∃ M : ℝ, ∀ p, ‖f i p‖ ≤ M)
    (θ : Fin m → Z → ℝ)
    (hθ : ∀ j, Measurable (θ j)) :
    ∀ᵐ p ∂(ν.prod mG), ∃ L : ℂ, Filter.Tendsto
      (fun N : ℕ => multipleErgodicAvg R (fun i => (S i).toFun) f θ N p)
      Filter.atTop (𝓝 L) := by
  have hd : 1 ≤ max 1 (max (k - 1) m) := le_max_left _ _
  have hkd : k ≤ max 1 (max (k - 1) m) + 1 := by omega
  have hOrd := orderKConvergence_of_Q (max 1 (max (k - 1) m)) hd hQ k hkd
  exact thm_3_fullabelian_of_orderK ν R hR mG hSep k hk m hOrd S hcomm f hf_m hf_b θ hθ

end AbelianAffine
