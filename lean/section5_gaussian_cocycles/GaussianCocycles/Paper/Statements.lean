-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GaussianCocycles.Defs
import GaussianCocycles.Proofs.Lemma2
import GaussianCocycles.Proofs.Theorem1

/-!
# Statements of Theorem 1 and Lemma 2

This file states every numbered result of *Pointwise multiple ergodic averages for commuting
Gaussian cocycles*:
* `lemma_2_gaussian_pairs` — Lemma 2 (`lem:gaussian-pairs`)
* `theorem_1_gaussian` — Theorem 1 (`thm:gaussian`), Part 1 (Gaussian cocycles on `Z × Ω`)
* `theorem_1_product_affine_thm1` — Theorem 1 (`thm:gaussian`), Part 2 with `Affine` Theorem 1
* `theorem_1_product_affine_cor5` — Theorem 1 (`thm:gaussian`), Part 2 with `Affine` Corollary 5
* `theorem_1_product_affine_thm6` — Theorem 1 (`thm:gaussian`), Part 2 with `Affine` Theorem 6
* `theorem_1_product_affine_thm7` — Theorem 1 (`thm:gaussian`), Part 2 with `Affine` Theorem 7
* `theorem_1_product_affine_cor8` — Theorem 1 (`thm:gaussian`), Part 2 with `Affine` Corollary 8
* `theorem_1_product_torus_aut` — Theorem 1 (`thm:gaussian`), Part 2 special case of torus
  group automorphism cocycles (`G = Fin d → ℝ/ℤ`, all measurable commuting automorphism cocycles)

All external inputs (`GXZTheorem1_1` from Guo–Xiao–Zhang v3 Theorem 1.1, and
`AffineThm1Statement`, `AffineCor5Statement`, `AffineThm6Statement`, `AffineThm7Statement`,
`AffineCor8Statement` from the companion `Affine` manuscript) appear strictly as explicit typed
`Prop` hypotheses. No custom axioms are declared.
-/

@[expose] public section

namespace GaussianCocycles

open MeasureTheory Filter Topology Complex

/-- **Lemma 2 (`lem:gaussian-pairs`)**: Given `GXZTheorem1_1` (Guo–Xiao–Zhang v3, Theorem 1.1),
an invertible standard probability base `(Z, ν, R)`, a real isonormal Gaussian field `(Ω, ρ, W)`
indexed by a separable real Hilbert space `H`, a commuting measurable Gaussian cocycle family
`F` of size `k`, distinct indices `i ≠ j`, and vectors `v_i, v_j ∈ H`, the pair covariances
`c_n(z) = ∫_Ω W(v_i)(T_i^n(z, ω)) W(v_j)(T_j^n(z, ω)) dρ(ω)` can be approximated by finite
moving-phase sums `c_n^(m)(z) = ∑_{a < m} b_a(R^n z) e(n α_a(R^n z))` with measurable
coefficients `b_a : Z → ℂ` and measurable frequencies `α_a : Z → ℝ/ℤ` satisfying
`∑_{a < m} |b_a(y)| ≤ ‖v_i‖ * ‖v_j‖` for every `m` and `y` (indeed `∑' a, ‖b_a(y)‖ ≤ ‖v_i‖ * ‖v_j‖`),
and for `ν`-almost every `z`,
`lim_{m → ∞} limsup_{N → ∞} (1 / N) ∑_{n=1}^N |c_n(z) - c_n^(m)(z)| = 0`. -/
theorem lemma_2_gaussian_pairs
    (hGXZ : GXZTheorem1_1)
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {GF : IsonormalGaussianField H Ω ρ} {k : ℕ}
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i j : Fin k) (hij : i ≠ j) (v_i v_j : H) :
    ∃ (b : ℕ → Z → ℂ) (α : ℕ → Z → CircleT),
      (∀ a : ℕ, Measurable (b a)) ∧
      (∀ a : ℕ, Measurable (α a)) ∧
      (∀ (m : ℕ) (y : Z), ∑ a ∈ Finset.range m, ‖b a y‖ ≤ ‖v_i‖ * ‖v_j‖) ∧
      ∀ᵐ z ∂ν,
        Tendsto
          (fun m : ℕ =>
            Filter.limsup
              (fun N : ℕ =>
                ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
                  ‖((∫ ω, GF.W v_i (((F.T i)^[n] (z, ω)).2) *
                          GF.W v_j (((F.T j)^[n] (z, ω)).2) ∂ρ : ℝ) : ℂ) -
                    ∑ a ∈ Finset.range m,
                      b a (R^[n] z) * eCircle ((n : ℤ) • α a (R^[n] z))‖)
              atTop)
          atTop (𝓝 0) :=
  lemma_2_gaussian_pairs_proof hGXZ F i j hij v_i v_j

/-- **Theorem 1 (`thm:gaussian`), Part 1**: Given `GXZTheorem1_1` (Guo–Xiao–Zhang v3, Theorem 1.1),
for every finite (`k ≥ 1`) commuting family `F` of measurable base-dependent Gaussian skew products
`T_i(z, ω) = (R z, τ_{i,z} ω)` over an invertible standard probability base `(Z, ν, R)` with
isonormal Gaussian fiber `(Ω, ρ, W)` indexed by a separable real Hilbert space `H` (with no spectral
condition on the cocycles), every fixed measurable circle function `θ : Z → ℝ/ℤ`, and every tuple
of bounded measurable inputs `f_1, ..., f_k : Z × Ω → ℂ`, the weighted multiple ergodic averages
`A_N(z, ω) = (1 / N) ∑_{n=1}^N e(n θ(R^n z)) ∏_{i=1}^k f_i(T_i^n(z, ω))` converge
`(ν × ρ)`-almost everywhere as `N → ∞`. -/
theorem theorem_1_gaussian
    (hGXZ : GXZTheorem1_1)
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {GF : IsonormalGaussianField H Ω ρ} {k : ℕ} (hk : 1 ≤ k)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod ρ) R F.T Prod.fst θ f :=
  theorem_1_gaussian_proof hGXZ hk F θ hθ f hf

/-- **Theorem 1 (`thm:gaussian`), Part 2 (`Affine` Theorem 1)**: Given `GXZTheorem1_1` and
`AffineThm1Statement` (companion `Affine`, Theorem 1), for every finite (`k ≥ 1`) commuting
Gaussian cocycle family `F` on `Z × Ω` and compact metrizable affine cocycle family `A` on `Z × G`
satisfying `IsAffineThm1 A` (a.e. ergodic pairwise ratio linear parts), every measurable
`θ : Z → ℝ/ℤ`, and every tuple of bounded measurable functions `f_1, ..., f_k : Z × G × Ω → ℂ`,
the weighted multiple ergodic averages for `(z, x, ω) ↦ (R z, a_i(z) A_i(z)(x), τ_{i,z}(ω))`
converge `(ν × m × ρ)`-almost everywhere as `N → ∞`. -/
theorem theorem_1_product_affine_thm1
    (hGXZ : GXZTheorem1_1)
    (hAff1 : AffineThm1Statement)
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsHaarMeasure m]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {GF : IsonormalGaussianField H Ω ρ} {k : ℕ} (hk : 1 ≤ k)
    (A : CompactAffineFamily Z ν R hR G m k) (hA : IsAffineThm1 A)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × G × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (A.productMap F) Prod.fst θ f :=
  theorem_1_product_affine_thm1_proof hGXZ hAff1 hk A hA F θ hθ f hf

/-- **Theorem 1 (`thm:gaussian`), Part 2 (`Affine` Corollary 5)**: Given `GXZTheorem1_1` and
`AffineCor5Statement` (companion `Affine`, Corollary 5), for every finite (`k ≥ 1`) commuting
Gaussian cocycle family `F` on `Z × Ω` and commuting fiber skew-product family `A` on `Z × G`
satisfying `IsAffineCor5 A` (retained `Affine` Theorem 1 subfamily plus maps with pure-point
fiber ratios against retained partners), every measurable `θ : Z → ℝ/ℤ`, and every tuple of
bounded measurable inputs `f_1, ..., f_k : Z × G × Ω → ℂ`, the weighted multiple ergodic averages
for `(z, x, ω) ↦ (R z, L_i(z)(x), τ_{i,z}(ω))` converge `(ν × m × ρ)`-almost everywhere. -/
theorem theorem_1_product_affine_cor5
    (hGXZ : GXZTheorem1_1)
    (hCor5 : AffineCor5Statement)
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsHaarMeasure m]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {GF : IsonormalGaussianField H Ω ρ} {k : ℕ} (hk : 1 ≤ k)
    (A : FiberSkewFamily Z ν R hR G m k) (hA : Nonempty (IsAffineCor5 A))
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × G × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (relIndepProductMap A F) Prod.fst θ f :=
  theorem_1_product_affine_cor5_proof hGXZ hCor5 hk A hA F θ hθ f hf

/-- **Theorem 1 (`thm:gaussian`), Part 2 (`Affine` Theorem 6)**: Given `GXZTheorem1_1` and
`AffineThm6Statement` (companion `Affine`, Theorem 6), for every finite (`k ≥ 1`) commuting
Gaussian cocycle family `F` on `Z × Ω` and compact metrizable affine cocycle family `A` on `Z × G`
satisfying `IsAffineThm6 hk A` (varying closed normal subgroups `H_z`), every measurable
`θ : Z → ℝ/ℤ`, and every tuple of bounded measurable inputs `f_1, ..., f_k : Z × G × Ω → ℂ`,
the weighted multiple ergodic averages converge `(ν × m × ρ)`-almost everywhere. -/
theorem theorem_1_product_affine_thm6
    (hGXZ : GXZTheorem1_1)
    (hAff6 : AffineThm6Statement)
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsHaarMeasure m]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {GF : IsonormalGaussianField H Ω ρ} {k : ℕ} (hk : 1 ≤ k)
    (A : CompactAffineFamily Z ν R hR G m k) (hA : Nonempty (IsAffineThm6 hk A))
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × G × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (A.productMap F) Prod.fst θ f :=
  theorem_1_product_affine_thm6_proof hGXZ hAff6 hk A hA F θ hθ f hf

/-- **Theorem 1 (`thm:gaussian`), Part 2 (`Affine` Theorem 7)**: Given `GXZTheorem1_1` and
`AffineThm7Statement` (companion `Affine`, Theorem 7), for every finite (`k ≥ 1`) commuting
Gaussian cocycle family `F` on `Z × Ω` and compact metrizable abelian affine cocycle family `A`
on `Z × G` satisfying `IsAffineThm7 hk A`, every measurable `θ : Z → ℝ/ℤ`, and every tuple of
bounded measurable inputs `f_1, ..., f_k : Z × G × Ω → ℂ`, the weighted multiple ergodic averages
converge `(ν × m × ρ)`-almost everywhere. -/
theorem theorem_1_product_affine_thm7
    (hGXZ : GXZTheorem1_1)
    (hAff7 : AffineThm7Statement)
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsAddHaarMeasure m]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {GF : IsonormalGaussianField H Ω ρ} {k : ℕ} (hk : 1 ≤ k)
    (A : CompactAbelianAffineFamily Z ν R hR G m k) (hA : IsAffineThm7 hk A)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × G × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (A.productMap F) Prod.fst θ f :=
  theorem_1_product_affine_thm7_proof hGXZ hAff7 hk A hA F θ hθ f hf

/-- **Theorem 1 (`thm:gaussian`), Part 2 (`Affine` Corollary 8)**: Given `GXZTheorem1_1` and
`AffineCor8Statement` (companion `Affine`, Corollary 8), for every finite (`k ≥ 1`) commuting
Gaussian cocycle family `F` on `Z × Ω` and compact metrizable abelian affine cocycle family `A`
on `Z × G` satisfying `IsAffineCor8 A` (torsion-free dual of finite rank, with either group
automorphism cocycles or semisimple ratio linear parts), every measurable `θ : Z → ℝ/ℤ`, and
every tuple of bounded measurable inputs `f_1, ..., f_k : Z × G × Ω → ℂ`, the weighted multiple
ergodic averages converge `(ν × m × ρ)`-almost everywhere. -/
theorem theorem_1_product_affine_cor8
    (hGXZ : GXZTheorem1_1)
    (hCor8 : AffineCor8Statement)
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsAddHaarMeasure m]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {GF : IsonormalGaussianField H Ω ρ} {k : ℕ} (hk : 1 ≤ k)
    (A : CompactAbelianAffineFamily Z ν R hR G m k) (hA : IsAffineCor8 A)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × G × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (A.productMap F) Prod.fst θ f :=
  theorem_1_product_affine_cor8_proof hGXZ hCor8 hk A hA F θ hθ f hf

/-- **Theorem 1 (`thm:gaussian`), Part 2 (Torus group automorphism cocycles)**: Given
`GXZTheorem1_1` and `AffineCor8Statement` (companion `Affine`, Corollary 8), for any `d : ℕ`,
any finite (`k ≥ 1`) commuting family `A` of measurable group automorphism cocycles (`trans = 0`)
on the `d`-torus `Fin d → ℝ/ℤ` with normalized Haar measure `m` (with no spectral or mixing
condition), any commuting Gaussian cocycle family `F` over the same invertible standard probability
base `(Z, ν, R)`, any measurable `θ : Z → ℝ/ℤ`, and any bounded measurable inputs
`f_1, ..., f_k : Z × (Fin d → ℝ/ℤ) × Ω → ℂ`, the weighted multiple ergodic averages converge
`(ν × m × ρ)`-almost everywhere as `N → ∞`. -/
theorem theorem_1_product_torus_aut
    (hGXZ : GXZTheorem1_1)
    (hCor8 : AffineCor8Statement)
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    (d : ℕ)
    {m : Measure (Fin d → CircleT)} [IsProbabilityMeasure m] [Measure.IsAddHaarMeasure m]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {GF : IsonormalGaussianField H Ω ρ} {k : ℕ} (hk : 1 ≤ k)
    (A : CompactAbelianAffineFamily Z ν R hR (Fin d → CircleT) m k)
    (hAut : ∀ (i : Fin k) (z : Z), A.trans i z = 0)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × (Fin d → CircleT) × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (A.productMap F) Prod.fst θ f :=
  theorem_1_product_torus_aut_proof hGXZ hCor8 d hk A hAut F θ hθ f hf

end GaussianCocycles
