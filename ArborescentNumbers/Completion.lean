module

public import ArborescentNumbers.SlopeDense

/-!
# A topological completion of the fractional trees

`ℚ₊` has the completion `ℝ₊`.  Section 8 of the thesis asks for the analogous step for the coppice
`F` of fractional trees; the relevant uniformity is the bilateral one.  Order completions are
excluded, because they are commutative (Proposition 132).

`F` embeds into the coppice `SlopeSeries ℝ` of the formal power series `a X + b X² + ⋯`, `a > 0`,
with composition as multiplication and `φ ⊕ ψ = ψ + exp φ - 1`.  With the topology of convergence of
all coefficients this is a connected Hausdorff coppice, complete in the bilateral uniformity, and
`F` is dense in it.  The size `|x| : F → ℚ₊` extends to the slope `a`, a continuous homomorphism onto
`ℝ₊`.
-/

@[expose] public section

namespace Arborescent

open Filter Topology

/-- The bilateral uniformity of a group with the topology induced by a homomorphism is the induced
one. -/
theorem isUniformInducing_bilateral {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (f : G →* H)
    (hf : IsInducing f) :
    @IsUniformInducing G H (bilateralUniformSpace G) (bilateralUniformSpace H) f := by
  refine @IsUniformInducing.mk G H (bilateralUniformSpace G) (bilateralUniformSpace H) f ?_
  change comap _ (comap (fun p : H × H => p.2 * p.1⁻¹) (𝓝 1) ⊓
    comap (fun p : H × H => p.1⁻¹ * p.2) (𝓝 1)) =
    comap (fun p : G × G => p.2 * p.1⁻¹) (𝓝 1) ⊓ comap (fun p : G × G => p.1⁻¹ * p.2) (𝓝 1)
  rw [hf.nhds_eq_comap, map_one, Filter.comap_inf]
  simp only [comap_comap, Function.comp_def, map_mul, map_inv]

namespace FracTree

/-- The topology on `F` in which trees converge if all coefficients of their series do. -/
@[instance_reducible] noncomputable def slopeTopology : TopologicalSpace FracTree :=
  .induced toSlope inferInstance

attribute [local instance] slopeTopology

theorem isInducing_toSlope : IsInducing toSlope := ⟨rfl⟩

/-- `F` with this topology is a topological coppice. -/
theorem isTopologicalCoppice : IsTopologicalCoppice FracTree where
  continuous_mul := isInducing_toSlope.continuous_iff.mpr <| by
    simp only [Function.comp_def, toSlope.map_mul]
    exact (isInducing_toSlope.continuous.comp continuous_fst).mul
      (isInducing_toSlope.continuous.comp continuous_snd)
  continuous_inv := isInducing_toSlope.continuous_iff.mpr <| by
    simp only [Function.comp_def, toSlope.map_inv]
    exact isInducing_toSlope.continuous.inv
  continuous_add := isInducing_toSlope.continuous_iff.mpr <| by
    simp only [Function.comp_def, toSlope.map_add]
    exact (isInducing_toSlope.continuous.comp continuous_fst).add
      (isInducing_toSlope.continuous.comp continuous_snd)

/-- The multiplication of `F` is not commutative: `2 * 3 ≠ 3 * 2` for `2 = 1 + 1`, `3 = 2 + 1`. -/
theorem not_commutative : ¬ ∀ x y : FracTree, x * y = y * x := by
  intro h
  have h2 := jet_add jet_one jet_one
  have h3 := jet_add h2 jet_one
  -- the second coefficients of the two products differ
  have h4 := congrArg (fun t => PowerSeries.coeff 2 (toSlope t).ser) (h (1 + 1) (1 + 1 + 1))
  simp only [toSlope.map_mul, SlopeSeries.ser_mul] at h4
  rw [coeff_subst_split (toSlope _).zero' (toSlope _).zero' (by norm_num),
    coeff_subst_split (toSlope _).zero' (toSlope _).zero' (by norm_num)] at h4
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton,
    SlopeSeries.coeff_pow_self (toSlope _).zero', h2.1, h2.2.1, h3.1, h3.2.1] at h4
  norm_num at h4

end FracTree

/-- The slope takes every positive real value. -/
theorem SlopeSeries.slope_surjective :
    Function.Surjective (slope : SlopeSeries ℝ → {x : ℝ // 0 < x}) := fun a =>
  ⟨FracTree.linear a, Subtype.ext (by
    rw [coe_slope, FracTree.coeff_linear, PowerSeries.coeff_one_X, mul_one])⟩

/-- **A completion of `F`.**  There is a topology on `F` for which `F` is a Hausdorff coppice, and a
connected Hausdorff left-commutative coppice `X`, complete in the bilateral uniformity, such that
`F` is a dense subcoppice of `X` with the induced bilateral uniformity.  The size `|x| : F → ℚ₊`
extends to a continuous homomorphism from `X` onto the positive real numbers. -/
theorem exists_bilateral_completion :
    ∃ (_ : TopologicalSpace FracTree) (_ : IsTopologicalCoppice FracTree) (X : Type)
      (_ : LcCoppice X) (_ : TopologicalSpace X) (_ : IsTopologicalCoppice X)
      (ι : FracTree →ᶜ X) (σ : X →ᶜ {x : ℝ // 0 < x}),
      T2Space FracTree ∧ T2Space X ∧ ConnectedSpace X ∧
      @CompleteSpace X (bilateralUniformSpace X) ∧
      Function.Injective ι ∧ DenseRange ι ∧
      @IsUniformInducing _ _ (bilateralUniformSpace FracTree) (bilateralUniformSpace X) ι ∧
      Continuous σ ∧ Function.Surjective σ ∧
      ∀ t, (σ (ι t) : ℝ) = ((FracTree.size t : ℚ) : ℝ) := by
  let := FracTree.slopeTopology
  have := FracTree.isTopologicalCoppice
  refine ⟨_, this, SlopeSeries ℝ, inferInstance, inferInstance, inferInstance, FracTree.toSlope,
    SlopeSeries.slope, ?_, inferInstance, inferInstance, SlopeSeries.completeSpace_bilateral,
    FracTree.toSlope_injective, FracTree.denseRange_toSlope, ?_, SlopeSeries.continuous_slope,
    SlopeSeries.slope_surjective, FracTree.slope_toSlope⟩
  · exact T2Space.of_injective_continuous FracTree.toSlope_injective
      FracTree.isInducing_toSlope.continuous
  · exact isUniformInducing_bilateral
      (MonoidHom.mk' FracTree.toSlope FracTree.toSlope.map_mul) FracTree.isInducing_toSlope

end Arborescent
