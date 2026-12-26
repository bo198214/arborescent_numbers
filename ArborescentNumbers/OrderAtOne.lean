module

public import ArborescentNumbers.CoppiceOrder
public import ArborescentNumbers.MainTheorem

/-!
# Conjectures 13 and 4 are true

Definition 44 of the thesis orders functions on `ℝ_{>1}` by their values close to `1`.  By
Proposition 126 this is a linear coppice order on `P°_I`.  Here linearity is obtained from the
asymptotic expansions.  The isomorphism `F ≅ P°_I` transports the order to `F`, which proves
Conjecture 13, and Conjecture 4 is a consequence.
-/

@[expose] public section

namespace Arborescent

open Filter Topology

/-- Definition 44 for `a = 1`: `f` is smaller than `g` on some interval `(1, 1 + δ)`. -/
def LtAtOne (f g : PowInvFun) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : R1, (x : ℝ) < 1 + δ → f x < g x

/-- Comparison near `0+` in logarithmic coordinates is comparison near `1+`. -/
theorem ltAtOne_of_eventually {f g : PowInvFun}
    (h : ∀ᶠ y in 𝓝[>] 0, logCoord f y < logCoord g y) : LtAtOne f g := by
  obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hε : (0 : ℝ) < ε := hε
  refine ⟨Real.exp ε - 1, sub_pos.mpr (Real.one_lt_exp_iff.mpr hε), fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := zero_lt_one.trans x.2
  have hy : 0 < Real.log x := Real.log_pos x.2
  have hyε : Real.log x < ε := by
    rw [Real.log_lt_iff_lt_exp hx0]
    linarith
  have h1 : (⟨Real.exp (Real.log x), Real.one_lt_exp_iff.mpr hy⟩ : R1) = x :=
    Subtype.ext (Real.exp_log hx0)
  have h2 : logCoord f (Real.log x) < logCoord g (Real.log x) := h ⟨hy, hyε⟩
  have h3 := Real.exp_lt_exp.mpr h2
  rw [exp_logCoord f hy, exp_logCoord g hy, h1] at h3
  exact h3

/-- Proposition 126 for `a = 1`: the order at `1` is a linear coppice order on `P°_I`. -/
theorem isLinearCoppiceOrder_ltAtOne : IsLinearCoppiceOrder LtAtOne where
  irrefl f := by
    rintro ⟨δ, hδ, h⟩
    refine lt_irrefl _ (h ⟨1 + δ / 2, ?_⟩ ?_)
    · change (1 : ℝ) < 1 + δ / 2
      linarith
    · change 1 + δ / 2 < 1 + δ
      linarith
  trans f g k := by
    rintro ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun x hx => (h x ?_).trans (h' x ?_)⟩
    · exact hx.trans_le (by linarith [min_le_left δ δ'])
    · exact hx.trans_le (by linarith [min_le_right δ δ'])
  add_left c f g := by
    rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x hx => ?_⟩
    change (f x : ℝ) ^ (c x : ℝ) < (g x : ℝ) ^ (c x : ℝ)
    exact Real.rpow_lt_rpow (zero_lt_one.trans (f x).2).le (h x hx) (zero_lt_one.trans (c x).2)
  add_right c f g := by
    rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x hx => ?_⟩
    change (c x : ℝ) ^ (f x : ℝ) < (c x : ℝ) ^ (g x : ℝ)
    exact Real.rpow_lt_rpow_of_exponent_lt (c x).2 (h x hx)
  mul_left c f g := by
    rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx => c.1.strictMono (h x hx)⟩
  mul_right c f g := by
    rintro ⟨δ, hδ, h⟩
    let z : R1 := ⟨1 + δ, by change (1 : ℝ) < 1 + δ; linarith⟩
    refine ⟨(c⁻¹ z : ℝ) - 1, sub_pos.mpr (c⁻¹ z).2, fun x hx => h (c x) ?_⟩
    have h1 : x < c⁻¹ z := by
      change (x : ℝ) < (c⁻¹ z : ℝ)
      linarith
    have h2 : c x < c (c⁻¹ z) := c.1.strictMono h1
    rw [PowInvFun.apply_inv_self] at h2
    exact h2
  trichotomous f g := by
    obtain ⟨r, rfl⟩ := toPowInvFun_surjective f
    obtain ⟨s, rfl⟩ := toPowInvFun_surjective g
    by_cases hrs : r = s
    · exact Or.inr (Or.inl (congrArg _ hrs))
    · have hne : (FracTree.lift TSeries r).ser ≠ (FracTree.lift TSeries s).ser := fun h =>
        hrs (FracTree.injective_formal _ (TSeries.ext h))
      rcases (hasExpansion r).eventually_lt_or_lt (hasExpansion s) hne with h | h
      · exact Or.inl (ltAtOne_of_eventually h)
      · exact Or.inr (Or.inr (ltAtOne_of_eventually h))

/-- The order of fractional trees by the values of their functions close to `1`. -/
def FracTree.LtAtOne (r s : FracTree) : Prop :=
  Arborescent.LtAtOne (toPowInvFun r) (toPowInvFun s)

theorem FracTree.isLinearCoppiceOrder_ltAtOne : IsLinearCoppiceOrder FracTree.LtAtOne :=
  Arborescent.isLinearCoppiceOrder_ltAtOne.comap toPowInvFun toPowInvFun_injective

/-- The order is oriented such that `1 < 2`, where `2 = 1 ⊕ 1`. -/
theorem FracTree.one_ltAtOne_two : FracTree.LtAtOne 1 (1 + 1) := by
  refine ⟨1, one_pos, fun x _ => ?_⟩
  change (x : ℝ) < (x : ℝ) ^ (x : ℝ)
  exact Real.self_lt_rpow_of_one_lt x.2 x.2

/-- **Conjecture 13** of *Arborescent Numbers* is true: `F` allows a linear coppice order. -/
theorem conjecture13 : Conjecture13 := ⟨_, FracTree.isLinearCoppiceOrder_ltAtOne⟩

/-- **Conjecture 4** of *Arborescent Numbers* is true: for `n ≥ 1` the function `x ↦ xⁿ` on `F` is
injective. -/
theorem conjecture4 : Conjecture4 := conjecture4_of_conjecture13 conjecture13

end Arborescent
