module

public import ArborescentNumbers.TameFunctions
public import ArborescentNumbers.OrderAtOne

/-!
# Conjectures 3, 15 and 17: fixed points and the order at infinity

In logarithmic coordinates the functions `ℝ_{>1} → ℝ_{>1}` generated from the identity by `f g`, `f ^ g`,
composition and inversion belong to the class `Tame`.  So two different functions of this kind agree at
only finitely many points.  In particular a function other than the identity has only finitely many
fixed points; these are Conjecture 3 and, for the subset `P°_I`, Conjecture 17.  Beyond the last common
point one of two different functions is larger.  So the comparison for large `x` is a linear order, which
is Conjecture 15.
-/

@[expose] public section

namespace Arborescent

open Set Filter Topology

/-- The product of two numbers greater than `1`. -/
def R1.mul (x y : R1) : R1 := ⟨(x : ℝ) * y, one_lt_mul_of_lt_of_le x.2 (le_of_lt y.2)⟩

/-- Definition 21 word for word for `I = ℝ_{>1}` and `A = {x y, x ^ y}`: the smallest set of functions
`ℝ_{>1} → ℝ_{>1}` that contains `id` and with `f` and `g` also `f g`, `f ^ g`, `f ∘ g` and the inverse
function of `f`. -/
inductive MulPow : (R1 → R1) → Prop
  | id : MulPow id
  | mul {f g} : MulPow f → MulPow g → MulPow fun x => R1.mul (f x) (g x)
  | pow {f g} : MulPow f → MulPow g → MulPow fun x => R1.pow (f x) (g x)
  | comp {f g} : MulPow f → MulPow g → MulPow (f ∘ g)
  | inv {f g} : MulPow f → Function.LeftInverse g f → Function.RightInverse g f → MulPow g

theorem PowInvFun.mulPow (f : PowInvFun) : MulPow f := by
  have h := (PowInvFun.exists_iff_literal f).mp ⟨f, rfl⟩
  generalize (f : R1 → R1) = h' at h
  induction h with
  | id => exact .id
  | pow _ _ hf hg => exact hf.pow hg
  | comp _ _ hf hg => exact hf.comp hg
  | inv _ hl hr hf => exact hf.inv hl hr

/-- In logarithmic coordinates the functions belong to the class `Tame`. -/
theorem MulPow.exists_tame {f : R1 → R1} (h : MulPow f) :
    ∃ φ, Tame φ ∧ ∀ x : R1, (f x : ℝ) = Real.exp (φ (Real.log x)) := by
  have pos : ∀ x : R1, (0 : ℝ) < x := fun x => zero_lt_one.trans x.2
  induction h with
  | id => exact ⟨_, .id, fun x => (Real.exp_log (pos x)).symm⟩
  | mul _ _ hf hg =>
    obtain ⟨φ, hφ, hf⟩ := hf
    obtain ⟨ψ, hψ, hg⟩ := hg
    refine ⟨_, hφ.add hψ, fun x => ?_⟩
    rw [Real.exp_add, ← hf, ← hg]
    rfl
  | @pow f g _ _ hf hg =>
    obtain ⟨φ, hφ, hf⟩ := hf
    obtain ⟨ψ, hψ, hg⟩ := hg
    refine ⟨_, hψ.pow hφ, fun x => ?_⟩
    change (f x : ℝ) ^ (g x : ℝ) = _
    rw [← hg, Real.rpow_def_of_pos (pos _), hf, Real.log_exp]
  | @comp f g _ _ hf hg =>
    obtain ⟨φ, hφ, hf⟩ := hf
    obtain ⟨ψ, hψ, hg⟩ := hg
    refine ⟨_, hφ.comp hψ, fun x => ?_⟩
    change (f (g x) : ℝ) = _
    rw [hf, hg, Real.log_exp]
  | @inv f g _ hl hr hf =>
    obtain ⟨φ, hφ, hf⟩ := hf
    let ψ : ℝ → ℝ := fun y =>
      if hy : 0 < y then Real.log (g ⟨Real.exp y, Real.one_lt_exp_iff.mpr hy⟩) else 0
    have hψ : ∀ y (hy : 0 < y), ψ y = Real.log (g ⟨Real.exp y, Real.one_lt_exp_iff.mpr hy⟩) :=
      fun y hy => dite_eq_left hy
    refine ⟨ψ, hφ.inv fun y hy => ⟨?_, ?_⟩, fun x => ?_⟩
    · rw [hψ y hy]
      exact Real.log_pos (g _).2
    · apply Real.exp_injective
      rw [hψ y hy, ← hf, hr]
    · have h1 : (⟨Real.exp (Real.log x), Real.one_lt_exp_iff.mpr (Real.log_pos x.2)⟩ : R1) = x :=
        Subtype.ext (Real.exp_log (pos x))
      rw [hψ _ (Real.log_pos x.2), h1, Real.exp_log (pos _)]

/-- Two different functions agree at only finitely many points. -/
theorem MulPow.eq_or_finite {f g : R1 → R1} (hf : MulPow f) (hg : MulPow g) :
    f = g ∨ {x | f x = g x}.Finite := by
  obtain ⟨φ, hφ, hf⟩ := hf.exists_tame
  obtain ⟨ψ, hψ, hg⟩ := hg.exists_tame
  rcases hφ.eq_or_finite hψ with h | h
  · left
    funext x
    exact Subtype.ext (by rw [hf, hg, h _ (Real.log_pos x.2)])
  · right
    have hinj : Function.Injective fun x : R1 => Real.log x := fun x y hxy =>
      Subtype.ext (Real.log_injOn_pos (zero_lt_one.trans x.2) (zero_lt_one.trans y.2) hxy)
    refine (h.preimage hinj.injOn).subset fun x hx => ⟨Real.log_pos x.2, Real.exp_injective ?_⟩
    rw [← hf, ← hg]
    exact congrArg _ hx

/-- **Conjecture 3** of *Arborescent Numbers* is true: every function other than the identity that is
generated on `ℝ_{>1}` by `x y`, `x ^ y`, composition and inversion has only finitely many fixed
points. -/
theorem conjecture3 {f : R1 → R1} (hf : MulPow f) (hne : f ≠ id) : {x | f x = x}.Finite :=
  (hf.eq_or_finite .id).resolve_left hne

/-- Two different functions in `P°_I` agree at only finitely many points. -/
theorem PowInvFun.finite_eq {f g : PowInvFun} (hne : f ≠ g) : {x | f x = g x}.Finite :=
  (f.mulPow.eq_or_finite g.mulPow).resolve_left fun h => hne (DFunLike.coe_injective h)

/-- **Conjecture 17** of *Arborescent Numbers* is true: every function of `P°_I` other than the identity
has only finitely many fixed points. -/
theorem conjecture17 {f : PowInvFun} (hne : f ≠ 1) : {x | f x = x}.Finite :=
  PowInvFun.finite_eq hne

/-! ### The order at infinity -/

/-- Definition 18: `f` is **ultimately smaller** than `g`. -/
def LtAtInfty (f g : R1 → R1) : Prop := ∃ x₀ : ℝ, ∀ x : R1, x₀ < x → f x < g x

/-- Of two different functions one is ultimately smaller than the other. -/
theorem MulPow.ltAtInfty_trichotomous {f g : R1 → R1} (hf : MulPow f) (hg : MulPow g) :
    LtAtInfty f g ∨ f = g ∨ LtAtInfty g f := by
  obtain ⟨φ, hφ, hf⟩ := hf.exists_tame
  obtain ⟨ψ, hψ, hg⟩ := hg.exists_tame
  rcases hφ.eq_or_finite hψ with h | h
  · right; left
    funext x
    exact Subtype.ext (by rw [hf, hg, h _ (Real.log_pos x.2)])
  · obtain ⟨M, hM⟩ := h.bddAbove
    let M' := max M 0
    have hcont : ∀ {φ}, Tame φ → ContinuousOn φ (Ioi M') := fun hφ y hy =>
      (hφ.good y ((le_max_right M 0).trans_lt hy)).2.1.continuousAt.continuousWithinAt
    have hne : ∀ y ∈ Ioi M', φ y ≠ ψ y := fun y hy h =>
      (hM ⟨(le_max_right M 0).trans_lt hy, h⟩).not_gt ((le_max_left M 0).trans_lt hy)
    have hlog : ∀ x : R1, Real.exp M' < x → Real.log x ∈ Ioi M' := fun x hx =>
      (Real.lt_log_iff_exp_lt (zero_lt_one.trans x.2)).mpr hx
    by_cases h1 : ∀ y ∈ Ioi M', φ y < ψ y
    · refine Or.inl ⟨Real.exp M', fun x hx => ?_⟩
      change (f x : ℝ) < g x
      rw [hf, hg]
      exact Real.exp_lt_exp.mpr (h1 _ (hlog x hx))
    · by_cases h2 : ∀ y ∈ Ioi M', ψ y < φ y
      · refine Or.inr (Or.inr ⟨Real.exp M', fun x hx => ?_⟩)
        change (g x : ℝ) < f x
        rw [hf, hg]
        exact Real.exp_lt_exp.mpr (h2 _ (hlog x hx))
      · push Not at h1 h2
        obtain ⟨a, ha, ha'⟩ := h1
        obtain ⟨b, hb, hb'⟩ := h2
        obtain ⟨y, hy, hy'⟩ := isPreconnected_Ioi.intermediate_value₂ hb ha (hcont hφ) (hcont hψ)
          hb' ha'
        exact absurd hy' (hne y hy)

/-- **Conjecture 15** of *Arborescent Numbers* is true: the comparison for large `x` is a linear order on
`P°_I`; it is a linear coppice order. -/
theorem conjecture15 : IsLinearCoppiceOrder fun f g : PowInvFun => LtAtInfty f g where
  irrefl f := by
    rintro ⟨x₀, h⟩
    exact lt_irrefl _ (h ⟨max x₀ 1 + 1, (le_max_right x₀ 1).trans_lt (lt_add_one _)⟩
      ((le_max_left x₀ 1).trans_lt (lt_add_one _)))
  trans f g k := by
    rintro ⟨x₀, h⟩ ⟨x₁, h'⟩
    exact ⟨max x₀ x₁, fun x hx => (h x ((le_max_left _ _).trans_lt hx)).trans
      (h' x ((le_max_right _ _).trans_lt hx))⟩
  add_left c f g := by
    rintro ⟨x₀, h⟩
    refine ⟨x₀, fun x hx => ?_⟩
    change (f x : ℝ) ^ (c x : ℝ) < (g x : ℝ) ^ (c x : ℝ)
    exact Real.rpow_lt_rpow (zero_lt_one.trans (f x).2).le (h x hx) (zero_lt_one.trans (c x).2)
  add_right c f g := by
    rintro ⟨x₀, h⟩
    refine ⟨x₀, fun x hx => ?_⟩
    change (c x : ℝ) ^ (f x : ℝ) < (c x : ℝ) ^ (g x : ℝ)
    exact Real.rpow_lt_rpow_of_exponent_lt (c x).2 (h x hx)
  mul_left c f g := by
    rintro ⟨x₀, h⟩
    exact ⟨x₀, fun x hx => c.1.strictMono (h x hx)⟩
  mul_right c f g := by
    rintro ⟨x₀, h⟩
    let z : R1 := ⟨max x₀ 1 + 1, (le_max_right x₀ 1).trans_lt (lt_add_one _)⟩
    refine ⟨c⁻¹ z, fun x hx => h (c x) ?_⟩
    have h1 : c (c⁻¹ z) < c x := c.1.strictMono hx
    rw [PowInvFun.apply_inv_self] at h1
    exact ((le_max_left x₀ 1).trans_lt (lt_add_one _)).trans h1
  trichotomous f g :=
    (f.mulPow.ltAtInfty_trichotomous g.mulPow).imp_right (Or.imp_left fun h => DFunLike.coe_injective h)

/-- The order of fractional trees by the values of their functions for large `x`. -/
def FracTree.LtAtInfty (r s : FracTree) : Prop :=
  Arborescent.LtAtInfty (toPowInvFun r) (toPowInvFun s)

theorem FracTree.isLinearCoppiceOrder_ltAtInfty : IsLinearCoppiceOrder FracTree.LtAtInfty :=
  conjecture15.comap toPowInvFun toPowInvFun_injective

/-- The order at infinity is not the order at `1`: the functions `x ^ (x ^ x)` and `x ^ (x ^ 2)` cross at
`x = 2`. -/
theorem FracTree.ltAtInfty_ne_ltAtOne : FracTree.LtAtInfty ≠ FracTree.LtAtOne := by
  intro heq
  have hval : ∀ x : R1, ((toPowInvFun (1 + (1 + 1)) x : R1) : ℝ) = (x : ℝ) ^ ((x : ℝ) ^ (2 : ℝ)) ∧
      ((toPowInvFun (1 + 1 + 1) x : R1) : ℝ) = (x : ℝ) ^ ((x : ℝ) ^ (x : ℝ)) := fun x => by
    refine ⟨?_, rfl⟩
    change ((x : ℝ) ^ (x : ℝ)) ^ (x : ℝ) = _
    rw [← Real.rpow_mul (zero_lt_one.trans x.2).le, Real.rpow_two, sq]
  have h1 : FracTree.LtAtInfty (1 + (1 + 1)) (1 + 1 + 1) := by
    refine ⟨2, fun x hx => ?_⟩
    change ((toPowInvFun (1 + (1 + 1)) x : R1) : ℝ) < (toPowInvFun (1 + 1 + 1) x : R1)
    rw [(hval x).1, (hval x).2]
    exact Real.rpow_lt_rpow_of_exponent_lt x.2 (Real.rpow_lt_rpow_of_exponent_lt x.2 hx)
  rw [heq] at h1
  obtain ⟨δ, hδ, h⟩ := h1
  have hx : (1 : ℝ) < 1 + min δ 1 / 2 := by linarith [lt_min hδ one_pos]
  have h2 := h ⟨1 + min δ 1 / 2, hx⟩ (by
    change 1 + min δ 1 / 2 < 1 + δ
    linarith [min_le_left δ 1])
  change ((toPowInvFun (1 + (1 + 1)) _ : R1) : ℝ) < (toPowInvFun (1 + 1 + 1) _ : R1) at h2
  rw [(hval _).1, (hval _).2] at h2
  refine lt_asymm h2 (Real.rpow_lt_rpow_of_exponent_lt hx (Real.rpow_lt_rpow_of_exponent_lt hx ?_))
  change 1 + min δ 1 / 2 < 2
  linarith [min_le_right δ 1]

end Arborescent
