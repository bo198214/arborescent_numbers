module

public import ArborescentNumbers.ExpPoly
public import ArborescentNumbers.FlowHit
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Khovanskii's theorem for exponential polynomials

A system of `n` exponential polynomials in `n` variables has only finitely many nondegenerate zeros,
with a bound that does not depend on the parameters (`khovanskii`).

The proof is by induction on the number of exponentials `exp (x i)`.  To remove `exp (x m)`, let `t` be
a new variable.  The zeros of the system correspond to the zeros of `G = t exp (-x m) - 1` on the
curve `F̃ = 0`, where `F̃` arises from `F` by the substitution of `t` for `exp (x m)`.  The minors of the
derivative of `F̃` give a vector field `ξ` tangent to the curve, and `ξ G = exp (-x m) h`, where `h` does
not contain `exp (x m)`.  By `exists_hit` the zeros of `G` are not more than the points of the curve with
`h = ± ε` or `|(x, t)|² = R`.  These are zeros of systems without `exp (x m)`; after a small change of
the constants they are nondegenerate by Sard's theorem, and the induction hypothesis applies.
-/

@[expose] public section

namespace Arborescent

open Set Filter Topology MeasureTheory Matrix

/-! ### Sard's theorem -/

section Sard

variable {ι : Type*} [Fintype ι]

/-- The set of the values of `Φ` at degenerate points has measure zero. -/
theorem measure_critical_values {Φ : (ι → ℝ) → ι → ℝ} (hΦ : Differentiable ℝ Φ) :
    volume (Φ '' {x | ¬ NondegAt Φ x}) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun x => fderiv ℝ Φ x) (fun x _ => (hΦ x).hasFDerivAt.hasFDerivWithinAt) fun x hx => ?_
  by_contra hdet
  refine hx fun v hv => ?_
  let e := LinearMap.equivOfDetNeZero (fderiv ℝ Φ x : (ι → ℝ) →ₗ[ℝ] ι → ℝ) hdet
  exact e.injective (hv.trans (map_zero e).symm)

end Sard

theorem fderiv_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    fderiv ℝ f x v = ∑ j, fderiv ℝ f x (Pi.single j 1) * v j := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- The nondegeneracy of a system in terms of its components. -/
theorem nondegAt_iff {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] {Φ : (ι → ℝ) → κ → ℝ}
    {x : ι → ℝ} (hΦ : ∀ i, DifferentiableAt ℝ (fun x => Φ x i) x) :
    NondegAt Φ x ↔ ∀ v, (∀ i, fderiv ℝ (fun x => Φ x i) x v = 0) → v = 0 := by
  have h : ∀ v i, fderiv ℝ Φ x v i = fderiv ℝ (fun x => Φ x i) x v := fun v i => by
    have := (hasFDerivAt_pi'.mpr fun i => (hΦ i).hasFDerivAt.congr_fderiv
      (g' := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.pi fun i =>
        fderiv ℝ (fun x => Φ x i) x)) (by ext; rfl)).fderiv
    rw [this]; rfl
  constructor
  · exact fun hx v hv => hx v (funext fun i => by rw [h, hv]; rfl)
  · exact fun hx v hv => hx v fun i => by rw [← h, hv]; rfl

/-- The number of nondegenerate zeros of every system with exponentials `exp (x i)`, `i ∈ S`, is
bounded independently of the parameters. -/
def BoundedZeros {ι : Type} [Fintype ι] (S : Set ι) : Prop :=
  ∀ (κ : Type) (F : ι → (ι → ℝ) → κ → ℝ), (∀ i, ExpPoly S (F i)) → ∃ N : ℕ, ∀ c, ∀ Z : Finset (ι → ℝ),
    (∀ z ∈ Z, (∀ i, F i z c = 0) ∧ NondegAt (fun x i => F i x c) z) → Z.card ≤ N

theorem boundedZeros_empty {ι : Type} [Fintype ι] : BoundedZeros (∅ : Set ι) := by
  intro κ F hF
  choose d hd using fun i => (hF i).exists_polynomial rfl
  refine ⟨polyBound (Fintype.card ι) (Finset.univ.sup d), fun c Z hZ => ?_⟩
  choose P hP hP' using fun i => hd i c
  have h1 : (fun (x : ι → ℝ) i => MvPolynomial.eval x (P i)) = fun x i => F i x c := by
    ext x i; exact hP' i x
  refine card_le_of_polynomial P (fun i j => (hP i j).trans (Finset.le_sup (Finset.mem_univ i))) Z
    fun z hz => ?_
  rw [h1]
  exact ⟨funext (hZ z hz).1, (hZ z hz).2⟩

section Step

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix whose rows are the gradients of the `F i` and the form `dt - t dx_m`. -/
def stepMatrix (m : ι) (D : ι → Option ι → (Option ι → ℝ) → κ → ℝ) (x : Option ι → ℝ) (c : κ) :
    Matrix (Option ι) (Option ι) ℝ := fun o j =>
  o.elim (if j = none then 1 else if j = some m then -x none else 0) fun i => D i j x c

variable (m : ι) {S' : Set (Option ι)} {F : ι → (Option ι → ℝ) → κ → ℝ}
  {D : ι → Option ι → (Option ι → ℝ) → κ → ℝ}

omit [Fintype ι] in
theorem expPoly_stepMatrix (hD : ∀ i j, ExpPoly S' (D i j)) (o j : Option ι) :
    ExpPoly S' fun x c => stepMatrix m D x c o j := by
  cases o with
  | some i => exact hD i j
  | none =>
    simp only [stepMatrix, Option.elim_none]
    split_ifs
    · exact .const 1
    · exact (ExpPoly.coord none).neg
    · exact .const 0

omit [Fintype ι] in
theorem stepMatrix_none [Fintype ι] (x : Option ι → ℝ) (c : κ) (v : Option ι → ℝ) :
    ∑ j, stepMatrix m D x c none j * v j = v none - x none * v (some m) := by
  rw [Fintype.sum_option]
  simp [stepMatrix, sub_eq_add_neg]

/-- The function `G = t exp (-x m) - 1`. -/
noncomputable def stepG (x : Option ι → ℝ) : ℝ := x none * Real.exp (-x (some m)) - 1

omit [DecidableEq ι] in
theorem hasFDerivAt_stepG (x : Option ι → ℝ) : ∃ f' : (Option ι → ℝ) →L[ℝ] ℝ,
    HasFDerivAt (stepG m) f' x ∧
    ∀ v, f' v = Real.exp (-x (some m)) * (v none - x none * v (some m)) := by
  have hproj : ∀ i : Option ι, HasFDerivAt (fun x : Option ι → ℝ => x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) i) x := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) i).hasFDerivAt
  refine ⟨_, ((hproj none).mul (hproj (some m)).neg.exp).sub_const 1, fun v => ?_⟩
  change x none * (Real.exp (-x (some m)) * -v (some m)) + Real.exp (-x (some m)) * v none = _
  ring

omit [DecidableEq ι] in
theorem differentiable_stepG : Differentiable ℝ (stepG m) := fun x =>
  let ⟨_, h, _⟩ := hasFDerivAt_stepG m x
  h.differentiableAt

omit [DecidableEq ι] in
theorem fderiv_stepG (x v : Option ι → ℝ) :
    fderiv ℝ (stepG m) x v = Real.exp (-x (some m)) * (v none - x none * v (some m)) := by
  obtain ⟨f', h, h'⟩ := hasFDerivAt_stepG m x
  rw [h.fderiv, h']

/-- The vector field `ξ`. -/
noncomputable def stepField (D : ι → Option ι → (Option ι → ℝ) → κ → ℝ) (c : κ) (x : Option ι → ℝ) :
    Option ι → ℝ := fun j => (stepMatrix m D x c).adjugate j none

theorem stepMatrix_mul_field (x : Option ι → ℝ) (c : κ) (o : Option ι) :
    ∑ j, stepMatrix m D x c o j * stepField m D c x j =
      if o = none then (stepMatrix m D x c).det else 0 := by
  have h := congrFun (congrFun (Matrix.mul_adjugate (stepMatrix m D x c)) o) none
  rw [Matrix.mul_apply] at h
  simpa [Matrix.one_apply, stepField] using h

theorem fderiv_stepG_field (x : Option ι → ℝ) (c : κ) :
    fderiv ℝ (stepG m) x (stepField m D c x) =
      Real.exp (-x (some m)) * (stepMatrix m D x c).det := by
  rw [fderiv_stepG, ← stepMatrix_none m (D := D) x c, stepMatrix_mul_field]
  simp

/-- The matrix is invertible if and only if `(F, G)` is nondegenerate. -/
theorem stepMatrix_det_ne_zero_iff (hDF : ∀ i j x c, fderiv ℝ (fun x => F i x c) x (Pi.single j 1) =
    D i j x c) (x : Option ι → ℝ) (c : κ) : (stepMatrix m D x c).det ≠ 0 ↔
      ∀ v, (∀ i, fderiv ℝ (fun x => F i x c) x v = 0) → v none = x none * v (some m) → v = 0 := by
  have h1 : ∀ v, stepMatrix m D x c *ᵥ v = 0 ↔
      (∀ i, fderiv ℝ (fun x => F i x c) x v = 0) ∧ v none = x none * v (some m) := by
    intro v
    rw [funext_iff, Option.forall]
    change (∑ j, stepMatrix m D x c none j * v j = 0) ∧
      (∀ i, ∑ j, stepMatrix m D x c (some i) j * v j = 0) ↔ _
    rw [stepMatrix_none, sub_eq_zero, and_comm]
    refine and_congr_left fun _ => forall_congr' fun i => ?_
    rw [fderiv_eq_sum]
    simp only [hDF]
    rfl
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  push Not
  constructor
  · intro h v hv hv'
    by_contra hv0
    exact h v hv0 ((h1 v).mpr ⟨hv, hv'⟩)
  · intro h v hv0 hv
    exact hv0 (h v ((h1 v).mp hv).1 ((h1 v).mp hv).2)

/-- The point `(x, exp (x m))`. -/
noncomputable def stepPoint (x : ι → ℝ) : Option ι → ℝ := ExpPoly.ext x (Real.exp (x m))

omit [DecidableEq ι] in
theorem hasFDerivAt_stepPoint (x : ι → ℝ) : ∃ f' : (ι → ℝ) →L[ℝ] (Option ι → ℝ),
    HasFDerivAt (stepPoint m) f' x ∧ ∀ v, f' v = ExpPoly.ext v (Real.exp (x m) * v m) := by
  have hproj : ∀ i : ι, HasFDerivAt (fun x : ι → ℝ => x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) x := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt
  let f' : Option ι → (ι → ℝ) →L[ℝ] ℝ := fun o =>
    o.elim (Real.exp (x m) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) m)
      fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
  refine ⟨ContinuousLinearMap.pi f', hasFDerivAt_pi.mpr fun o => ?_, fun v => ?_⟩
  · cases o with
    | none => exact (hproj m).exp
    | some i => exact hproj i
  · ext o
    cases o <;> rfl

omit [DecidableEq ι] in
omit [Fintype ι] in
theorem stepG_stepPoint (x : ι → ℝ) : stepG m (stepPoint m x) = 0 := by
  change Real.exp (x m) * Real.exp (-x m) - 1 = 0
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, sub_self]

/-- At a nondegenerate zero of the original system the matrix is invertible. -/
theorem stepMatrix_det_ne_zero (hF : ∀ i, ExpPoly S' (F i))
    (hDF : ∀ i j x c, fderiv ℝ (fun x => F i x c) x (Pi.single j 1) = D i j x c) {x : ι → ℝ} {c : κ}
    (h : NondegAt (fun x i => F i (stepPoint m x) c) x) :
    (stepMatrix m D (stepPoint m x) c).det ≠ 0 := by
  rw [stepMatrix_det_ne_zero_iff m hDF]
  intro v hv hv'
  obtain ⟨f', hf', hf''⟩ := hasFDerivAt_stepPoint m x
  have hcomp : ∀ i, HasFDerivAt (fun x => F i (stepPoint m x) c)
      ((fderiv ℝ (fun x => F i x c) (stepPoint m x)).comp f') x := fun i =>
    ((hF i).differentiable c _).hasFDerivAt.comp x hf'
  have h1 : f' (fun i => v (some i)) = v := by
    rw [hf'']
    ext o
    cases o with
    | none => exact hv'.symm
    | some i => rfl
  have h2 : (fun i => v (some i)) = 0 := by
    refine (nondegAt_iff fun i => (hcomp i).differentiableAt).mp h _ fun i => ?_
    rw [(hcomp i).fderiv, ContinuousLinearMap.comp_apply, h1, hv i]
  rw [← h1, h2, map_zero]

/-- The function `|x|²`. -/
def sqNorm {α : Type*} [Fintype α] (x : α → ℝ) : ℝ := ∑ i, x i * x i

theorem isCompact_sqNorm {α : Type*} [Fintype α] (R : ℝ) :
    IsCompact {x : α → ℝ | sqNorm x ≤ R} := by
  have hc : Continuous (sqNorm : (α → ℝ) → ℝ) := by unfold sqNorm; fun_prop
  refine (isCompact_closedBall (0 : α → ℝ) (R + 1)).of_isClosed_subset
    (isClosed_le hc continuous_const) fun x hx => ?_
  have hx : ∑ i, x i * x i ≤ R := hx
  have h0 : 0 ≤ ∑ i, x i * x i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  have h1 := Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- A generic small point: outside two null sets, close to `0`, and with positive last coordinate. -/
theorem exists_generic {W : Set (Option ι → ℝ)} (hW : W ∈ 𝓝 0) {δ : ℝ} (hδ : 0 < δ)
    {B : Set (Option ι → ℝ)} (hB : volume B = 0) : ∃ y ∈ W, 0 < y none ∧ y none < δ ∧ y ∉ B := by
  obtain ⟨V, hVW, hV, h0⟩ := mem_nhds_iff.mp hW
  let O := V ∩ {y : Option ι → ℝ | 0 < y none ∧ y none < δ}
  have hO : IsOpen O := hV.inter ((isOpen_lt continuous_const (continuous_apply _)).inter
    (isOpen_lt (continuous_apply _) continuous_const))
  have hne : O.Nonempty := by
    have hline : Tendsto (fun t : ℝ => (Pi.single none t : Option ι → ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun t : ℝ => (Pi.single none t : Option ι → ℝ) := by
        refine continuous_pi fun o => ?_
        simp only [Pi.single_apply]
        split_ifs <;> fun_prop
      have h2 := h1.tendsto 0
      rw [Pi.single_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0, htδ⟩ := ((hline.eventually (hV.mem_nhds h0)).and
      (Ioo_mem_nhdsGT hδ)).exists
    exact ⟨_, ht, by simpa using ht0, by simpa using htδ⟩
  have h1 : volume (O \ B) ≠ 0 := by
    rw [measure_sdiff_null hB]
    exact (hO.measure_pos volume hne).ne'
  obtain ⟨y, hy, hyB⟩ := nonempty_of_measure_ne_zero h1
  exact ⟨y, hVW hy.1, hy.2.1, hy.2.2, hyB⟩

/-- The bound for the zeros at which `h` has a given sign `σ`. -/
theorem bounded_half (IH : BoundedZeros S') (hF : ∀ i, ExpPoly S' (F i))
    (hD : ∀ i j, ExpPoly S' (D i j))
    (hDF : ∀ i j x c, fderiv ℝ (fun x => F i x c) x (Pi.single j 1) = D i j x c)
    {σ : ℝ} : ∃ N : ℕ, ∀ c, ∀ Z : Finset (ι → ℝ),
      (∀ z ∈ Z, (∀ i, F i (stepPoint m z) c = 0) ∧ NondegAt (fun x i => F i (stepPoint m x) c) z ∧
        0 < σ * (stepMatrix m D (stepPoint m z) c).det) → Z.card ≤ N := by
  classical
  have hdet : ExpPoly S' fun x c => (stepMatrix m D x c).det := .det (expPoly_stepMatrix m hD)
  -- the two systems to which the induction hypothesis is applied
  let κ' := κ × (Option ι → ℝ) × ℝ
  let F₁ : Option ι → (Option ι → ℝ) → κ' → ℝ := fun o x c =>
    o.elim (σ * (stepMatrix m D x c.1).det - c.2.1 none) fun i => F i x c.1 - c.2.1 (some i)
  let F₂ : Option ι → (Option ι → ℝ) → κ' → ℝ := fun o x c =>
    o.elim (sqNorm x - c.2.2 - c.2.1 none) fun i => F i x c.1 - c.2.1 (some i)
  have hF' : ∀ i, ExpPoly S' fun x (c : κ') => F i x c.1 - c.2.1 (some i) := fun i =>
    ((hF i).reindex id (fun _ h => h) (fun c : κ' => c.1)).sub (ExpPoly.param fun c : κ' => c.2.1 (some i))
  have hF₁ : ∀ o, ExpPoly S' (F₁ o) := by
    intro o
    cases o with
    | some i => exact hF' i
    | none =>
      exact ((ExpPoly.const σ).mul (hdet.reindex id (fun _ h => h) (fun c : κ' => c.1))).sub
        (ExpPoly.param fun c : κ' => c.2.1 none)
  have hF₂ : ∀ o, ExpPoly S' (F₂ o) := by
    intro o
    cases o with
    | some i => exact hF' i
    | none =>
      exact ((ExpPoly.sum Finset.univ fun i => (ExpPoly.coord i).mul (ExpPoly.coord i)).sub
        (ExpPoly.param fun c : κ' => c.2.2)).sub (ExpPoly.param fun c : κ' => c.2.1 none)
  obtain ⟨N₁, hN₁⟩ := IH κ' F₁ hF₁
  obtain ⟨N₂, hN₂⟩ := IH κ' F₂ hF₂
  refine ⟨N₁ + N₂, fun c Z hZ => ?_⟩
  rcases Z.eq_empty_or_nonempty with rfl | hZne
  · simp
  let h : (Option ι → ℝ) → ℝ := fun x => σ * (stepMatrix m D x c).det
  have hh : Continuous h := continuous_const.mul (hdet.contDiff c (n := 1)).continuous
  have hρ : Continuous (sqNorm : (Option ι → ℝ) → ℝ) := by unfold sqNorm; fun_prop
  -- the map `(F, G)` is open at the zeros
  let Ψ : (Option ι → ℝ) → Option ι → ℝ := fun x o => o.elim (stepG m x) fun i => F i x c
  have hΨd : ∀ x o, DifferentiableAt ℝ (fun x => Ψ x o) x := fun x o => by
    cases o with
    | none => exact differentiable_stepG m x
    | some i => exact (hF i).differentiable c x
  have hΨc : ContDiff ℝ 1 Ψ := contDiff_pi.mpr fun o => by
    cases o with
    | none =>
      have h1 : ∀ i : Option ι, ContDiff ℝ 1 fun x : Option ι → ℝ => x i := fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) i).contDiff
      exact ((h1 none).mul (Real.contDiff_exp.comp (h1 (some m)).neg)).sub contDiff_const
    | some i => exact (hF i).contDiff c
  have hΨ0 : ∀ z ∈ Z, Ψ (stepPoint m z) = 0 := fun z hz => funext fun o => by
    cases o with
    | none => exact stepG_stepPoint m z
    | some i => exact (hZ z hz).1 i
  have hΨn : ∀ z ∈ Z, map Ψ (𝓝 (stepPoint m z)) = 𝓝 0 := fun z hz => by
    have h1 : NondegAt Ψ (stepPoint m z) := by
      rw [nondegAt_iff (hΨd _)]
      intro v hv
      refine (stepMatrix_det_ne_zero_iff m hDF _ c).mp (stepMatrix_det_ne_zero m hF hDF (hZ z hz).2.1)
        v (fun i => hv (some i)) ?_
      have h2 := hv none
      change fderiv ℝ (stepG m) _ v = 0 at h2
      rw [fderiv_stepG] at h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (Real.exp_pos _).ne')
    obtain ⟨e, he⟩ := h1.exists_equiv hΨc.contDiffAt
    rw [he.map_nhds_eq_of_equiv, hΨ0 z hz]
  -- disjoint neighbourhoods of the zeros
  have hinj : Function.Injective (stepPoint m) := fun x y hxy =>
    funext fun i => congrFun hxy (some i)
  obtain ⟨V, hV, hVdis⟩ := (Z.image (stepPoint m)).finite_toSet.t2_separation
  obtain ⟨z₁, hz₁, hδ⟩ := Z.exists_min_image (fun z => h (stepPoint m z)) hZne
  obtain ⟨z₂, hz₂, hR⟩ := Z.exists_max_image (fun z => sqNorm (stepPoint m z)) hZne
  set δ := h (stepPoint m z₁) / 2 with hδdef
  have hδ0 : 0 < δ := half_pos (hZ z₁ hz₁).2.2
  set R₀ := sqNorm (stepPoint m z₂) + 1 with hR₀
  let V' : (ι → ℝ) → Set (Option ι → ℝ) := fun z =>
    V (stepPoint m z) ∩ {x | δ < h x ∧ sqNorm x < R₀}
  have hV' : ∀ z ∈ Z, V' z ∈ 𝓝 (stepPoint m z) := fun z hz => by
    refine inter_mem ((hV _).2.mem_nhds (hV _).1) ?_
    have h1 : δ < h (stepPoint m z) := by
      have := hδ z hz
      have h0 : 0 < h (stepPoint m z₁) := (hZ z₁ hz₁).2.2
      simp only [hδdef]
      linarith
    have h2 : sqNorm (stepPoint m z) < R₀ := by
      have := hR z hz
      simp only [hR₀]
      linarith
    exact ((isOpen_lt continuous_const hh).inter (isOpen_lt hρ continuous_const)).mem_nhds ⟨h1, h2⟩
  -- the generic perturbation
  let J : (Option ι → ℝ) → Option ι → ℝ := fun y o => o.elim 0 fun i => y (some i)
  have hJ : Continuous J := continuous_pi fun o => by
    cases o with
    | none => exact continuous_const
    | some i => exact continuous_apply _
  have hW : J ⁻¹' (⋂ z ∈ Z, Ψ '' V' z) ∈ 𝓝 0 := by
    refine hJ.continuousAt.preimage_mem_nhds ?_
    have hJ0 : J 0 = 0 := funext fun o => by cases o <;> rfl
    rw [hJ0, Finset.iInter_mem_sets]
    intro z hz
    rw [← hΨn z hz]
    exact image_mem_map (hV' z hz)
  let Φ₁ : (Option ι → ℝ) → Option ι → ℝ := fun x o => o.elim (h x) fun i => F i x c
  let Φ₂ : (Option ι → ℝ) → Option ι → ℝ := fun x o => o.elim (sqNorm x - R₀) fun i => F i x c
  have hsq : Differentiable ℝ (sqNorm : (Option ι → ℝ) → ℝ) := by unfold sqNorm; fun_prop
  have hΦ₁ : Differentiable ℝ Φ₁ := differentiable_pi.mpr fun o => by
    cases o with
    | none => exact (hdet.differentiable c).const_mul σ
    | some i => exact (hF i).differentiable c
  have hΦ₂ : Differentiable ℝ Φ₂ := differentiable_pi.mpr fun o => by
    cases o with
    | none => exact hsq.sub_const R₀
    | some i => exact (hF i).differentiable c
  obtain ⟨y, hyW, hy0, hyδ, hyB⟩ := exists_generic hW hδ0
    (measure_union_null (measure_critical_values hΦ₁) (measure_critical_values hΦ₂))
  rw [mem_union, not_or] at hyB
  -- the perturbed zeros
  have hex : ∀ z, ∃ x, z ∈ Z → x ∈ V' z ∧ Ψ x = J y := fun z => by
    by_cases hz : z ∈ Z
    · obtain ⟨x, hx, hx'⟩ := mem_iInter₂.mp hyW z hz
      exact ⟨x, fun _ => ⟨hx, hx'⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose X hX using hex
  have hfield : ContDiff ℝ 1 fun x => σ • stepField m D c x := contDiff_pi.mpr fun j =>
    contDiff_const.mul ((ExpPoly.adjugate (expPoly_stepMatrix m hD) j none).contDiff c (n := 1))
  -- follow the orbits
  obtain ⟨Q, hQinj, hQ⟩ := exists_hit (ξ := fun x => σ • stepField m D c x) (G := stepG m) (h := h)
    (w := fun x => Real.exp (-x (some m))) (ρ := sqNorm) (R := R₀ + y none) (ε := y none)
    hfield
    (differentiable_stepG m) hh (by fun_prop) (fun x => Real.exp_pos _) hρ (isCompact_sqNorm _)
    (fun x => by rw [map_smul, fderiv_stepG_field, smul_eq_mul]; ring) hy0
  have hXmem : ∀ z ∈ Z, X z ∈ {p | stepG m p = 0 ∧ y none < h p ∧ sqNorm p < R₀ + y none} :=
    fun z hz => ⟨congrFun (hX z hz).2 none, hyδ.trans (hX z hz).1.2.1,
      (hX z hz).1.2.2.trans (by linarith)⟩
  have hXinj : InjOn X Z := fun z hz w hw hzw => by
    by_contra hne
    have h1 := hVdis (Finset.mem_coe.mpr (Finset.mem_image_of_mem (stepPoint m) hz))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem (stepPoint m) hw)) fun h => hne (hinj h)
    exact Set.disjoint_left.mp h1 (hX z hz).1.1 (hzw ▸ (hX w hw).1.1)
  let T := Z.image fun z => Q (X z)
  have hTcard : T.card = Z.card := Finset.card_image_of_injOn fun z hz w hw hzw =>
    hXinj hz hw (hQinj (hXmem z hz) (hXmem w hw) hzw)
  have hTF : ∀ q ∈ T, (∀ i, F i q c = y (some i)) ∧ (h q = y none ∨ sqNorm q = R₀ + y none) := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨h1, h2⟩ := hQ (X z) (hXmem z hz)
    refine ⟨fun i => ?_, h2⟩
    rw [h1 (fun x => F i x c) ((hF i).differentiable c) fun x => ?_]
    · exact congrFun (hX z hz).2 (some i)
    · rw [map_smul, fderiv_eq_sum]
      simp only [hDF]
      have h3 := stepMatrix_mul_field m (D := D) x c (some i)
      change ∑ j, D i j x c * stepField m D c x j = _ at h3
      rw [h3]
      simp
  -- the two parts of the hitting points
  have hT₁ : (T.filter fun q => h q = y none).card ≤ N₁ := by
    refine hN₁ (c, y, R₀) _ fun q hq => ?_
    obtain ⟨hq, hq'⟩ := Finset.mem_filter.mp hq
    refine ⟨fun o => ?_, ?_⟩
    · cases o with
      | none => exact sub_eq_zero.mpr hq'
      | some i => exact sub_eq_zero.mpr ((hTF q hq).1 i)
    · have h1 : NondegAt Φ₁ q := by
        by_contra hn
        refine hyB.1 ⟨q, hn, funext fun o => ?_⟩
        cases o with
        | none => exact hq'
        | some i => exact (hTF q hq).1 i
      have h2 : (fun x o => F₁ o x (c, y, R₀)) = fun x => Φ₁ x - y := by
        ext x o; cases o <;> rfl
      rw [h2]
      intro v hv
      rw [fderiv_sub_const] at hv
      exact h1 v hv
  have hT₂ : (T.filter fun q => ¬ h q = y none).card ≤ N₂ := by
    refine hN₂ (c, y, R₀) _ fun q hq => ?_
    obtain ⟨hq, hq'⟩ := Finset.mem_filter.mp hq
    have hq'' := (hTF q hq).2.resolve_left hq'
    refine ⟨fun o => ?_, ?_⟩
    · cases o with
      | none => change sqNorm q - R₀ - y none = 0; rw [hq'']; ring
      | some i => exact sub_eq_zero.mpr ((hTF q hq).1 i)
    · have h1 : NondegAt Φ₂ q := by
        by_contra hn
        refine hyB.2 ⟨q, hn, funext fun o => ?_⟩
        cases o with
        | none => change sqNorm q - R₀ = y none; rw [hq'']; ring
        | some i => exact (hTF q hq).1 i
      have h2 : (fun x o => F₂ o x (c, y, R₀)) = fun x => Φ₂ x - y := by
        ext x o; cases o <;> rfl
      rw [h2]
      intro v hv
      rw [fderiv_sub_const] at hv
      exact h1 v hv
  calc Z.card = T.card := hTcard.symm
    _ = _ := (Finset.card_filter_add_card_filter_not fun q => h q = y none).symm
    _ ≤ N₁ + N₂ := add_le_add hT₁ hT₂

end Step

/-- The induction step: removing the exponential `exp (x m)`. -/
theorem boundedZeros_step {ι : Type} [Fintype ι] [DecidableEq ι] {S : Set ι} (m : ι)
    (IH : BoundedZeros (some '' (S \ {m}))) : BoundedZeros S := by
  classical
  intro κ F hF
  choose F' hF' hFF' using fun i => (hF i).exists_lift m
  choose D hD hDF using fun i j => (hF' i).exists_partial j
  obtain ⟨N₁, hN₁⟩ := bounded_half m IH hF' hD hDF (σ := 1)
  obtain ⟨N₂, hN₂⟩ := bounded_half m IH hF' hD hDF (σ := -1)
  refine ⟨N₁ + N₂, fun c Z hZ => ?_⟩
  have h1 : ∀ i x, F' i (stepPoint m x) c = F i x c := fun i x => hFF' i x c
  have h2 : ∀ z ∈ Z, (∀ i, F' i (stepPoint m z) c = 0) ∧
      NondegAt (fun x i => F' i (stepPoint m x) c) z := fun z hz => by
    simp only [h1]
    exact hZ z hz
  rw [← Finset.card_filter_add_card_filter_not
    fun z => 0 < (stepMatrix m D (stepPoint m z) c).det]
  refine add_le_add (hN₁ c _ fun z hz => ?_) (hN₂ c _ fun z hz => ?_)
  · obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
    exact ⟨(h2 z hz).1, (h2 z hz).2, by rwa [one_mul]⟩
  · obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
    have h3 := stepMatrix_det_ne_zero m hF' hDF (h2 z hz).2
    refine ⟨(h2 z hz).1, (h2 z hz).2, ?_⟩
    have := lt_of_le_of_ne (not_lt.mp hz') h3
    linarith

/-- **Khovanskii's theorem** for exponential polynomials.  Consider a system of `n` equations
`F i x c = 0` in `n` unknowns `x i`, where the `F i` are polynomials in the `x i` and `exp (x i)` whose
coefficients are arbitrary functions of `c`.  There is a number `N` such that for every `c` the system
has at most `N` nondegenerate zeros. -/
theorem khovanskii {ι : Type} [Fintype ι] (S : Set ι) : BoundedZeros S := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, S.ncard = n := ⟨_, rfl⟩
  induction n generalizing ι with
  | zero =>
    rw [(Set.ncard_eq_zero S.toFinite).mp hn]
    exact boundedZeros_empty
  | succ n ih =>
    obtain ⟨m, hm⟩ := (Set.ncard_pos S.toFinite).mp (by rw [hn]; exact Nat.succ_pos n)
    refine boundedZeros_step m (ih _ ?_)
    rw [Set.ncard_image_of_injective _ (Option.some_injective ι), Set.ncard_sdiff_singleton_of_mem hm,
      hn, Nat.succ_sub_one]

end Arborescent
