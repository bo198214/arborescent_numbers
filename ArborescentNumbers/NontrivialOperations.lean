module

public import ArborescentNumbers.PowerLimit
public import ArborescentNumbers.ThirdOperation

/-!
# A completion of `F` with nontrivial higher operations

`F` carries the topology in which trees converge if their sizes and all values of their functions on
`ℝ_{>1}` converge.  Its completion `EvalCompletion` is the closure of `F` in the product of `ℝ₊` and
the coppice of the increasing bijections of `ℝ_{>1}`.

By `FracTree.mem_evalClosure` it contains the elements `x_r = (r, u ↦ u ^ r)`, `r > 1`.  With
`Hᵢ = {x_r | r > 1}` for `i ≥ 3` and

* `a ↑₃ x_r = x_s` for `s = r ^ |a|`,
* `a ↑ᵢ x_r = x_s` for `s = a(r)` and `i ≥ 4`,

it is a topological hypercoppice.  All operations are nontrivial, in contrast to the completion
`SlopeSeries ℝ` (`higher_operations_trivial`).
-/

@[expose] public section

namespace Arborescent

open Filter Topology Set

/-- The completion of `F` by the size and the values of the functions. -/
abbrev EvalCompletion : Type := FracTree.evalClosure

namespace EvalCompletion

noncomputable instance : Add EvalCompletion where
  add a b := ⟨a.1 + b.1, FracTree.add_mem_evalClosure a.2 b.2⟩

@[simp] theorem coe_add (a b : EvalCompletion) : ((a + b : EvalCompletion) : RPos × Ciu) = a + b :=
  rfl

noncomputable instance : LcCoppice EvalCompletion where
  right_distrib a b c := Subtype.ext (add_mul (a : RPos × Ciu) b c)
  add_left_comm a b c := Subtype.ext (LcCoppice.add_left_comm (a : RPos × Ciu) b c)

instance : IsTopologicalCoppice EvalCompletion where
  continuous_add := ((continuous_subtypeVal.comp continuous_fst).add
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

/-- The size. -/
noncomputable def size : EvalCompletion →ᶜ RPos where
  toFun a := a.1.1
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_inv' _ := rfl

theorem continuous_size : Continuous size := continuous_fst.comp continuous_subtypeVal

/-- The function on `ℝ_{>1}`. -/
noncomputable def eval : EvalCompletion →ᶜ Ciu where
  toFun a := a.1.2
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_inv' _ := rfl

theorem continuous_eval : Continuous eval := continuous_snd.comp continuous_subtypeVal

/-- The embedding of `F`. -/
noncomputable def ofTree : FracTree →ᶜ EvalCompletion where
  toFun t := ⟨FracTree.toEval t, FracTree.toEval_mem t⟩
  map_one' := Subtype.ext FracTree.toEval.map_one
  map_add' _ _ := Subtype.ext (FracTree.toEval.map_add _ _)
  map_mul' _ _ := Subtype.ext (FracTree.toEval.map_mul _ _)
  map_inv' _ := Subtype.ext (FracTree.toEval.map_inv _)

theorem ofTree_injective : Function.Injective ofTree := fun _ _ h =>
  FracTree.toEval_injective (congrArg Subtype.val h)

theorem denseRange_ofTree : DenseRange ofTree := by
  intro x
  rw [closure_subtype]
  have h : Subtype.val '' range ofTree = range FracTree.toEval := by
    rw [← range_comp]; rfl
  rw [h]
  exact x.2

theorem completeSpace_bilateral :
    @CompleteSpace EvalCompletion (bilateralUniformSpace EvalCompletion) :=
  completeSpace_of_isClosedEmbedding (MonoidHom.mk' size size.map_mul)
    (MonoidHom.mk' eval eval.map_mul) FracTree.isClosed_evalClosure.isClosedEmbedding_subtypeVal
    RPos.completeSpace_bilateral Ciu.completeSpace_bilateral

/-! ### The elements `x_r` -/

/-- A number `r > 1` as an element of `ℝ₊`. -/
def pos (r : R1) : RPos := ⟨r, zero_lt_one.trans r.2⟩

/-- The element `x_r = (r, u ↦ u ^ r)`. -/
noncomputable def pt (r : R1) : EvalCompletion :=
  ⟨(pos r, Ciu.power (pos r)), FracTree.mem_evalClosure (r := pos r) r.2 _⟩

theorem coe_size_pt (r : R1) : (size (pt r) : ℝ) = r := rfl

theorem eval_pt (r u : R1) : eval (pt r) u = R1.pow u r := rfl

theorem pt_injective : Function.Injective pt := fun r s h =>
  Subtype.ext (by rw [← coe_size_pt, h, coe_size_pt])

theorem continuous_pt : Continuous pt := by
  have h : Continuous pos := continuous_subtypeVal.subtype_mk _
  exact (h.prodMk (Ciu.continuous_power.comp h)).subtype_mk _

/-- The number `r` of `x_r`, with a dummy value for other elements. -/
noncomputable def num (x : EvalCompletion) : R1 :=
  if h : 1 < (size x : ℝ) then ⟨size x, h⟩ else ⟨2, one_lt_two⟩

@[simp] theorem num_pt (r : R1) : num (pt r) = r := by
  rw [num, dite_eq_left (show 1 < (size (pt r) : ℝ) from r.2)]; rfl

theorem continuousOn_num : ContinuousOn num (range pt) := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  refine (continuous_subtypeVal.comp continuous_size).continuousOn.congr ?_
  rintro _ ⟨r, rfl⟩
  rw [Function.comp_apply, num_pt]; rfl

/-- The number `r ^ |a|`. -/
noncomputable def third (a : EvalCompletion) (r : R1) : R1 := Ciu.power (size a) r

theorem coe_third (a : EvalCompletion) (r : R1) : (third a r : ℝ) = (r : ℝ) ^ (size a : ℝ) := rfl

/-! ### The operations -/

/-- **The hypercoppice**: `Hᵢ = {x_r | r > 1}` for `i ≥ 3`, `a ↑₃ x_r = x_{r ^ |a|}` and
`a ↑ᵢ x_r = x_{a(r)}` for `i ≥ 4`. -/
noncomputable def operations : OperationsCoppice ⊤ EvalCompletion where
  sort i := if i ≤ 2 then Set.univ else range pt
  op i a x := if i = 1 then a + x else if i = 2 then a * x else
    if i = 3 then pt (third a (num x)) else pt (eval a (num x))
  sort_one := rfl
  sort_two := rfl
  sort_subset i hi _ x hx := by
    rw [ite_eq_right (by omega)] at hx
    split_ifs
    · trivial
    · exact hx
  op_mem i hi _ a x hx := by
    by_cases h : i ≤ 2
    · rw [ite_eq_left h]; trivial
    · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]
      split_ifs
      · exact mem_range_self _
      · exact mem_range_self _
  op_one _ _ := rfl
  op_two _ _ := rfl
  nontrivial i hi _ := by
    refine ⟨pt ⟨2, one_lt_two⟩, ?_, fun h => ?_⟩
    · rw [ite_eq_right (by omega)]
      exact mem_range_self _
    · have h1 : (size (pt ⟨2, one_lt_two⟩) : ℝ) = 1 := by rw [h]; rfl
      rw [coe_size_pt] at h1
      norm_num at h1
  distrib i hi _ a b x hx := by
    rcases Nat.lt_or_ge i 3 with h | h
    · interval_cases i
      exact add_mul a b x
    rw [ite_eq_right (by omega)] at hx
    obtain ⟨r, rfl⟩ := hx
    have hr : (0 : ℝ) < r := zero_lt_one.trans r.2
    simp only [show ¬ i = 1 by omega, show ¬ i = 2 by omega, ite_false, num_pt,
      show ¬ i - 1 = 1 by omega]
    rcases h.eq_or_lt with rfl | h
    · -- `x_{r ^ (|a| + |b|)} = x_{r ^ |a|} x_{r ^ |b|}`
      simp only [ite_true]
      have h1 : (third (a + b) r : ℝ) = third a r * third b r := by
        rw [coe_third, coe_third, coe_third, size.map_add, pos_coe_add, Real.rpow_add hr]
      refine Subtype.ext (Prod.ext (Subtype.ext h1) ?_)
      change Ciu.power _ = Ciu.power _ * Ciu.power _
      rw [← Ciu.power_mul]
      exact congrArg _ (Subtype.ext h1)
    · -- `x_{b(r) ^ a(r)}` on both sides
      simp only [show ¬ i = 3 by omega, show ¬ i - 1 = 2 by omega, ite_false]
      split_ifs
      · rw [num_pt]; rfl
      · rw [num_pt]; rfl
  one_op i hi _ x hx := by
    rw [ite_eq_right (by omega)] at hx
    obtain ⟨r, rfl⟩ := hx
    simp only [show ¬ i = 1 by omega, show ¬ i = 2 by omega, ite_false, num_pt]
    split_ifs
    · exact congrArg pt (Subtype.ext (Real.rpow_one _))
    · rfl
  mul_op i hi _ a b x hx := by
    rw [ite_eq_right (by omega)] at hx
    obtain ⟨r, rfl⟩ := hx
    simp only [show ¬ i = 1 by omega, show ¬ i = 2 by omega, ite_false, num_pt]
    split_ifs
    · rw [num_pt, third, size.map_mul, Ciu.power_mul]; rfl
    · rw [num_pt]; rfl

theorem sort_operations {i : ℕ} (hi : 3 ≤ i) : operations.sort i = range pt :=
  ite_eq_right (by omega)

theorem operations_isTopological : operations.IsTopological where
  continuous_inv := continuous_inv
  continuousOn_op i hi _ := by
    change ContinuousOn (fun p : EvalCompletion × EvalCompletion => if i = 1 then p.1 + p.2 else
      if i = 2 then p.1 * p.2 else if i = 3 then pt (third p.1 (num p.2)) else
        pt (eval p.1 (num p.2))) (univ ×ˢ (if i ≤ 2 then univ else range pt))
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    all_goals try omega
    all_goals try exact continuous_add.continuousOn
    all_goals try exact continuous_mul.continuousOn
    all_goals
      have hnum : ContinuousOn (fun p : EvalCompletion × EvalCompletion => num p.2)
          (univ ×ˢ range pt) :=
        continuousOn_num.comp continuous_snd.continuousOn fun _ hp => hp.2
      refine continuous_pt.comp_continuousOn fun p hp => ?_
    · exact Ciu.tendsto_apply (((Ciu.continuous_power.comp continuous_size).comp
        continuous_fst).continuousWithinAt.tendsto) (hnum p hp)
    · exact Ciu.tendsto_apply ((continuous_eval.comp continuous_fst).continuousWithinAt.tendsto)
        (hnum p hp)

/-- The operations from the fourth on: `(1 ⊕ 1) ↑ᵢ x_r = x_{r ^ r}`. -/
theorem op_two_pt {i : ℕ} (hi : 4 ≤ i) (r : R1) :
    operations.op i (ofTree (1 + 1)) (pt r) = pt (R1.pow r r) := by
  change (if i = 1 then _ else if i = 2 then _ else if i = 3 then _ else
    pt (eval (ofTree (1 + 1)) (num (pt r)))) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), num_pt,
    ofTree.map_add, eval.map_add, ofTree.map_one, eval.map_one]
  rfl

theorem op_two_pt_ne {i : ℕ} (hi : 4 ≤ i) (r : R1) :
    operations.op i (ofTree (1 + 1)) (pt r) ≠ pt r := by
  rw [op_two_pt hi]
  intro h
  have h1 : (r : ℝ) ^ (r : ℝ) = r := congrArg Subtype.val (pt_injective h)
  have h2 : (r : ℝ) ^ (1 : ℝ) < (r : ℝ) ^ (r : ℝ) := Real.rpow_lt_rpow_of_exponent_lt r.2 r.2
  rw [h1, Real.rpow_one] at h2
  exact lt_irrefl _ h2

end EvalCompletion

/-- **A completion of `F` with nontrivial higher operations.**  There is a topology on `F` for which
`F` is a Hausdorff coppice, and a Hausdorff left-commutative coppice `X`, complete in the bilateral
uniformity, that contains `F` as a dense subcoppice with the induced bilateral uniformity, such that
the size extends to a continuous homomorphism from `X` to the positive real numbers, and `X` is a
topological hypercoppice with `Hᵢ = H₄` for `i ≥ 5` in which no operation from the fourth on is
trivial, not even for elements `a` of `F`.

This is Conjecture 21 of the thesis.  It contains Conjecture 19 and the part of Conjecture 20 that
concerns `F`. -/
theorem exists_nontrivial_hypercoppice :
    ∃ (_ : TopologicalSpace FracTree) (_ : IsTopologicalCoppice FracTree) (X : Type)
      (_ : LcCoppice X) (_ : TopologicalSpace X) (_ : IsTopologicalCoppice X)
      (ι : FracTree →ᶜ X) (σ : X →ᶜ {x : ℝ // 0 < x}) (S : OperationsCoppice ⊤ X),
      T2Space FracTree ∧ T2Space X ∧
      @CompleteSpace X (bilateralUniformSpace X) ∧
      Function.Injective ι ∧ DenseRange ι ∧
      @IsUniformInducing _ _ (bilateralUniformSpace FracTree) (bilateralUniformSpace X) ι ∧
      Continuous σ ∧ (∀ t, (σ (ι t) : ℝ) = ((FracTree.size t : ℚ) : ℝ)) ∧
      S.IsTopological ∧ (∀ i, 5 ≤ i → S.sort i = S.sort 4) ∧
      ∀ i, 4 ≤ i → ∃ a : FracTree, ∀ x ∈ S.sort i, S.op i (ι a) x ≠ x := by
  let τ : TopologicalSpace FracTree := .induced EvalCompletion.ofTree inferInstance
  have hind : IsInducing EvalCompletion.ofTree := ⟨rfl⟩
  have hF : IsTopologicalCoppice FracTree :=
    { continuous_mul := hind.continuous_iff.mpr <| by
        simp only [Function.comp_def, EvalCompletion.ofTree.map_mul]
        exact (hind.continuous.comp continuous_fst).mul (hind.continuous.comp continuous_snd)
      continuous_inv := hind.continuous_iff.mpr <| by
        simp only [Function.comp_def, EvalCompletion.ofTree.map_inv]
        exact hind.continuous.inv
      continuous_add := hind.continuous_iff.mpr <| by
        simp only [Function.comp_def, EvalCompletion.ofTree.map_add]
        exact (hind.continuous.comp continuous_fst).add (hind.continuous.comp continuous_snd) }
  refine ⟨τ, hF, EvalCompletion, inferInstance, inferInstance, inferInstance,
    EvalCompletion.ofTree, EvalCompletion.size, EvalCompletion.operations,
    T2Space.of_injective_continuous EvalCompletion.ofTree_injective hind.continuous,
    inferInstance, EvalCompletion.completeSpace_bilateral, EvalCompletion.ofTree_injective,
    EvalCompletion.denseRange_ofTree, ?_, EvalCompletion.continuous_size, FracTree.toEval_fst,
    EvalCompletion.operations_isTopological, fun i hi => ?_, fun i hi => ⟨1 + 1, ?_⟩⟩
  · exact isUniformInducing_bilateral
      (MonoidHom.mk' EvalCompletion.ofTree EvalCompletion.ofTree.map_mul) hind
  · rw [EvalCompletion.sort_operations (by omega), EvalCompletion.sort_operations (by omega)]
  · intro x hx
    rw [EvalCompletion.sort_operations (by omega)] at hx
    obtain ⟨r, rfl⟩ := hx
    exact EvalCompletion.op_two_pt_ne hi r

end Arborescent
