module

public import ArborescentNumbers.Completion
public import ArborescentNumbers.RealPower
public import Mathlib.Data.ENat.Basic

/-!
# The third operation on the completion of `F`

Definition 45 of the thesis: an `n`-operations coppice has, besides `x ↑₁ y = x ⊕ y` and
`x ↑₂ y = x y`, operations `↑ᵢ : H × Hᵢ → Hᵢ` for `3 ≤ i ≤ n` with
`(a ⊕ b) ↑ᵢ x = (a ↑ᵢ x) ↑ᵢ₋₁ (b ↑ᵢ x)`, through which the group `H` acts on `Hᵢ`.

The completion `SlopeSeries ℝ` of `F` is a topological 3-operations coppice with `H₃ = H`: the third
operation is the real power `a ↑₃ x = x ^ |a|`, where `|a|` is the slope.  It is the only one: on `F`
the axioms force `a ↑₃ x = x ^ |a|`, and `F` is dense.
-/

@[expose] public section

namespace Arborescent

open PowerSeries Topology

/-- Definition 45: an **`n`-operations coppice** that heightens the coppice `H`.  The sorts
`H₁, H₂, …` are subsets of `H`; `sort i` and `op i` have a meaning only for `1 ≤ i ≤ n`.  An
`∞`-operations coppice is also called hypercoppice. -/
structure OperationsCoppice (n : ℕ∞) (H : Type*) [Coppice H] where
  /-- The sort `Hᵢ`. -/
  sort : ℕ → Set H
  /-- The operation `a ↑ᵢ x`. -/
  op : ℕ → H → H → H
  sort_one : sort 1 = Set.univ
  sort_two : sort 2 = Set.univ
  sort_subset : ∀ i : ℕ, 3 ≤ i → i ≤ n → sort i ⊆ sort (i - 1)
  op_mem : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ a, ∀ x ∈ sort i, op i a x ∈ sort i
  op_one : ∀ a x, op 1 a x = a + x
  op_two : ∀ a x, op 2 a x = a * x
  /-- Condition 1: `Hᵢ ≠ {1}`, where `Hᵢ` is understood to be nonempty. -/
  nontrivial : ∀ i : ℕ, 3 ≤ i → i ≤ n → ∃ x ∈ sort i, x ≠ 1
  /-- Condition 2, equation (72). -/
  distrib : ∀ i : ℕ, 2 ≤ i → i ≤ n → ∀ a b, ∀ x ∈ sort i,
    op i (a + b) x = op (i - 1) (op i a x) (op i b x)
  /-- Condition 3, equation (73). -/
  one_op : ∀ i : ℕ, 3 ≤ i → i ≤ n → ∀ x ∈ sort i, op i 1 x = x
  /-- Condition 3, equation (74). -/
  mul_op : ∀ i : ℕ, 3 ≤ i → i ≤ n → ∀ a b, ∀ x ∈ sort i, op i (a * b) x = op i a (op i b x)

/-- Definition 45: an `n`-operations coppice is **topological** if the inverse and all operations
`↑ᵢ : H × Hᵢ → Hᵢ` are continuous. -/
structure OperationsCoppice.IsTopological {n : ℕ∞} {H : Type*} [Coppice H] [TopologicalSpace H]
    (S : OperationsCoppice n H) : Prop where
  continuous_inv : Continuous fun x : H => x⁻¹
  continuousOn_op : ∀ i : ℕ, 1 ≤ i → i ≤ n →
    ContinuousOn (fun p : H × H => S.op i p.1 p.2) (Set.univ ×ˢ S.sort i)

theorem OperationsCoppice.IsTopological.continuous_op {n : ℕ∞} {H : Type*} [Coppice H]
    [TopologicalSpace H] {S : OperationsCoppice n H} (hS : S.IsTopological) {i : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n) {x : H} (hx : x ∈ S.sort i) : Continuous fun a => S.op i a x :=
  (hS.continuousOn_op i hi hin).comp_continuous (continuous_id.prodMk continuous_const)
    fun _ => ⟨trivial, hx⟩

namespace SlopeSeries

/-- The third operation `a ↑ x = x ^ |a|`. -/
noncomputable def up (a x : SlopeSeries ℝ) : SlopeSeries ℝ := rpow x (slope a)

theorem up_def (a x : SlopeSeries ℝ) : up a x = rpow x (coeff 1 a.ser) := rfl

theorem one_up (x : SlopeSeries ℝ) : up 1 x = x := by
  rw [up_def, ser_one, coeff_one_X, rpow_one]

theorem add_up (a b x : SlopeSeries ℝ) : up (a + b) x = up a x * up b x := by
  rw [up, slope.map_add, pos_coe_add, rpow_add]; rfl

theorem mul_up (a b x : SlopeSeries ℝ) : up (a * b) x = up a (up b x) := by
  rw [up, slope.map_mul, pos_coe_mul, mul_comm, rpow_mul]; rfl

theorem continuous_up : Continuous fun p : SlopeSeries ℝ × SlopeSeries ℝ => up p.1 p.2 :=
  continuous_rpow.comp (continuous_snd.prodMk ((continuous_coeff 1).comp continuous_fst))

/-- The completion of `F` as a 3-operations coppice with `H₃ = H` and `a ↑₃ x = x ^ |a|`. -/
noncomputable def threeOperations : OperationsCoppice 3 (SlopeSeries ℝ) where
  sort _ := Set.univ
  op i a x := if i = 1 then a + x else if i = 2 then a * x else up a x
  sort_one := rfl
  sort_two := rfl
  sort_subset _ _ _ _ _ := trivial
  op_mem _ _ _ _ _ _ := trivial
  op_one _ _ := rfl
  op_two _ _ := rfl
  nontrivial _ _ _ := ⟨1 + 1, trivial, fun h => by
    have h1 := congrArg Subtype.val (slope.map_add (1 : SlopeSeries ℝ) 1)
    rw [h, slope.map_one, pos_coe_add, pos_coe_one] at h1
    norm_num at h1⟩
  distrib i hi hin a b x _ := by
    have hin : i ≤ 3 := by exact_mod_cast hin
    interval_cases i
    · exact add_mul a b x
    · exact add_up a b x
  one_op i hi hin x _ := by
    obtain rfl : i = 3 := le_antisymm (by exact_mod_cast hin) hi
    exact one_up x
  mul_op i hi hin a b x _ := by
    obtain rfl : i = 3 := le_antisymm (by exact_mod_cast hin) hi
    exact mul_up a b x

/-- The 3-operations coppice on the completion of `F` is topological. -/
theorem threeOperations_isTopological : threeOperations.IsTopological where
  continuous_inv := continuous_inv
  continuousOn_op i hi hin := by
    have hin : i ≤ 3 := by exact_mod_cast hin
    refine Continuous.continuousOn ?_
    interval_cases i
    · exact continuous_add
    · exact continuous_mul
    · exact continuous_up

/-- On the image of `F` the axioms alone determine the third operation. -/
theorem op_three_toSlope {n : ℕ∞} (hn : 3 ≤ n) (S : OperationsCoppice n (SlopeSeries ℝ))
    (t : FracTree) : ∀ x ∈ S.sort 3, S.op 3 (FracTree.toSlope t) x = up (FracTree.toSlope t) x := by
  have hmem := S.op_mem 3 (by norm_num) hn
  induction t using FracTree.induction with
  | one =>
    intro x hx
    rw [FracTree.toSlope.map_one, S.one_op 3 le_rfl hn x hx, one_up]
  | add a b ha hb =>
    intro x hx
    rw [FracTree.toSlope.map_add, S.distrib 3 (by norm_num) hn _ _ x hx, S.op_two, ha x hx, hb x hx,
      add_up]
  | mul a b ha hb =>
    intro x hx
    rw [FracTree.toSlope.map_mul, S.mul_op 3 le_rfl hn _ _ x hx, ha _ (hmem _ x hx), hb x hx, mul_up]
  | inv a ha =>
    intro x hx
    rw [FracTree.toSlope.map_inv]
    have h1 := ha _ (hmem (FracTree.toSlope a)⁻¹ x hx)
    rw [← S.mul_op 3 le_rfl hn _ _ x hx, mul_inv_cancel, S.one_op 3 le_rfl hn x hx] at h1
    conv_rhs => rw [h1]
    rw [← mul_up, inv_mul_cancel, one_up]

/-- **Uniqueness of the third operation.**  Whatever the sort `H₃` and the higher operations are, a
topological `n`-operations coppice on the completion of `F` has the third operation `x ^ |a|`. -/
theorem op_three_eq {n : ℕ∞} (hn : 3 ≤ n) {S : OperationsCoppice n (SlopeSeries ℝ)}
    (hS : S.IsTopological) (a : SlopeSeries ℝ) {x : SlopeSeries ℝ} (hx : x ∈ S.sort 3) :
    S.op 3 a x = up a x := by
  refine FracTree.denseRange_toSlope.induction_on (p := fun a => S.op 3 a x = up a x) a ?_
    fun t => op_three_toSlope hn S t x hx
  exact isClosed_eq (hS.continuous_op (by norm_num) hn hx)
    (continuous_up.comp (continuous_id.prodMk continuous_const))

/-- On the linear series `s X` the real power is that of the real numbers. -/
theorem rpow_linear (s : {x : ℝ // 0 < x}) (t : ℝ) :
    rpow (FracTree.linear s) t = FracTree.linear ⟨s.1 ^ t, Real.rpow_pos_of_pos s.2 t⟩ := by
  let v : ℕ → ℝ := fun n => if n = 1 then Real.log s.1 else 0
  have h1 : ∀ t : ℝ, flow v t = FracTree.linear ⟨s.1 ^ t, Real.rpow_pos_of_pos s.2 t⟩ := by
    intro t
    refine SlopeSeries.ext (PowerSeries.ext fun n => ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_ser, coeff_zero_ser]
    · have h2 : ∀ g, lowerPart n v g = 0 := fun g => Finset.sum_eq_zero fun d hd => by
        have := (Finset.mem_Ico.mp hd).1
        rw [show v d = 0 from ite_eq_right (by omega), zero_mul]
      rw [coeff_flow_eq hn, FracTree.coeff_linear, coeff_X]
      simp only [h2, mul_zero, intervalIntegral.integral_zero, add_zero]
      rw [Real.rpow_def_of_pos s.2]
      rfl
  have h2 : logField (FracTree.linear s) = v := by
    refine eq_of_flow_eq (logField_zero _) ?_
    rw [flow_logField, h1]
    exact congrArg FracTree.linear (Subtype.ext (Real.rpow_one _).symm)
  rw [rpow, h2, h1]

end SlopeSeries

/-- **The third operation.**  The completion of `F` is, in exactly one way, a topological
3-operations coppice with `H₃ = H`, and every other topological 3-operations coppice on it is a
restriction of that one to a smaller sort `H₃`. -/
theorem exists_third_operation :
    ∃ S : OperationsCoppice 3 (SlopeSeries ℝ), S.IsTopological ∧ S.sort 3 = Set.univ ∧
      (∀ a x, S.op 3 a x = SlopeSeries.rpow x (SlopeSeries.slope a)) ∧
      ∀ T : OperationsCoppice 3 (SlopeSeries ℝ), T.IsTopological →
        ∀ a, ∀ x ∈ T.sort 3, T.op 3 a x = S.op 3 a x :=
  ⟨SlopeSeries.threeOperations, SlopeSeries.threeOperations_isTopological, rfl, fun _ _ => rfl,
    fun _ hT a _ hx => SlopeSeries.op_three_eq le_rfl hT a hx⟩

end Arborescent
