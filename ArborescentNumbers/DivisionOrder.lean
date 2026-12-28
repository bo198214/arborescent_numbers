module

public import ArborescentNumbers.DivisionTree
public import ArborescentNumbers.OrderAtInfinity
public import Mathlib.Data.Set.Card

/-!
# Two linear orders of the division binary trees

By `DivTree.toFun` the division binary trees are functions on `ℝ_{>1}`, generated from `id` by `x ⊕ y = y ^ (y ^ x)`,
composition and inversion.  These functions belong to `P°_I`.  So two different ones agree at only finitely many points
(`DivTree.finite_eq`), and they can be compared by their values close to `1` (`DivTree.LtAtOne`) or for large `x`
(`DivTree.LtAtInfty`).  Both are linear coppice orders with `1 < 2`.

The two orders are different: `1 ⊕ 2` has the function `x ^ (x ^ (x + x ^ (x + 1)))`, and `2 ⊕ 1` has the function
`x ^ (x ^ (x ^ (x ^ x)))`.  The first one is larger for `x < 5 / 4`, because then `x + x ^ (x + 1) > 2 > x ^ (x ^ x)`, and
smaller for `x > 2`.

**Problem 14** of the thesis asks how many linear coppice orders with `1 < 2` there are on `B°` and on `F`.  So there are
at least two on `B°` (`DivTree.two_le_encard_orders`) and also on `F` (`FracTree.two_le_encard_orders`).
-/

@[expose] public section

namespace Arborescent

/-- The linear coppice orders with `1 < 2`. -/
def linearOrders (X : Type*) [Coppice X] : Set (X → X → Prop) :=
  {r | IsLinearCoppiceOrder r ∧ r 1 (1 + 1)}

namespace FracTree

theorem one_ltAtInfty_two : LtAtInfty 1 (1 + 1) :=
  ⟨1, fun x _ => Real.self_lt_rpow_of_one_lt x.2 x.2⟩

/-- **On Problem 14**: there are at least two linear coppice orders with `1 < 2` on `F`. -/
theorem two_le_encard_orders : 2 ≤ (linearOrders FracTree).encard := by
  rw [← Set.encard_pair ltAtInfty_ne_ltAtOne]
  refine Set.encard_le_encard ?_
  rintro _ (rfl | rfl)
  · exact ⟨isLinearCoppiceOrder_ltAtInfty, one_ltAtInfty_two⟩
  · exact ⟨isLinearCoppiceOrder_ltAtOne, one_ltAtOne_two⟩

end FracTree

namespace DivTree

/-- The functions of two different division binary trees agree at only finitely many points. -/
theorem finite_eq {r s : DivTree} (h : r ≠ s) : {x | toFun r x = toFun s x}.Finite := by
  rw [toFun_eq, toFun_eq]
  exact PowInvFun.finite_eq fun h' => h (lift_twice_injective (toPowInvFun_injective h'))

/-- The order by the values of the functions close to `1`. -/
def LtAtOne (r s : DivTree) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x : R1, (x : ℝ) < 1 + δ → toFun r x < toFun s x

/-- The order by the values of the functions for large `x`. -/
def LtAtInfty (r s : DivTree) : Prop := ∃ x₀ : ℝ, ∀ x : R1, x₀ < x → toFun r x < toFun s x

theorem isLinearCoppiceOrder_ltAtOne : IsLinearCoppiceOrder LtAtOne := by
  have h : LtAtOne = fun r s => FracTree.LtAtOne (lift (Twice FracTree) r) (lift (Twice FracTree) s) := by
    funext r s
    unfold LtAtOne
    rw [toFun_eq, toFun_eq]
    rfl
  rw [h]
  exact FracTree.isLinearCoppiceOrder_ltAtOne.twice.comap _ lift_twice_injective

theorem isLinearCoppiceOrder_ltAtInfty : IsLinearCoppiceOrder LtAtInfty := by
  have h : LtAtInfty = fun r s => FracTree.LtAtInfty (lift (Twice FracTree) r) (lift (Twice FracTree) s) := by
    funext r s
    unfold LtAtInfty
    rw [toFun_eq, toFun_eq]
    rfl
  rw [h]
  exact FracTree.isLinearCoppiceOrder_ltAtInfty.twice.comap _ lift_twice_injective

/-- The function of `2` is `x ^ (x ^ x)`, which is larger than `x`. -/
theorem lt_toFun_two (x : R1) : toFun 1 x < toFun (1 + 1) x := by
  rw [toFun_add, toFun_one]
  change (x : ℝ) < (x : ℝ) ^ ((x : ℝ) ^ (x : ℝ))
  exact Real.self_lt_rpow_of_one_lt x.2 (Real.one_lt_rpow x.2 (zero_lt_one.trans x.2))

theorem one_ltAtOne_two : LtAtOne 1 (1 + 1) := ⟨1, one_pos, fun x _ => lt_toFun_two x⟩

theorem one_ltAtInfty_two : LtAtInfty 1 (1 + 1) := ⟨1, fun x _ => lt_toFun_two x⟩

/-- The function of `1 ⊕ 2`. -/
theorem toFun_one_add_two (x : R1) :
    (toFun (1 + (1 + 1)) x : ℝ) = (x : ℝ) ^ ((x : ℝ) ^ ((x : ℝ) + (x : ℝ) ^ ((x : ℝ) + 1))) := by
  have h0 : (0 : ℝ) < x := zero_lt_one.trans x.2
  rw [toFun_add, toFun_add, toFun_one]
  change ((x : ℝ) ^ ((x : ℝ) ^ (x : ℝ))) ^ (((x : ℝ) ^ ((x : ℝ) ^ (x : ℝ))) ^ (x : ℝ)) = _
  rw [← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le, ← Real.rpow_add h0, Real.rpow_add_one h0.ne']

/-- The function of `2 ⊕ 1`. -/
theorem toFun_two_add_one (x : R1) :
    (toFun (1 + 1 + 1) x : ℝ) = (x : ℝ) ^ ((x : ℝ) ^ ((x : ℝ) ^ ((x : ℝ) ^ (x : ℝ)))) := by
  rw [toFun_add, toFun_add, toFun_one]
  rfl

theorem toFun_lt_iff (x : R1) : toFun (1 + (1 + 1)) x < toFun (1 + 1 + 1) x ↔
    (x : ℝ) + (x : ℝ) ^ ((x : ℝ) + 1) < (x : ℝ) ^ ((x : ℝ) ^ (x : ℝ)) := by
  rw [← Subtype.coe_lt_coe, toFun_one_add_two, toFun_two_add_one, Real.rpow_lt_rpow_left_iff x.2,
    Real.rpow_lt_rpow_left_iff x.2]

theorem lt_toFun_iff (x : R1) : toFun (1 + 1 + 1) x < toFun (1 + (1 + 1)) x ↔
    (x : ℝ) ^ ((x : ℝ) ^ (x : ℝ)) < (x : ℝ) + (x : ℝ) ^ ((x : ℝ) + 1) := by
  rw [← Subtype.coe_lt_coe, toFun_one_add_two, toFun_two_add_one, Real.rpow_lt_rpow_left_iff x.2,
    Real.rpow_lt_rpow_left_iff x.2]

/-- Close to `1` the tree `2 ⊕ 1` is smaller than `1 ⊕ 2`. -/
theorem ltAtOne_example : LtAtOne (1 + 1 + 1) (1 + (1 + 1)) := by
  refine ⟨1 / 4, by norm_num, fun x hx => (lt_toFun_iff x).mpr ?_⟩
  have h1 : (1 : ℝ) < x := x.2
  have h2 : (x : ℝ) ^ (2 : ℝ) < 2 := by
    rw [Real.rpow_two]
    nlinarith
  have h3 : (x : ℝ) ^ (x : ℝ) < 2 := (Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith)).trans h2
  have h4 : (x : ℝ) ^ ((x : ℝ) ^ (x : ℝ)) < 2 := (Real.rpow_lt_rpow_of_exponent_lt h1 h3).trans h2
  have h5 : 1 < (x : ℝ) ^ ((x : ℝ) + 1) := Real.one_lt_rpow h1 (by linarith)
  linarith

/-- For large `x` the tree `1 ⊕ 2` is smaller than `2 ⊕ 1`. -/
theorem ltAtInfty_example : LtAtInfty (1 + (1 + 1)) (1 + 1 + 1) := by
  refine ⟨2, fun x hx => (toFun_lt_iff x).mpr ?_⟩
  have h1 : (1 : ℝ) < x := x.2
  have h0 : (0 : ℝ) < x := zero_lt_one.trans h1
  have h2 : (x : ℝ) + 2 < (x : ℝ) ^ (x : ℝ) := by
    have := Real.rpow_lt_rpow_of_exponent_lt h1 hx
    rw [Real.rpow_two] at this
    nlinarith
  have h3 : (x : ℝ) < (x : ℝ) ^ ((x : ℝ) + 1) := Real.self_lt_rpow_of_one_lt h1 (by linarith)
  calc (x : ℝ) + (x : ℝ) ^ ((x : ℝ) + 1) < 2 * (x : ℝ) ^ ((x : ℝ) + 1) := by linarith
    _ < (x : ℝ) ^ ((x : ℝ) + 1) * x := by nlinarith
    _ = (x : ℝ) ^ ((x : ℝ) + 2) := by
      rw [← Real.rpow_add_one h0.ne']
      congr 1
      ring
    _ < (x : ℝ) ^ ((x : ℝ) ^ (x : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt h1 h2

/-- The two orders are different. -/
theorem ltAtInfty_ne_ltAtOne : LtAtInfty ≠ LtAtOne := fun h => by
  have h1 := ltAtInfty_example
  rw [h] at h1
  exact isLinearCoppiceOrder_ltAtOne.irrefl _ (isLinearCoppiceOrder_ltAtOne.trans _ _ _ h1 ltAtOne_example)

/-- **On Problem 14**: there are at least two linear coppice orders with `1 < 2` on `B°`. -/
theorem two_le_encard_orders : 2 ≤ (linearOrders DivTree).encard := by
  rw [← Set.encard_pair ltAtInfty_ne_ltAtOne]
  refine Set.encard_le_encard ?_
  rintro _ (rfl | rfl)
  · exact ⟨isLinearCoppiceOrder_ltAtInfty, one_ltAtInfty_two⟩
  · exact ⟨isLinearCoppiceOrder_ltAtOne, one_ltAtOne_two⟩

end DivTree

end Arborescent
