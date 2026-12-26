module

public import ArborescentNumbers.ThirdOperation
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Continuous higher operations on the completion of `F` are trivial

Let the completion `SlopeSeries ℝ` of `F` be a topological `n`-operations coppice, `n ≥ 4`.  Write
`|x|` for the slope.  Because the third operation is `x ^ |a|`,
`|(a ⊕ b) ↑₄ x| = |b ↑₄ x| ^ |a ↑₄ x|`.

1. All `x ∈ H₄` have `|x| ≥ 1`: otherwise the iterates of `2⁻¹ ↑₄` give a decreasing sequence with
   `wₖ₊₁ ^ wₖ₊₁ = wₖ` in `(0, 1)`, which has no possible limit.
2. So adding a series with positive slope to `a` does not decrease `|a ↑₄ x|`, and by continuity
   `|a ↑₄ x|` depends only on `|a|`.
3. The elements `1 ⊕ (1 ⊕ 1)` and `(1 ⊕ 1) ⊕ 1` have the same slope, but give `u ^ (u ^ 2)` and
   `u ^ (u ^ u)` for `u = |x|`.  So `u` is `1` or `2`, and `u = 2` is impossible because
   `(1 ⊕ 1) ↑₄ x` would have slope `u ^ u = 4`.
4. Then `(a ⊕ b) ↑₄ x = b ↑₄ x`, so `F` acts trivially on `H₄`, and `F` is dense.  By induction the
   same holds for all higher operations.

Such trivial operations satisfy all conditions of Definition 45.  So Conjecture 21, taken literally,
is true for this completion, but only in this degenerate way.  For another topology on `F` there are
nontrivial operations, see `exists_nontrivial_hypercoppice`.
-/

@[expose] public section

namespace Arborescent

open PowerSeries Filter Topology

namespace SlopeSeries

variable {n : ℕ∞} (hn : 4 ≤ n) {S : OperationsCoppice n (SlopeSeries ℝ)} (hS : S.IsTopological)

/-- The slope as a real number. -/
noncomputable def sl (x : SlopeSeries ℝ) : ℝ := coeff 1 x.ser

theorem sl_pos (x : SlopeSeries ℝ) : 0 < sl x := x.pos'
theorem continuous_sl : Continuous sl := continuous_coeff 1

include hn in
theorem mem4 (a) {x} (hx : x ∈ S.sort 4) : S.op 4 a x ∈ S.sort 4 := S.op_mem 4 (by norm_num) hn a x hx
include hn in
theorem mem43 {x} (hx : x ∈ S.sort 4) : x ∈ S.sort 3 := S.sort_subset 4 (by norm_num) hn hx

include hn hS in
theorem op4_add (a b) {x} (hx : x ∈ S.sort 4) :
    S.op 4 (a + b) x = rpow (S.op 4 b x) (sl (S.op 4 a x)) := by
  rw [S.distrib 4 (by norm_num) hn a b x hx]
  exact op_three_eq (le_trans (by norm_num) hn) hS _ (mem43 hn (mem4 hn b hx))

include hn hS in
theorem sl_add (a b) {x} (hx : x ∈ S.sort 4) :
    sl (S.op 4 (a + b) x) = sl (S.op 4 b x) ^ sl (S.op 4 a x) := by
  rw [op4_add hn hS a b hx, sl, coeff_one_rpow]; rfl

include hn in
theorem op4_one {x} (hx : x ∈ S.sort 4) : S.op 4 1 x = x := S.one_op 4 (by norm_num) hn x hx

include hn hS in
theorem sl_two {x} (hx : x ∈ S.sort 4) : sl (S.op 4 (1 + 1) x) = sl x ^ sl x := by
  rw [sl_add hn hS 1 1 hx, op4_one hn hx]

include hn hS in
/-- Step 1: slopes in `H₄` are at least `1`. -/
theorem one_le_sl {x} (hx : x ∈ S.sort 4) : 1 ≤ sl x := by
  by_contra hlt
  rw [not_le] at hlt
  let y : ℕ → SlopeSeries ℝ := fun k => Nat.rec x (fun _ z => S.op 4 (1 + 1)⁻¹ z) k
  have hy : ∀ k, y k ∈ S.sort 4 := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih => exact mem4 hn _ ih
  have hs : ∀ k, sl (y (k + 1)) ^ sl (y (k + 1)) = sl (y k) := by
    intro k
    rw [← sl_two hn hS (hy (k + 1))]
    change sl (S.op 4 (1 + 1) (S.op 4 (1 + 1)⁻¹ (y k))) = _
    rw [← S.mul_op 4 (by norm_num) hn _ _ _ (hy k), mul_inv_cancel, op4_one hn (hy k)]
  have h1 : ∀ k, sl (y k) < 1 := by
    intro k
    induction k with
    | zero => exact hlt
    | succ k ih =>
      by_contra h
      rw [not_lt] at h
      have := Real.one_le_rpow h (zero_le_one.trans h)
      rw [hs k] at this
      linarith
  have h2 : Antitone fun k => sl (y k) := by
    refine antitone_nat_of_succ_le fun k => ?_
    have h3 := Real.rpow_lt_rpow_of_exponent_gt (sl_pos (y (k + 1))) (h1 (k + 1)) (h1 (k + 1))
    rw [Real.rpow_one, hs k] at h3
    exact h3.le
  have hbdd : BddBelow (Set.range fun k => sl (y k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (sl_pos _).le⟩
  have h3 := tendsto_atTop_ciInf h2 hbdd
  set L := ⨅ k, sl (y k)
  have hL0 : 0 ≤ L := le_ciInf fun k => (sl_pos _).le
  have hL1 : L < 1 := (ciInf_le hbdd 0).trans_lt (h1 0)
  have h4 : Tendsto (fun k => Real.exp (sl (y (k + 1)) * Real.log (sl (y (k + 1))))) atTop
      (𝓝 (Real.exp (L * Real.log L))) :=
    ((Real.continuous_exp.comp Real.continuous_mul_log).tendsto L).comp
      (h3.comp (tendsto_add_atTop_nat 1))
  have h5 : ∀ k, Real.exp (sl (y (k + 1)) * Real.log (sl (y (k + 1)))) = sl (y k) := by
    intro k
    rw [← hs k, Real.rpow_def_of_pos (sl_pos _), mul_comm]
  simp only [h5] at h4
  have h6 : L = Real.exp (L * Real.log L) := tendsto_nhds_unique h3 h4
  rcases hL0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, Real.exp_zero] at h6
    norm_num at h6
  · have h7 := congrArg Real.log h6
    rw [Real.log_exp] at h7
    have h8 : Real.log L < 0 := Real.log_neg h0 hL1
    nlinarith

/-- The series `exp X - 1`. -/
noncomputable def expOne : SlopeSeries ℝ :=
  ⟨expS X - 1, by rw [map_sub, constantCoeff_expS constantCoeff_X, map_one, sub_self], by
    rw [map_sub, coeff_one_expS constantCoeff_X, coeff_one_X, coeff_one, ite_eq_right one_ne_zero]
    norm_num⟩

theorem expOne_mul (a : SlopeSeries ℝ) : (expOne * a).ser = expS a.ser - 1 := by
  rw [ser_mul]
  change (expS X - 1 : ℝ⟦X⟧).subst a.ser = _
  rw [subst_sub a.hasSubst, one_subst a.zero', subst_expS constantCoeff_X a.zero',
    subst_X a.hasSubst]

/-- Every sum of a series and a series with positive slope is a sum in the coppice. -/
theorem ser_expOne_inv_mul_add (q b : SlopeSeries ℝ) : (expOne⁻¹ * q + b).ser = b.ser + q.ser := by
  rw [ser_add, ← expOne_mul, mul_inv_cancel_left]

include hn hS in
/-- Adding a series with positive slope does not decrease the slope of the action. -/
theorem sl_mono_ser {b b' q : SlopeSeries ℝ} (h : b'.ser = b.ser + q.ser) {x}
    (hx : x ∈ S.sort 4) : sl (S.op 4 b x) ≤ sl (S.op 4 b' x) := by
  have h1 : b' = expOne⁻¹ * q + b := SlopeSeries.ext (by rw [ser_expOne_inv_mul_add, h])
  rw [h1, sl_add hn hS _ _ hx]
  exact Real.self_le_rpow_of_one_le (one_le_sl hn hS (mem4 hn _ hx))
    (one_le_sl hn hS (mem4 hn _ hx))

include hn hS in
/-- Step 2: the slope of `a ↑₄ x` depends monotonically on the slope of `a`. -/
theorem sl_mono {b b' : SlopeSeries ℝ} (h : sl b ≤ sl b') {x} (hx : x ∈ S.sort 4) :
    sl (S.op 4 b x) ≤ sl (S.op 4 b' x) := by
  -- the series `b' + ε X`
  let c : ℝ → SlopeSeries ℝ := fun ε => ⟨b'.ser + C |ε| * X, by simp [b'.zero'], by
    have := b'.pos'
    rw [map_add, coeff_C_mul, coeff_one_X]
    positivity⟩
  have hc : Continuous c := by
    refine isInducing_coeff.continuous_iff.mpr (continuous_pi fun k => ?_)
    have : (fun ε : ℝ => coeff k (c ε).ser) = fun ε => coeff k b'.ser + |ε| * coeff k (X : ℝ⟦X⟧) := by
      funext ε
      change coeff k (b'.ser + C |ε| * X) = _
      rw [map_add, coeff_C_mul]
    change Continuous fun ε : ℝ => coeff k (c ε).ser
    rw [this]
    fun_prop
  have hc0 : c 0 = b' := SlopeSeries.ext (by simp [c])
  have h1 : Tendsto (fun ε => sl (S.op 4 (c ε) x)) (𝓝[>] 0) (𝓝 (sl (S.op 4 b' x))) := by
    have := ((continuous_sl.comp (hS.continuous_op (by norm_num) hn hx)).comp hc).tendsto 0
    simp only [Function.comp_def, hc0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : (0 : ℝ) < ε := hε
  let q : SlopeSeries ℝ := ⟨(c ε).ser - b.ser, by rw [map_sub, (c ε).zero', b.zero', sub_self], by
    change 0 < coeff 1 (b'.ser + C |ε| * X - b.ser)
    rw [map_sub, map_add, coeff_C_mul, coeff_one_X, abs_of_pos hε]
    have h : coeff 1 b.ser ≤ coeff 1 b'.ser := h
    linarith⟩
  exact sl_mono_ser hn hS (b := b) (q := q) (by change _ = _ + (_ - _); ring) hx

include hn hS in
/-- Step 3: all slopes in `H₄` are `1`. -/
theorem sl_eq_one {x} (hx : x ∈ S.sort 4) : sl x = 1 := by
  have key : ∀ {x}, x ∈ S.sort 4 → 1 < sl x → sl x = 2 := by
    intro x hx h1
    have h2 : sl (1 + (1 + 1) : SlopeSeries ℝ) = sl ((1 + 1) + 1 : SlopeSeries ℝ) := by
      have h3 : ∀ a b : SlopeSeries ℝ, sl (a + b) = sl a + sl b := fun a b =>
        congrArg Subtype.val (slope.map_add a b)
      simp only [h3]; ring
    have h3 := le_antisymm (sl_mono hn hS h2.le hx) (sl_mono hn hS h2.ge hx)
    rw [sl_add hn hS 1 (1 + 1) hx, sl_add hn hS (1 + 1) 1 hx, sl_two hn hS hx, op4_one hn hx,
      ← Real.rpow_mul (sl_pos x).le] at h3
    have h4 := (Real.rpow_right_inj (sl_pos x) h1.ne').mp h3
    have h5 : sl x ^ (2 : ℝ) = sl x ^ sl x := by rw [← h4, Real.rpow_two, sq]
    exact ((Real.rpow_right_inj (sl_pos x) h1.ne').mp h5).symm
  by_contra hne
  have h1 : 1 < sl x := lt_of_le_of_ne (one_le_sl hn hS hx) (Ne.symm hne)
  have h2 := key hx h1
  have h3 := sl_two hn hS hx
  rw [h2, Real.rpow_two] at h3
  have h4 := key (mem4 hn (1 + 1) hx) (by rw [h3]; norm_num)
  rw [h3] at h4
  norm_num at h4

include hS in
/-- If sums act like their second summand, the action is trivial. -/
theorem trivial_of_sum {i : ℕ} (hi : 4 ≤ i) (hin : i ≤ n)
    (h : ∀ a b, ∀ x ∈ S.sort i, S.op i (a + b) x = S.op i b x) :
    ∀ a, ∀ x ∈ S.sort i, S.op i a x = x := by
  have h1 : ∀ t : FracTree, ∀ x ∈ S.sort i, S.op i (FracTree.toSlope t) x = x := by
    intro t
    induction t using FracTree.induction with
    | one => intro x hx; rw [FracTree.toSlope.map_one, S.one_op i (by omega) hin x hx]
    | add a b _ hb => intro x hx; rw [FracTree.toSlope.map_add, h _ _ x hx, hb x hx]
    | mul a b ha hb =>
      intro x hx
      rw [FracTree.toSlope.map_mul, S.mul_op i (by omega) hin _ _ x hx, hb x hx, ha x hx]
    | inv a ha =>
      intro x hx
      have h2 := ha _ (S.op_mem i (by omega) hin (FracTree.toSlope a)⁻¹ x hx)
      rw [← S.mul_op i (by omega) hin _ _ x hx, mul_inv_cancel, S.one_op i (by omega) hin x hx] at h2
      rw [FracTree.toSlope.map_inv]
      exact h2.symm
  intro a x hx
  refine FracTree.denseRange_toSlope.induction_on (p := fun a => S.op i a x = x) a ?_
    fun t => h1 t x hx
  exact isClosed_eq (hS.continuous_op (by omega) hin hx) continuous_const

include hS in
/-- **Every operation from the fourth on is trivial**: `a ↑ᵢ x = x` for `i ≥ 4`. -/
theorem op_trivial (i : ℕ) (hi : 4 ≤ i) (hin : i ≤ n) :
    ∀ a, ∀ x ∈ S.sort i, S.op i a x = x := by
  induction i, hi using Nat.le_induction with
  | base =>
    refine trivial_of_sum hS le_rfl hin fun a b x hx => ?_
    rw [op4_add hin hS a b hx, sl_eq_one hin hS (mem4 hin a hx), rpow_one]
  | succ i hi ih =>
    have hin' : (i : ℕ∞) ≤ n := le_trans (by exact_mod_cast i.le_succ) hin
    refine trivial_of_sum hS (by omega) hin fun a b x hx => ?_
    rw [S.distrib (i + 1) (by omega) hin a b x hx]
    exact ih hin' _ _ (S.sort_subset (i + 1) (by omega) hin
      (S.op_mem (i + 1) (by omega) hin b x hx))

/-- The degenerate hypercoppice: `Hᵢ = {x | |x| = 1}` with trivial operations for `i ≥ 4`. -/
noncomputable def degenerate : OperationsCoppice ⊤ (SlopeSeries ℝ) where
  sort i := if i ≤ 3 then Set.univ else {x | sl x = 1}
  op i a x := if i = 1 then a + x else if i = 2 then a * x else if i = 3 then up a x else x
  sort_one := rfl
  sort_two := rfl
  sort_subset i hi _ x hx := by
    by_cases h : i - 1 ≤ 3
    · rw [ite_eq_left h]; trivial
    · rw [ite_eq_right h]; rwa [ite_eq_right (by omega)] at hx
  op_mem i hi _ a x hx := by
    by_cases h : i ≤ 3
    · rw [ite_eq_left h]; trivial
    · rw [ite_eq_right h] at hx ⊢
      rwa [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  op_one _ _ := rfl
  op_two _ _ := rfl
  nontrivial i hi _ := by
    refine ⟨mono 0 1, ?_, fun h => ?_⟩
    · split_ifs
      · trivial
      · exact coeff_one_of_mem_jetKer le_rfl (mono_mem 0 1)
    · have := coeff_mono_self 0 1
      rw [h, zero_add, coeff_one_series le_rfl] at this
      norm_num at this
  distrib i hi _ a b x hx := by
    rcases Nat.lt_or_ge i 4 with h | h
    · interval_cases i
      · exact add_mul a b x
      · exact add_up a b x
    · rw [ite_eq_right (by omega)] at hx
      have hx : sl x = 1 := hx
      simp only [show ¬ i = 1 by omega, show ¬ i = 2 by omega, show ¬ i = 3 by omega, ite_false,
        show ¬ i - 1 = 1 by omega, show ¬ i - 1 = 2 by omega]
      split_ifs
      · rw [up_def]
        change x = rpow x (sl x)
        rw [hx, rpow_one]
      · rfl
  one_op i hi _ x _ := by
    rcases hi.eq_or_lt with rfl | h
    · exact one_up x
    · simp only [show ¬ i = 1 by omega, show ¬ i = 2 by omega, show ¬ i = 3 by omega, ite_false]
  mul_op i hi _ a b x _ := by
    rcases hi.eq_or_lt with rfl | h
    · exact mul_up a b x
    · simp only [show ¬ i = 1 by omega, show ¬ i = 2 by omega, show ¬ i = 3 by omega, ite_false]

theorem degenerate_isTopological : degenerate.IsTopological where
  continuous_inv := continuous_inv
  continuousOn_op i hi _ := by
    refine Continuous.continuousOn ?_
    change Continuous fun p : SlopeSeries ℝ × SlopeSeries ℝ => if i = 1 then p.1 + p.2 else
      if i = 2 then p.1 * p.2 else if i = 3 then up p.1 p.2 else p.2
    split_ifs
    · exact continuous_add
    · exact continuous_mul
    · exact continuous_up
    · exact continuous_snd

end SlopeSeries

/-- **Triviality of the higher operations.**  If the completion of `F` is a topological
`n`-operations coppice, then every operation from the fourth on is trivial. -/
theorem higher_operations_trivial {n : ℕ∞} (S : OperationsCoppice n (SlopeSeries ℝ))
    (hS : S.IsTopological) (i : ℕ) (hi : 4 ≤ i) (hin : i ≤ n) :
    ∀ a, ∀ x ∈ S.sort i, S.op i a x = x :=
  SlopeSeries.op_trivial hS i hi hin

/-- Conjecture 21 taken literally: the completion of `F` can be heightened to a topological
hypercoppice.  By `higher_operations_trivial` this is only possible with trivial operations from the
fourth on. -/
theorem exists_topological_hypercoppice :
    ∃ S : OperationsCoppice ⊤ (SlopeSeries ℝ), S.IsTopological :=
  ⟨SlopeSeries.degenerate, SlopeSeries.degenerate_isTopological⟩

end Arborescent
