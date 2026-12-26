module

public import ArborescentNumbers.FunctionTopology
public import ArborescentNumbers.MainTheorem
public import ArborescentNumbers.Completion
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Powers as limits of fractional trees

`F` is embedded in the product of `ℝ₊` and the coppice of all increasing bijections of `ℝ_{>1}`: a
tree `t` is mapped to its size `|t|` and the function that it represents (`FracTree.toEval`).

The closure of the image contains all pairs `(r, u ↦ u ^ s)` with `r > 1` and `s > 0`
(`FracTree.mem_evalClosure`).  For the function `u ↦ u ^ s` with `s = e ^ c`, `c ≥ 0`, one takes the
trees `t = [z, …, z]` with `m` entries `z = [1, …, 1]∼` (`n` entries `1`).  The tree `t` has the size
`1 + m / (n + 1)` and represents `u ^ (z(u) ^ m)`, where `z(u) ^ (z(u) ^ n) = u`.  For `n → ∞` the
number `ζ = ln z(u)` satisfies `ζ → 0`, `n ζ → ∞`, and the quotient of these numbers for two
different `u` tends to `1`.  So with `m ≈ c / ζ` the size tends to `1` and `z(u) ^ m` to `e ^ c`.
-/

@[expose] public section

namespace Arborescent

open Filter Topology Set

/-! ### The positive real numbers and products -/

/-- The coppice `ℝ₊` of the positive real numbers. -/
abbrev RPos : Type := {x : ℝ // 0 < x}

instance : IsTopologicalCoppice RPos where
  continuous_mul := ((continuous_subtypeVal.comp continuous_fst).mul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  continuous_inv := (continuous_subtypeVal.inv₀ fun x => x.2.ne').subtype_mk _
  continuous_add := ((continuous_subtypeVal.comp continuous_fst).add
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

theorem RPos.completeSpace_bilateral : @CompleteSpace RPos (bilateralUniformSpace RPos) := by
  refine @CompleteSpace.mk RPos (bilateralUniformSpace RPos) fun {F} hF => ?_
  have hne : F.NeBot := hF.1
  obtain ⟨-, h1, -⟩ := cauchy_bilateral_iff.mp hF
  have h2 : Cauchy (F.map fun x : RPos => Real.log x) := by
    refine ⟨hne.map _, ?_⟩
    rw [uniformity_eq_comap_nhds_zero, ← tendsto_iff_comap, prod_map_map_eq, tendsto_map'_iff]
    have h3 : Tendsto (fun p : RPos × RPos => Real.log ((p.2 * p.1⁻¹ : RPos) : ℝ)) (F ×ˢ F)
        (𝓝 0) := by
      have h4 := (continuous_subtypeVal.tendsto (1 : RPos)).comp h1
      have h5 := (Real.continuousAt_log (one_ne_zero)).tendsto.comp h4
      rwa [Real.log_one] at h5
    refine h3.congr fun p => ?_
    rw [pos_coe_mul, pos_coe_inv, Real.log_mul p.2.2.ne' (inv_ne_zero p.1.2.ne'), Real.log_inv]
    rfl
  obtain ⟨y, hy⟩ := CompleteSpace.complete h2
  refine ⟨⟨Real.exp y, Real.exp_pos y⟩, tendsto_subtype_rng.mpr ?_⟩
  refine ((Real.continuous_exp.tendsto y).comp hy).congr fun x => ?_
  exact Real.exp_log x.2

instance {X Y : Type*} [LcCoppice X] [LcCoppice Y] : LcCoppice (X × Y) where
  right_distrib a b c := Prod.ext (add_mul a.1 b.1 c.1) (add_mul a.2 b.2 c.2)
  add_left_comm a b c :=
    Prod.ext (LcCoppice.add_left_comm a.1 b.1 c.1) (LcCoppice.add_left_comm a.2 b.2 c.2)

instance {X Y : Type*} [LcCoppice X] [LcCoppice Y] [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicalCoppice X] [IsTopologicalCoppice Y] : IsTopologicalCoppice (X × Y) where

/-- Convergence in `ℝ₊ × Ciu`. -/
theorem tendsto_eval_iff {α : Type*} {l : Filter α} {f : α → RPos × Ciu} {p : RPos × Ciu} :
    Tendsto f l (𝓝 p) ↔ Tendsto (fun a => ((f a).1 : ℝ)) l (𝓝 p.1) ∧
      ∀ u : R1, Tendsto (fun a => ((f a).2 u : ℝ)) l (𝓝 (p.2 u)) := by
  rw [Prod.tendsto_iff, tendsto_subtype_rng, Ciu.tendsto_iff]
  simp only [tendsto_subtype_rng]

/-! ### Powers -/

namespace Ciu

theorem strictMono_power (r : RPos) :
    StrictMono fun u : R1 => (⟨(u : ℝ) ^ (r : ℝ), Real.one_lt_rpow u.2 r.2⟩ : R1) :=
  fun u _ h => Real.rpow_lt_rpow (zero_lt_one.trans u.2).le h r.2

/-- The function `u ↦ u ^ r` on `ℝ_{>1}`. -/
noncomputable def power (r : RPos) : Ciu :=
  (strictMono_power r).orderIsoOfRightInverse _
    (fun u => ⟨(u : ℝ) ^ (r : ℝ)⁻¹, Real.one_lt_rpow u.2 (inv_pos.mpr r.2)⟩) fun u =>
      Subtype.ext (Real.rpow_inv_rpow (zero_lt_one.trans u.2).le r.2.ne')

theorem coe_power (r : RPos) (u : R1) : (power r u : ℝ) = (u : ℝ) ^ (r : ℝ) := rfl

theorem power_mul (r s : RPos) : power (r * s) = power r * power s := by
  ext u
  change (u : ℝ) ^ ((r : ℝ) * s) = ((u : ℝ) ^ (s : ℝ)) ^ (r : ℝ)
  rw [mul_comm, Real.rpow_mul (zero_lt_one.trans u.2).le]

theorem power_one : power 1 = 1 := by
  ext u
  exact Real.rpow_one _

theorem power_inv (r : RPos) : power r⁻¹ = (power r)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← power_mul, inv_mul_cancel, power_one]

theorem continuous_power : Continuous power :=
  continuous_iff_continuousAt.mpr fun r => tendsto_iff.mpr fun u => tendsto_subtype_rng.mpr
    (tendsto_const_nhds.rpow (continuous_subtypeVal.tendsto r) (Or.inl (zero_lt_one.trans u.2).ne'))

end Ciu

/-! ### The trees and their functions -/

namespace FracTree

/-- A fractional tree is mapped to its size and to the function that it represents. -/
noncomputable def toEval : FracTree →ᶜ RPos × Ciu := lift _

theorem toEval_fst (t : FracTree) : ((toEval t).1 : ℝ) = ((size t : ℚ) : ℝ) := by
  induction t using FracTree.induction with
  | one => rw [toEval.map_one, size.map_one]; exact Rat.cast_one.symm
  | add r s hr hs =>
    rw [toEval.map_add, size.map_add, Prod.fst_add, pos_coe_add, hr, hs]
    exact (Rat.cast_add _ _).symm
  | mul r s hr hs =>
    rw [toEval.map_mul, size.map_mul, Prod.fst_mul, pos_coe_mul, hr, hs]
    exact (Rat.cast_mul _ _).symm
  | inv r hr =>
    rw [toEval.map_inv, size.map_inv, Prod.fst_inv, pos_coe_inv, hr]
    exact (Rat.cast_inv _).symm

theorem toEval_snd (t : FracTree) : (toEval t).2 = (toPowInvFun t).1 := by
  induction t using FracTree.induction with
  | one => rfl
  | add r s hr hs => rw [toEval.map_add, toPowInvFun.map_add, Prod.snd_add, hr, hs]; rfl
  | mul r s hr hs => rw [toEval.map_mul, toPowInvFun.map_mul, Prod.snd_mul, hr, hs]; rfl
  | inv r hr => rw [toEval.map_inv, toPowInvFun.map_inv, Prod.snd_inv, hr]; rfl

theorem toEval_injective : Function.Injective toEval := fun s t h =>
  toPowInvFun_injective (Subtype.ext (by rw [← toEval_snd, ← toEval_snd, h]))

/-- The tree `[a, …, a]` with `m` entries. -/
def rep (a : FracTree) : ℕ → FracTree
  | 0 => 1
  | m + 1 => a + rep a m

theorem toEval_rep_fst (a : FracTree) (m : ℕ) :
    ((toEval (rep a m)).1 : ℝ) = 1 + m * (toEval a).1 := by
  induction m with
  | zero => rw [rep, toEval.map_one]; simp
  | succ m ih =>
    rw [rep, toEval.map_add, Prod.fst_add, pos_coe_add, ih]
    push_cast
    ring

theorem toEval_rep_snd (a : FracTree) (m : ℕ) (u : R1) :
    ((toEval (rep a m)).2 u : ℝ) = (u : ℝ) ^ (((toEval a).2 u : ℝ) ^ m) := by
  have hu : (0 : ℝ) ≤ u := (zero_lt_one.trans u.2).le
  induction m with
  | zero => rw [rep, toEval.map_one]; simp
  | succ m ih =>
    rw [rep, toEval.map_add, Prod.snd_add, Ciu.add_apply, R1.coe_pow, ih, ← Real.rpow_mul hu,
      pow_succ]

end FracTree

/-! ### The limit -/

section Limit

/-- Let `ζₙ exp (n ζₙ) = L`.  Then `ζₙ → 0`. -/
theorem tendsto_zeta {ζ : ℕ → ℝ} {L : ℝ} (hζ : ∀ n, 0 < ζ n)
    (h : ∀ n, ζ n * Real.exp (n * ζ n) = L) : Tendsto ζ atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt (L / n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat L)
    rwa [Real.sqrt_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun n => (hζ n).le) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hn', ← h n]
  have := Real.add_one_le_exp (n * ζ n)
  nlinarith [hζ n]

/-- Let `ζₙ exp (n ζₙ) = L`.  Then `n ζₙ → ∞`. -/
theorem tendsto_mul_zeta {ζ : ℕ → ℝ} {L : ℝ} (hζ : ∀ n, 0 < ζ n)
    (h : ∀ n, ζ n * Real.exp (n * ζ n) = L) : Tendsto (fun n : ℕ => n * ζ n) atTop atTop := by
  have hL : 0 < L := by rw [← h 0]; exact mul_pos (hζ 0) (Real.exp_pos _)
  have h1 : Tendsto (fun n => (ζ n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_zeta hζ h, Eventually.of_forall hζ⟩)
  refine (Real.tendsto_log_atTop.comp (h1.const_mul_atTop hL)).congr fun n => ?_
  rw [Function.comp_apply, ← h n, mul_comm (ζ n), mul_assoc, mul_inv_cancel₀ (hζ n).ne', mul_one,
    Real.log_exp]

/-- The quotient of two solutions tends to `1`. -/
theorem tendsto_zeta_div {ζ ξ : ℕ → ℝ} {L M : ℝ} (hζ : ∀ n, 0 < ζ n) (hξ : ∀ n, 0 < ξ n)
    (h : ∀ n, ζ n * Real.exp (n * ζ n) = L) (h' : ∀ n, ξ n * Real.exp (n * ξ n) = M) :
    Tendsto (fun n => ζ n / ξ n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => |Real.log L - Real.log M| / (n * ξ n)) atTop (𝓝 0) :=
    (tendsto_mul_zeta hξ h').const_div_atTop _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2 : 0 < n * ξ n := mul_pos hn' (hξ n)
  have h3 : Real.log (ζ n / ξ n) + n * ξ n * (ζ n / ξ n - 1) = Real.log L - Real.log M := by
    rw [← h n, ← h' n, Real.log_mul (hζ n).ne' (Real.exp_pos _).ne',
      Real.log_mul (hξ n).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
      Real.log_div (hζ n).ne' (hξ n).ne']
    have := (hξ n).ne'
    field_simp
    ring
  have h4 : 0 < ζ n / ξ n := div_pos (hζ n) (hξ n)
  rw [Real.norm_eq_abs, le_div_iff₀ h2]
  rcases le_total 1 (ζ n / ξ n) with h5 | h5
  · rw [abs_of_nonneg (sub_nonneg.mpr h5)]
    have := Real.log_nonneg h5
    have := le_abs_self (Real.log L - Real.log M)
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h5)]
    have := Real.log_nonpos h4.le h5
    have := neg_abs_le (Real.log L - Real.log M)
    nlinarith

end Limit

namespace FracTree

/-- The number `ln z`, where `z ^ (z ^ n) = u`. -/
noncomputable def zeta (u : R1) (n : ℕ) : ℝ := Real.log ((toEval (rep 1 n)).2⁻¹ u : R1)

theorem zeta_pos (u : R1) (n : ℕ) : 0 < zeta u n := Real.log_pos (Subtype.prop _)

theorem zeta_eq (u : R1) (n : ℕ) : zeta u n * Real.exp (n * zeta u n) = Real.log u := by
  set z : R1 := (toEval (rep 1 n)).2⁻¹ u with hz
  have h0 : (0 : ℝ) < z := zero_lt_one.trans z.2
  have h1 : (u : ℝ) = (z : ℝ) ^ ((z : ℝ) ^ n) := by
    have h2 := toEval_rep_snd 1 n z
    rw [toEval.map_one] at h2
    refine Eq.trans ?_ h2
    exact congrArg Subtype.val ((toEval (rep 1 n)).2.apply_symm_apply u).symm
  rw [h1, Real.log_rpow h0, zeta, ← hz, mul_comm]
  congr 1
  rw [mul_comm, Real.exp_mul, Real.exp_log h0, Real.rpow_natCast]

/-- The pair `(1, u ↦ u ^ exp c)`, `c ≥ 0`, is a limit of fractional trees. -/
theorem exists_tendsto_power {c : ℝ} (hc : 0 ≤ c) : ∃ t : ℕ → FracTree,
    Tendsto (fun n => toEval (t n)) atTop (𝓝 (1, Ciu.power ⟨Real.exp c, Real.exp_pos c⟩)) := by
  let v : R1 := ⟨2, one_lt_two⟩
  have hv0 := tendsto_zeta (zeta_pos v) (zeta_eq v)
  have hv1 := tendsto_mul_zeta (zeta_pos v) (zeta_eq v)
  let m : ℕ → ℕ := fun n => ⌊c / zeta v n⌋₊
  have hm1 : ∀ n, m n * zeta v n ≤ c := fun n =>
    (le_div_iff₀ (zeta_pos v n)).mp (Nat.floor_le (div_nonneg hc (zeta_pos v n).le))
  have hm2 : ∀ n, c - zeta v n ≤ m n * zeta v n := fun n => by
    have := (Nat.lt_floor_add_one (c / zeta v n)).le
    rw [div_le_iff₀ (zeta_pos v n)] at this
    linarith
  have hm : Tendsto (fun n => m n * zeta v n) atTop (𝓝 c) := by
    have h1 : Tendsto (fun n => c - zeta v n) atTop (𝓝 c) := by
      simpa using tendsto_const_nhds.sub hv0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds hm2 hm1
  refine ⟨fun n => rep (rep 1 n)⁻¹ (m n), tendsto_eval_iff.mpr ⟨?_, fun u => ?_⟩⟩
  · -- the sizes tend to `1`
    have h1 : Tendsto (fun n : ℕ => 1 + c / (n * zeta v n)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hv1.const_div_atTop c)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun n => ?_) ?_
    · rw [toEval_rep_fst]
      have : 0 < ((toEval (rep 1 n)⁻¹).1 : ℝ) := (toEval (rep 1 n)⁻¹).1.2
      change (1 : ℝ) ≤ _
      nlinarith [(Nat.cast_nonneg (m n) : (0 : ℝ) ≤ m n)]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [toEval_rep_fst, toEval.map_inv, Prod.fst_inv, pos_coe_inv, toEval_rep_fst,
        toEval.map_one]
      have h2 : ((1 : RPos × Ciu).1 : ℝ) = 1 := rfl
      rw [h2, mul_one, ← div_eq_mul_inv]
      refine add_le_add le_rfl ?_
      rw [div_le_div_iff₀ (by positivity) (mul_pos hn' (zeta_pos v n))]
      nlinarith [hm1 n, zeta_pos v n]
  · -- the functions tend to `u ^ exp c`
    have h1 : Tendsto (fun n => m n * zeta u n) atTop (𝓝 c) := by
      have h2 := hm.mul (tendsto_zeta_div (zeta_pos u) (zeta_pos v) (zeta_eq u) (zeta_eq v))
      rw [mul_one] at h2
      refine h2.congr fun n => ?_
      have := (zeta_pos v n).ne'
      field_simp
    have h2 := (Real.continuous_exp.tendsto c).comp h1
    refine (tendsto_const_nhds.rpow h2 (Or.inl (zero_lt_one.trans u.2).ne')).congr fun n => ?_
    rw [toEval_rep_snd, toEval.map_inv, Prod.snd_inv]
    congr 1
    have h0 : (0 : ℝ) < ((toEval (rep 1 n)).2⁻¹ u : R1) := zero_lt_one.trans (Subtype.prop _)
    rw [Function.comp_apply, mul_comm, Real.exp_mul, zeta, Real.exp_log h0, Real.rpow_natCast]

/-! ### The closure of `F` -/

/-- The closure of the image of `F`. -/
noncomputable def evalClosure : Subgroup (RPos × Ciu) :=
  (MonoidHom.mk' toEval toEval.map_mul).range.topologicalClosure

theorem isClosed_evalClosure : IsClosed (evalClosure : Set (RPos × Ciu)) :=
  Subgroup.isClosed_topologicalClosure _

theorem coe_evalClosure : (evalClosure : Set (RPos × Ciu)) = closure (range toEval) := rfl

theorem toEval_mem (t : FracTree) : toEval t ∈ evalClosure := subset_closure ⟨t, rfl⟩

theorem add_mem_evalClosure {a b : RPos × Ciu} (ha : a ∈ evalClosure) (hb : b ∈ evalClosure) :
    a + b ∈ evalClosure := by
  refine map_mem_closure₂ continuous_add ha hb ?_
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  exact ⟨s + t, toEval.map_add s t⟩

/-- The closure contains all `(1, u ↦ u ^ r)`. -/
theorem one_power_mem (r : RPos) : ((1, Ciu.power r) : RPos × Ciu) ∈ evalClosure := by
  have key : ∀ r : RPos, 1 ≤ (r : ℝ) → ((1, Ciu.power r) : RPos × Ciu) ∈ evalClosure := by
    intro r hr
    obtain ⟨t, ht⟩ := exists_tendsto_power (Real.log_nonneg hr)
    have h1 : (⟨Real.exp (Real.log r), Real.exp_pos _⟩ : RPos) = r :=
      Subtype.ext (Real.exp_log r.2)
    rw [h1] at ht
    exact isClosed_evalClosure.mem_of_tendsto ht (Eventually.of_forall fun n => toEval_mem _)
  rcases le_total 1 (r : ℝ) with h | h
  · exact key r h
  · have h1 := inv_mem (key r⁻¹ (by rw [pos_coe_inv]; exact (one_le_inv₀ r.2).mpr h))
    have h2 : ((1, Ciu.power r⁻¹) : RPos × Ciu)⁻¹ = (1, Ciu.power r) := by
      rw [Prod.inv_mk, inv_one, Ciu.power_inv, inv_inv]
    rwa [h2] at h1

/-- The closure contains `(|t| + 1, id)` for all fractional trees `t`: it is the limit of
`(1, u ↦ u ^ r) t ⊕ 1` for `r → 0`. -/
theorem size_add_one_mem (t : FracTree) :
    (((toEval t).1 + 1, 1) : RPos × Ciu) ∈ evalClosure := by
  let r : ℕ → RPos := fun n => ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have h1 : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine isClosed_evalClosure.mem_of_tendsto (b := atTop)
    (f := fun n => (1, Ciu.power (r n)) * toEval t + 1) ?_ (Eventually.of_forall fun n =>
      add_mem_evalClosure (mul_mem (one_power_mem _) (toEval_mem t)) (one_mem _))
  refine tendsto_eval_iff.mpr ⟨?_, fun u => ?_⟩
  · have h2 : ∀ n, ((1, Ciu.power (r n)) * toEval t + 1).1 = (toEval t).1 + 1 := fun n => by
      rw [Prod.fst_add, Prod.fst_mul, one_mul, Prod.fst_one]
    simp only [h2]
    exact tendsto_const_nhds
  · have hu := (zero_lt_one.trans u.2).ne'
    have hf := (zero_lt_one.trans ((toEval t).2 u).2).ne'
    have h2 := tendsto_const_nhds (x := (u : ℝ)) (f := atTop (α := ℕ)) |>.rpow
      ((tendsto_const_nhds (x := ((toEval t).2 u : ℝ))).rpow h1 (Or.inl hf)) (Or.inl hu)
    rw [Real.rpow_zero, Real.rpow_one] at h2
    exact h2

/-- The closure contains `(r, id)` for `r > 1`. -/
theorem size_mem {r : RPos} (hr : 1 < (r : ℝ)) : ((r, 1) : RPos × Ciu) ∈ evalClosure := by
  obtain ⟨q, -, hq, hq'⟩ := Real.exists_seq_rat_strictAnti_tendsto ((r : ℝ) - 1)
  have hq0 : ∀ n, 0 < q n := fun n => by
    have := hq n
    exact_mod_cast (sub_pos.mpr hr).trans this
  choose t ht using fun n => size_surjective ⟨q n, hq0 n⟩
  refine isClosed_evalClosure.mem_of_tendsto (b := atTop)
    (f := fun n => ((toEval (t n)).1 + 1, 1)) ?_
    (Eventually.of_forall fun n => size_add_one_mem _)
  refine tendsto_eval_iff.mpr ⟨?_, fun u => tendsto_const_nhds⟩
  have h1 := hq'.add_const 1
  rw [sub_add_cancel] at h1
  refine h1.congr fun n => ?_
  rw [pos_coe_add, toEval_fst, ht]
  rfl

/-- The closure of `F` contains `(r, u ↦ u ^ s)` for `r > 1` and `s > 0`. -/
theorem mem_evalClosure {r : RPos} (hr : 1 < (r : ℝ)) (s : RPos) :
    ((r, Ciu.power s) : RPos × Ciu) ∈ evalClosure := by
  have h := mul_mem (size_mem hr) (one_power_mem s)
  rwa [Prod.mk_mul_mk, mul_one, one_mul] at h

end FracTree

end Arborescent
