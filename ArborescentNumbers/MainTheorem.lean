module

public import ArborescentNumbers.ClosedSet
public import ArborescentNumbers.Conjecture16
public import ArborescentNumbers.Expansion

/-!
# Conjecture 16 is true

The function represented by a fractional tree has, in logarithmic coordinates, the series
represented by the same tree as asymptotic expansion at `0+`.  Expansions are unique, and trees are
determined by their series; so trees are determined by the functions they represent.
-/

@[expose] public section

namespace Arborescent

open PowerSeries Filter Topology

/-- A function on `ℝ_{>1}` in logarithmic coordinates: `y ↦ ln f(e^y)` for `y > 0`. -/
noncomputable def logCoord (f : PowInvFun) (y : ℝ) : ℝ :=
  if hy : 0 < y then Real.log (f ⟨Real.exp y, Real.one_lt_exp_iff.mpr hy⟩) else 0

theorem logCoord_of_pos (f : PowInvFun) {y : ℝ} (hy : 0 < y) :
    logCoord f y = Real.log (f ⟨Real.exp y, Real.one_lt_exp_iff.mpr hy⟩) := dite_eq_left hy

theorem logCoord_pos (f : PowInvFun) {y : ℝ} (hy : 0 < y) : 0 < logCoord f y := by
  rw [logCoord_of_pos f hy]
  exact Real.log_pos (f _).2

theorem exp_logCoord (f : PowInvFun) {y : ℝ} (hy : 0 < y) :
    Real.exp (logCoord f y) = f ⟨Real.exp y, Real.one_lt_exp_iff.mpr hy⟩ := by
  rw [logCoord_of_pos f hy]
  exact Real.exp_log (zero_lt_one.trans (f _).2)

theorem logCoord_one {y : ℝ} (hy : 0 < y) : logCoord 1 y = y := by
  rw [logCoord_of_pos _ hy, PowInvFun.one_apply, Real.log_exp]

theorem logCoord_mul (f g : PowInvFun) {y : ℝ} (hy : 0 < y) :
    logCoord (f * g) y = logCoord f (logCoord g y) := by
  rw [logCoord_of_pos _ hy, logCoord_of_pos f (logCoord_pos g hy), PowInvFun.mul_apply]
  congr 3
  exact Subtype.ext (exp_logCoord g hy).symm

theorem logCoord_add (f g : PowInvFun) {y : ℝ} (hy : 0 < y) :
    logCoord (f + g) y = logCoord g y * Real.exp (logCoord f y) := by
  rw [exp_logCoord f hy, logCoord_of_pos _ hy, logCoord_of_pos g hy, PowInvFun.add_apply,
    Real.log_rpow (zero_lt_one.trans (g _).2), mul_comm]

theorem logCoord_strictMono (f : PowInvFun) {y z : ℝ} (hy : 0 < y) (hyz : y < z) :
    logCoord f y < logCoord f z := by
  rw [logCoord_of_pos f hy, logCoord_of_pos f (hy.trans hyz)]
  refine Real.log_lt_log (zero_lt_one.trans (f _).2) ?_
  exact f.1.strictMono (Subtype.mk_lt_mk.mpr (Real.exp_lt_exp.mpr hyz))

theorem logCoord_apply_inv (f : PowInvFun) {y : ℝ} (hy : 0 < y) :
    logCoord f (logCoord f⁻¹ y) = y := by
  rw [← logCoord_mul _ _ hy, mul_inv_cancel, logCoord_one hy]

theorem tendsto_logCoord (f : PowInvFun) : Tendsto (logCoord f) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact ha.trans (logCoord_pos f hy)
    · intro a ha
      filter_upwards [Ioo_mem_nhdsGT (logCoord_pos f⁻¹ ha)] with y hy
      have := logCoord_strictMono f hy.1 hy.2
      rwa [logCoord_apply_inv f ha] at this
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact logCoord_pos f hy

/-- The function of a tree has the series of the tree as asymptotic expansion. -/
theorem hasExpansion (t : FracTree) :
    HasExpansion (logCoord (toPowInvFun t)) (FracTree.lift TSeries t).ser := by
  induction t using FracTree.induction with
  | one =>
    rw [CoppiceHom.map_one, CoppiceHom.map_one]
    exact HasExpansion.id.congr fun y hy => (logCoord_one hy).symm
  | add r s hr hs =>
    rw [CoppiceHom.map_add, CoppiceHom.map_add]
    exact (hs.mul (HasExpansion.exp.comp hr (TSeries.zero' _) (tendsto_logCoord _))).congr
      fun y hy => (logCoord_add _ _ hy).symm
  | mul r s hr hs =>
    rw [CoppiceHom.map_mul, CoppiceHom.map_mul]
    exact (hr.comp hs (TSeries.zero' _) (tendsto_logCoord _)).congr
      fun y hy => (logCoord_mul _ _ hy).symm
  | inv r hr =>
    rw [CoppiceHom.map_inv, CoppiceHom.map_inv]
    refine hr.inverse (TSeries.zero' _) (TSeries.one' _) (tendsto_logCoord _)
      (fun y hy => logCoord_apply_inv _ hy) ?_
    rw [← TSeries.ser_mul, inv_mul_cancel, TSeries.ser_one]

/-- Fractional trees are determined by the functions they represent. -/
theorem toPowInvFun_injective : Function.Injective toPowInvFun := by
  intro r s h
  apply FracTree.injective_formal (FracTree.lift TSeries)
  apply TSeries.ext
  have := hasExpansion r
  rw [h] at this
  exact this.unique (hasExpansion s)

/-- **Conjecture 16** of *Arborescent Numbers* is true: the coppice `P°_I` of
power-inverse-iterated functions is isomorphic to the coppice `F` of fractional trees. -/
theorem conjecture16 : Conjecture16 := conjecture16_iff_injective.mpr toPowInvFun_injective

/-- The isomorphism `F ≅ P°_I`, given by the universal homomorphism `π`. -/
noncomputable def fracTreeEquivPowInvFun : FracTree ≃ᶜ PowInvFun :=
  toPowInvFun.toEquiv ⟨toPowInvFun_injective, toPowInvFun_surjective⟩

end Arborescent
