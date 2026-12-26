module

public import ArborescentNumbers.SlopeDense
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.IntervalCases

/-!
# Real powers of slope series

Every `x : SlopeSeries ℝ` lies on a one-parameter group `t ↦ x ^ t`.  It is the flow of a formal
vector field `v = v₁ X + v₂ X² + ⋯`, i.e. the solution of `∂ₜ y = v ∘ y`, `y₀ = X`.  This is a
triangular system for the coefficients of `y` that is solved by integrals, so the flow is continuous
in `v` and `t`.  The coefficient of index `n` of the flow at time `1` is a positive multiple of `vₙ`
plus a term in `v₁, …, vₙ₋₁`; so the time-`1` map has a continuous inverse, the logarithm.
-/

@[expose] public section

namespace Arborescent

open PowerSeries Filter Topology

/-- Coefficients of proper powers only depend on lower coefficients. -/
theorem coeff_pow_congr {n : ℕ} {f g : ℝ⟦X⟧} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (h : ∀ k < n, coeff k f = coeff k g) {d : ℕ} (hd : 2 ≤ d) :
    coeff n (f ^ d) = coeff n (g ^ d) :=
  tendsto_const_nhds_iff.mp
    ((SlopeSeries.coeffTendsto_const_iff.mpr h).coeff_pow (fun _ => hf) hg hd)

namespace SlopeSeries

/-- The part of the coefficient of index `n` of `v ∘ g` that comes from `v₂, v₃, …`. -/
noncomputable def lowerPart (n : ℕ) (v : ℕ → ℝ) (g : ℝ⟦X⟧) : ℝ :=
  ∑ d ∈ Finset.Ico 2 (n + 1), v d * coeff n (g ^ d)

theorem lowerPart_congr {n : ℕ} (v : ℕ → ℝ) {f g : ℝ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) (h : ∀ k < n, coeff k f = coeff k g) :
    lowerPart n v f = lowerPart n v g :=
  Finset.sum_congr rfl fun _ hd => by
    rw [coeff_pow_congr hf hg h (Finset.mem_Ico.mp hd).1]

/-- The coefficients of the flow of the vector field `v₁ X + v₂ X² + ⋯`. -/
noncomputable def flowCoeff (n : ℕ) (v : ℕ → ℝ) (t : ℝ) : ℝ :=
  if n = 0 then 0 else Real.exp (v 1 * t) * ((if n = 1 then 1 else 0) +
    ∫ τ in (0 : ℝ)..t, Real.exp (-(v 1 * τ)) *
      lowerPart n v (PowerSeries.mk fun k => if _h : k < n then flowCoeff k v τ else 0))
termination_by n

theorem flowCoeff_zero (v : ℕ → ℝ) (t : ℝ) : flowCoeff 0 v t = 0 := by
  rw [flowCoeff, ite_eq_left rfl]

theorem constantCoeff_mk_flowCoeff (v : ℕ → ℝ) (t : ℝ) :
    constantCoeff (PowerSeries.mk fun n => flowCoeff n v t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, flowCoeff_zero]

theorem flowCoeff_eq {n : ℕ} (hn : 1 ≤ n) (v : ℕ → ℝ) (t : ℝ) : flowCoeff n v t =
    Real.exp (v 1 * t) * ((if n = 1 then 1 else 0) + ∫ τ in (0 : ℝ)..t, Real.exp (-(v 1 * τ)) *
      lowerPart n v (PowerSeries.mk fun k => flowCoeff k v τ)) := by
  rw [flowCoeff, ite_eq_right (by omega)]
  congr 2
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [lowerPart_congr v ?_ (constantCoeff_mk_flowCoeff v τ) ?_]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, dite_eq_left (by omega), flowCoeff_zero]
  · intro k hk
    rw [coeff_mk, coeff_mk, dite_eq_left hk]

theorem flowCoeff_one (v : ℕ → ℝ) (t : ℝ) : flowCoeff 1 v t = Real.exp (v 1 * t) := by
  rw [flowCoeff_eq le_rfl]
  simp [lowerPart]

/-- The flow of the vector field `v₁ X + v₂ X² + ⋯`. -/
noncomputable def flow (v : ℕ → ℝ) (t : ℝ) : SlopeSeries ℝ :=
  ⟨PowerSeries.mk fun n => flowCoeff n v t, constantCoeff_mk_flowCoeff v t, by
    rw [coeff_mk, flowCoeff_one]; exact Real.exp_pos _⟩

theorem coeff_flow (n : ℕ) (v : ℕ → ℝ) (t : ℝ) : coeff n (flow v t).ser = flowCoeff n v t := by
  change coeff n (PowerSeries.mk fun n => flowCoeff n v t) = _
  rw [coeff_mk]

theorem coeff_flow_eq {n : ℕ} (hn : 1 ≤ n) (v : ℕ → ℝ) (t : ℝ) : coeff n (flow v t).ser =
    Real.exp (v 1 * t) * ((if n = 1 then 1 else 0) +
      ∫ τ in (0 : ℝ)..t, Real.exp (-(v 1 * τ)) * lowerPart n v (flow v τ).ser) := by
  rw [coeff_flow, flowCoeff_eq hn]; rfl

theorem coeff_one_flow (v : ℕ → ℝ) (t : ℝ) : coeff 1 (flow v t).ser = Real.exp (v 1 * t) := by
  rw [coeff_flow, flowCoeff_one]

/-- `lowerPart` is continuous along series whose lower coefficients are continuous. -/
theorem continuous_lowerPart {α : Type*} [TopologicalSpace α] {n : ℕ} {v : α → ℕ → ℝ}
    {f : α → SlopeSeries ℝ} (hv : Continuous v)
    (hf : ∀ k < n, Continuous fun a => coeff k (f a).ser) :
    Continuous fun a => lowerPart n (v a) (f a).ser := by
  refine continuous_finsetSum _ fun d hd => ((continuous_apply d).comp hv).mul ?_
  refine continuous_iff_continuousAt.mpr fun a => ?_
  exact CoeffTendsto.coeff_pow (fun k hk => (hf k hk).continuousAt) (fun a => (f a).zero')
    (f a).zero' (Finset.mem_Ico.mp hd).1

theorem continuous_coeff_flow (n : ℕ) :
    Continuous fun p : (ℕ → ℝ) × ℝ => coeff n (flow p.1 p.2).ser := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [coeff_zero_ser]; exact continuous_const
    · simp only [coeff_flow_eq hn]
      have h1 : Continuous fun p : (ℕ → ℝ) × ℝ => p.1 1 := (continuous_apply 1).comp continuous_fst
      refine (Real.continuous_exp.comp (h1.mul continuous_snd)).mul (continuous_const.add ?_)
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (p : (ℕ → ℝ) × ℝ) τ => Real.exp (-(p.1 1 * τ)) *
          lowerPart n p.1 (flow p.1 τ).ser) ?_ continuous_snd
      have h2 : Continuous fun q : ((ℕ → ℝ) × ℝ) × ℝ => (q.1.1, q.2) :=
        (continuous_fst.comp continuous_fst).prodMk continuous_snd
      exact (Real.continuous_exp.comp ((h1.comp continuous_fst).mul continuous_snd).neg).mul
        (continuous_lowerPart (continuous_fst.comp continuous_fst)
          fun k hk => (ih k hk).comp h2)

/-- The flow depends continuously on the vector field and on the time. -/
theorem continuous_flow : Continuous fun p : (ℕ → ℝ) × ℝ => flow p.1 p.2 :=
  isInducing_coeff.continuous_iff.mpr (continuous_pi continuous_coeff_flow)

/-! ### The differential equation -/

/-- The series `v₁ X + v₂ X² + ⋯`. -/
noncomputable def field (v : ℕ → ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else v n

theorem constantCoeff_field (v : ℕ → ℝ) : constantCoeff (field v) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, field, coeff_mk, ite_eq_left rfl]

theorem coeff_field_subst {n : ℕ} (hn : 1 ≤ n) (v : ℕ → ℝ) {g : ℝ⟦X⟧} (hg : constantCoeff g = 0) :
    coeff n ((field v).subst g) = v 1 * coeff n g + lowerPart n v g := by
  rw [coeff_subst_split (constantCoeff_field v) hg hn, field, coeff_mk, ite_eq_right one_ne_zero]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [coeff_mk, ite_eq_right (by have := (Finset.mem_Ico.mp hd).1; omega)]

/-- `f` solves the differential equation `f' = v ∘ f`. -/
def IsSolution (v : ℕ → ℝ) (f : ℝ → SlopeSeries ℝ) : Prop :=
  ∀ n t, HasDerivAt (fun t => coeff n (f t).ser) (coeff n ((field v).subst (f t).ser)) t

theorem isSolution_flow (v : ℕ → ℝ) : IsSolution v (flow v) := by
  intro n t
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [coeff_zero_ser]
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_subst' (flow v t).zero',
      constantCoeff_field]
    exact hasDerivAt_const _ _
  · rw [coeff_field_subst hn v (flow v t).zero']
    simp only [coeff_flow_eq hn]
    have hc : Continuous fun τ => Real.exp (-(v 1 * τ)) * lowerPart n v (flow v τ).ser := by
      refine (by fun_prop : Continuous fun τ => Real.exp (-(v 1 * τ))).mul
        (continuous_lowerPart continuous_const fun k _ => ?_)
      exact (continuous_coeff_flow k).comp (continuous_const.prodMk continuous_id)
    have h1 := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add
      (if n = 1 then (1 : ℝ) else 0)
    have h2 : HasDerivAt (fun t => Real.exp (v 1 * t)) (Real.exp (v 1 * t) * (v 1 * 1)) t :=
      ((hasDerivAt_id t).const_mul (v 1)).exp
    refine (h2.mul h1).congr_deriv ?_
    have h3 : Real.exp (v 1 * t) * Real.exp (-(v 1 * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (lowerPart n v (flow v t).ser) * h3

/-- Solutions are determined by their initial value. -/
theorem IsSolution.eq {v : ℕ → ℝ} {f g : ℝ → SlopeSeries ℝ} (hf : IsSolution v f)
    (hg : IsSolution v g) (h0 : f 0 = g 0) (t : ℝ) : f t = g t := by
  suffices h : ∀ n t, coeff n (f t).ser = coeff n (g t).ser from
    SlopeSeries.ext (PowerSeries.ext fun n => h n t)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_ser, coeff_zero_ser]
    have h1 : ∀ s, HasDerivAt
        (fun s => Real.exp (-(v 1 * s)) * (coeff n (f s).ser - coeff n (g s).ser)) 0 s := by
      intro s
      have h2 : HasDerivAt (fun s => Real.exp (-(v 1 * s)))
          (Real.exp (-(v 1 * s)) * -(v 1 * 1)) s :=
        ((hasDerivAt_id s).const_mul (v 1)).neg.exp
      refine (h2.mul ((hf n s).sub (hg n s))).congr_deriv ?_
      rw [coeff_field_subst hn v (f s).zero', coeff_field_subst hn v (g s).zero',
        lowerPart_congr v (f s).zero' (g s).zero' fun k hk => ih k hk s, Pi.sub_apply]
      ring
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) t 0
    simp only [h0, sub_self, mul_zero] at h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (Real.exp_pos _).ne')

theorem flow_zero (v : ℕ → ℝ) : flow v 0 = 1 := by
  refine SlopeSeries.ext (PowerSeries.ext fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_zero_ser, coeff_zero_ser]
  · rw [coeff_flow_eq hn, intervalIntegral.integral_same, mul_zero, Real.exp_zero, ser_one,
      coeff_X, add_zero, one_mul]

theorem flow_add (v : ℕ → ℝ) (s t : ℝ) : flow v (s + t) = flow v s * flow v t := by
  refine IsSolution.eq (v := v) (f := fun s => flow v (s + t)) (g := fun s => flow v s * flow v t)
    (fun n s => ?_) (fun n s => ?_) ?_ s
  · exact (isSolution_flow v n (s + t)).comp_add_const s t
  · have hB := (flow v t).zero'
    have h1 : (field v).subst (flow v s * flow v t).ser =
        PowerSeries.subst (flow v t).ser ((field v).subst (flow v s).ser) := by
      rw [ser_mul]
      exact (subst_comp_subst_apply (flow v s).hasSubst (flow v t).hasSubst (field v)).symm
    rw [h1, coeff_subst_range hB]
    have h2 : ∀ s, coeff n (flow v s * flow v t).ser = ∑ d ∈ Finset.range (n + 1),
        coeff d (flow v s).ser * coeff n ((flow v t).ser ^ d) := fun s => by
      rw [ser_mul, coeff_subst_range hB]
    simp only [h2]
    exact HasDerivAt.fun_sum fun d _ => (isSolution_flow v d s).mul_const _
  · simp only [zero_add, flow_zero, one_mul]

theorem flow_smul (v : ℕ → ℝ) (r t : ℝ) : flow (r • v) t = flow v (r * t) := by
  refine IsSolution.eq (isSolution_flow (r • v)) (g := fun t => flow v (r * t)) (fun n t => ?_) ?_ t
  · have h1 := (isSolution_flow v n (r * t)).comp t ((hasDerivAt_id t).const_mul r)
    refine h1.congr_deriv ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_subst' (flow v (r * t)).zero',
        constantCoeff_field, zero_mul]
    · rw [coeff_field_subst hn _ (flow v (r * t)).zero',
        coeff_field_subst hn _ (flow v (r * t)).zero']
      simp only [lowerPart, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring
  · simp only [mul_zero, flow_zero]

/-! ### The logarithm -/

/-- The factor of `vₙ` in the coefficient of index `n` of the flow at time `1`. -/
noncomputable def factor (n : ℕ) (ℓ : ℝ) : ℝ :=
  Real.exp ℓ * ∫ τ in (0 : ℝ)..1, Real.exp (-(ℓ * τ)) * Real.exp (ℓ * τ) ^ n

theorem factor_pos (n : ℕ) (ℓ : ℝ) : 0 < factor n ℓ := by
  refine mul_pos (Real.exp_pos _) (intervalIntegral.intervalIntegral_pos_of_pos ?_
    (fun τ => by positivity) one_pos)
  exact (by fun_prop : Continuous fun τ => Real.exp (-(ℓ * τ)) * Real.exp (ℓ * τ) ^ n)
    |>.intervalIntegrable _ _

theorem continuous_factor (n : ℕ) : Continuous (factor n) := by
  refine Real.continuous_exp.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ℓ τ => Real.exp (-(ℓ * τ)) * Real.exp (ℓ * τ) ^ n) ?_ 0 1)
  simp only [Function.uncurry_def]
  fun_prop

/-- The flow only depends on lower coefficients of the vector field. -/
theorem coeff_flow_congr {v w : ℕ → ℝ} {n : ℕ} (h : ∀ k, 1 ≤ k → k ≤ n → v k = w k) (t : ℝ) :
    coeff n (flow v t).ser = coeff n (flow w t).ser := by
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_ser, coeff_zero_ser]
    · rw [coeff_flow_eq hn, coeff_flow_eq hn, h 1 le_rfl hn]
      congr 2
      refine intervalIntegral.integral_congr fun τ _ => ?_
      rw [lowerPart_congr v (flow v τ).zero' (flow w τ).zero' fun k hk =>
        ih k hk (fun j hj hjk => h j hj (by omega)) τ]
      congr 1
      exact Finset.sum_congr rfl fun d hd => by
        have := Finset.mem_Ico.mp hd
        rw [h d (by omega) (by omega)]

/-- The vector field `v` without the coefficients of index `≥ n`. -/
def cut (n : ℕ) (v : ℕ → ℝ) : ℕ → ℝ := fun k => if k < n then v k else 0

theorem coeff_flow_cut {n : ℕ} (hn : 2 ≤ n) (v : ℕ → ℝ) : coeff n (flow v 1).ser =
    coeff n (flow (cut n v) 1).ser + v n * factor n (v 1) := by
  have h1 : cut n v 1 = v 1 := ite_eq_left (by omega)
  have hint : ∀ w : ℕ → ℝ, IntervalIntegrable
      (fun τ => Real.exp (-(w 1 * τ)) * lowerPart n w (flow w τ).ser) MeasureTheory.volume 0 1 := by
    intro w
    refine Continuous.intervalIntegrable ?_ _ _
    refine (by fun_prop : Continuous fun τ => Real.exp (-(w 1 * τ))).mul
      (continuous_lowerPart continuous_const fun k _ => ?_)
    exact (continuous_coeff_flow k).comp (continuous_const.prodMk continuous_id)
  have h2 : ∀ τ : ℝ, Real.exp (-(v 1 * τ)) * lowerPart n v (flow v τ).ser =
      Real.exp (-(cut n v 1 * τ)) * lowerPart n (cut n v) (flow (cut n v) τ).ser +
        v n * (Real.exp (-(v 1 * τ)) * Real.exp (v 1 * τ) ^ n) := by
    intro τ
    have h3 : lowerPart n (cut n v) (flow (cut n v) τ).ser =
        lowerPart n (cut n v) (flow v τ).ser :=
      lowerPart_congr _ (flow _ τ).zero' (flow _ τ).zero' fun k hk =>
        coeff_flow_congr (fun j _ hj => ite_eq_left (by omega)) τ
    have h4 : lowerPart n v (flow v τ).ser = lowerPart n (cut n v) (flow v τ).ser +
        v n * Real.exp (v 1 * τ) ^ n := by
      rw [lowerPart, lowerPart, Finset.sum_Ico_succ_top hn, Finset.sum_Ico_succ_top hn,
        coeff_pow_self (flow v τ).zero', coeff_one_flow]
      have h5 : cut n v n = 0 := ite_eq_right (lt_irrefl n)
      rw [h5, zero_mul, add_zero]
      congr 1
      exact Finset.sum_congr rfl fun d hd => by
        rw [cut, ite_eq_left (Finset.mem_Ico.mp hd).2]
    rw [h3, h4, h1]
    ring
  rw [coeff_flow_eq (by omega), coeff_flow_eq (by omega),
    intervalIntegral.integral_congr fun τ _ => h2 τ, intervalIntegral.integral_add (hint _) ?_,
    intervalIntegral.integral_const_mul, h1, factor, mul_one]
  · ring
  · exact (by fun_prop : Continuous fun τ => v n * (Real.exp (-(v 1 * τ)) *
      Real.exp (v 1 * τ) ^ n)).intervalIntegrable _ _

/-- The coefficients of the vector field whose flow at time `1` is `x`. -/
noncomputable def logCoeff (n : ℕ) (x : SlopeSeries ℝ) : ℝ :=
  if n = 0 then 0 else if n = 1 then Real.log (coeff 1 x.ser) else
    (coeff n x.ser - coeff n (flow (fun k => if _h : k < n then logCoeff k x else 0) 1).ser) /
      factor n (Real.log (coeff 1 x.ser))
termination_by n

/-- The vector field whose flow at time `1` is `x`. -/
noncomputable def logField (x : SlopeSeries ℝ) : ℕ → ℝ := fun n => logCoeff n x

theorem logField_zero (x : SlopeSeries ℝ) : logField x 0 = 0 := by
  rw [logField, logCoeff, ite_eq_left rfl]

theorem logField_one (x : SlopeSeries ℝ) : logField x 1 = Real.log (coeff 1 x.ser) := by
  rw [logField, logCoeff, ite_eq_right one_ne_zero, ite_eq_left rfl]

theorem logField_eq {n : ℕ} (hn : 2 ≤ n) (x : SlopeSeries ℝ) : logField x n =
    (coeff n x.ser - coeff n (flow (cut n (logField x)) 1).ser) / factor n (logField x 1) := by
  rw [logField_one, logField, logCoeff, ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

/-- The flow of the logarithm of `x` at time `1` is `x`. -/
theorem flow_logField (x : SlopeSeries ℝ) : flow (logField x) 1 = x := by
  refine SlopeSeries.ext (PowerSeries.ext fun n => ?_)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [coeff_zero_ser, coeff_zero_ser]
    · rw [coeff_one_flow, mul_one, logField_one, Real.exp_log x.pos']
  · rw [coeff_flow_cut hn, logField_eq hn, div_mul_cancel₀ _ (factor_pos _ _).ne',
      add_sub_cancel]

/-- A vector field is determined by its flow at time `1`. -/
theorem eq_of_flow_eq {v w : ℕ → ℝ} (h0 : v 0 = w 0) (h : flow v 1 = flow w 1) : v = w := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · exact h0
      · have h1 := congrArg (fun x : SlopeSeries ℝ => coeff 1 x.ser) h
        simpa only [coeff_one_flow, mul_one, Real.exp_eq_exp] using h1
    · have h1 : coeff n (flow v 1).ser = coeff n (flow w 1).ser := by rw [h]
      have h2 : cut n v = cut n w := by
        funext k
        simp only [cut]
        split_ifs with hk
        · exact ih k hk
        · rfl
      rw [coeff_flow_cut hn v, coeff_flow_cut hn w, h2, ih 1 (by omega)] at h1
      exact mul_right_cancel₀ (factor_pos _ _).ne' (add_left_cancel h1)

theorem continuous_logField : Continuous logField := by
  refine continuous_pi fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hlog : Continuous fun x : SlopeSeries ℝ => logField x 1 := by
      simp only [logField_one]
      exact (continuous_coeff 1).log fun x => x.pos'.ne'
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp only [logField_zero]; exact continuous_const
      · exact hlog
    · rw [funext fun x => logField_eq hn x]
      refine ((continuous_coeff n).sub ((continuous_coeff n).comp (continuous_flow.comp
        ((continuous_pi fun k => ?_).prodMk continuous_const)))).div
        ((continuous_factor n).comp hlog) fun x => (factor_pos _ _).ne'
      change Continuous fun x => if k < n then logField x k else 0
      split_ifs with hk
      · exact ih k hk
      · exact continuous_const

/-! ### Real powers -/

/-- The real power `x ^ t` of a slope series. -/
noncomputable def rpow (x : SlopeSeries ℝ) (t : ℝ) : SlopeSeries ℝ := flow (logField x) t

theorem rpow_one (x : SlopeSeries ℝ) : rpow x 1 = x := flow_logField x

theorem rpow_zero (x : SlopeSeries ℝ) : rpow x 0 = 1 := flow_zero _

theorem rpow_add (x : SlopeSeries ℝ) (s t : ℝ) : rpow x (s + t) = rpow x s * rpow x t :=
  flow_add _ _ _

theorem logField_rpow (x : SlopeSeries ℝ) (s : ℝ) : logField (rpow x s) = s • logField x := by
  refine eq_of_flow_eq ?_ ?_
  · rw [logField_zero, Pi.smul_apply, logField_zero, smul_zero]
  · rw [flow_logField, flow_smul, mul_one, rpow]

theorem rpow_mul (x : SlopeSeries ℝ) (s t : ℝ) : rpow x (s * t) = rpow (rpow x s) t := by
  rw [rpow, rpow, logField_rpow, flow_smul]

/-- `x ^ t` is continuous in `x` and `t`. -/
theorem continuous_rpow : Continuous fun p : SlopeSeries ℝ × ℝ => rpow p.1 p.2 :=
  continuous_flow.comp ((continuous_logField.comp continuous_fst).prodMk continuous_snd)

theorem rpow_natCast (x : SlopeSeries ℝ) (n : ℕ) : rpow x n = x ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, rpow_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, rpow_add, ih, rpow_one, pow_succ]

/-- The slope of a power is the power of the slope. -/
theorem coeff_one_rpow (x : SlopeSeries ℝ) (t : ℝ) :
    coeff 1 (rpow x t).ser = coeff 1 x.ser ^ t := by
  rw [rpow, coeff_one_flow, logField_one, Real.rpow_def_of_pos x.pos']

end SlopeSeries

end Arborescent
