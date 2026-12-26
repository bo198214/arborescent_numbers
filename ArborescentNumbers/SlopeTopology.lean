module

public import ArborescentNumbers.SlopeSeries
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.Order.Field

/-!
# The topology of the slope series

`SlopeSeries ℝ` carries the topology of convergence of all coefficients.  With this topology it is a
connected Hausdorff topological coppice (Definition 41 of the thesis) that is complete with respect
to the bilateral uniformity of Section 8 of the thesis, and even with respect to the right
uniformity.  The slope is a continuous homomorphism to the positive real numbers.
-/

@[expose] public section

namespace Arborescent

open PowerSeries Filter Topology

/-- Definition 41: a **topological coppice** is a coppice with a topology for which all operations
are continuous. -/
class IsTopologicalCoppice (X : Type*) [TopologicalSpace X] [Coppice X] : Prop extends
    IsTopologicalGroup X, ContinuousAdd X

/-! ### Convergence of coefficients -/

/-- The coefficients of index `< N` converge. -/
def CoeffTendsto {α : Type*} (N : ℕ) (l : Filter α) (f : α → ℝ⟦X⟧) (φ : ℝ⟦X⟧) : Prop :=
  ∀ k < N, Tendsto (fun a => coeff k (f a)) l (𝓝 (coeff k φ))

/-- The coefficients of a composition are finite sums. -/
theorem coeff_subst_range {f g : ℝ⟦X⟧} (hg : constantCoeff g = 0) (n : ℕ) :
    coeff n (f.subst g) = ∑ d ∈ Finset.range (n + 1), coeff d f * coeff n (g ^ d) := by
  rw [coeff_subst' (hasSubst_of_zero hg)]
  refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hdn
  apply hd
  have h1 : coeff n (g ^ d) = 0 :=
    X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) d) n (by omega)
  change coeff d f • coeff n (g ^ d) = 0
  rw [h1, smul_zero]

namespace CoeffTendsto

variable {α : Type*} {N : ℕ} {l : Filter α} {f g : α → ℝ⟦X⟧} {φ ψ : ℝ⟦X⟧}

theorem const (φ : ℝ⟦X⟧) : CoeffTendsto N l (fun _ => φ) φ := fun _ _ => tendsto_const_nhds

theorem add (hf : CoeffTendsto N l f φ) (hg : CoeffTendsto N l g ψ) :
    CoeffTendsto N l (fun a => f a + g a) (φ + ψ) := fun k hk => by
  simp only [map_add]
  exact (hf k hk).add (hg k hk)

theorem sub (hf : CoeffTendsto N l f φ) (hg : CoeffTendsto N l g ψ) :
    CoeffTendsto N l (fun a => f a - g a) (φ - ψ) := fun k hk => by
  simp only [map_sub]
  exact (hf k hk).sub (hg k hk)

theorem mul (hf : CoeffTendsto N l f φ) (hg : CoeffTendsto N l g ψ) :
    CoeffTendsto N l (fun a => f a * g a) (φ * ψ) := fun k hk => by
  simp only [coeff_mul]
  refine tendsto_finsetSum _ fun p hp => ?_
  have := Finset.mem_antidiagonal.mp hp
  exact (hf p.1 (by omega)).mul (hg p.2 (by omega))

theorem pow (hf : CoeffTendsto N l f φ) (d : ℕ) :
    CoeffTendsto N l (fun a => f a ^ d) (φ ^ d) := by
  induction d with
  | zero => simpa using const 1
  | succ d ih => simpa only [pow_succ] using ih.mul hf

/-- For series without constant term, the `n`-th coefficient of a proper power depends only on the
coefficients of index `< n`. -/
theorem coeff_pow (hf : CoeffTendsto N l f φ) (h0 : ∀ a, constantCoeff (f a) = 0)
    (h0' : constantCoeff φ = 0) {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun a => coeff N (f a ^ d)) l (𝓝 (coeff N (φ ^ d))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [pow_succ _ (d + 1), coeff_mul]
  refine tendsto_finsetSum _ fun p hp => ?_
  have hp := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 = 0
  · simp only [h1, coeff_zero_eq_constantCoeff_apply, map_pow, h0, h0', zero_pow d.succ_ne_zero,
      zero_mul]
    exact tendsto_const_nhds
  · by_cases h2 : p.2 = 0
    · simp only [h2, coeff_zero_eq_constantCoeff_apply, h0, h0', mul_zero]
      exact tendsto_const_nhds
    · exact (hf.pow (d + 1) p.1 (by omega)).mul (hf p.2 (by omega))

theorem subst (hf : CoeffTendsto N l f φ) (hg : CoeffTendsto N l g ψ)
    (h0 : ∀ a, constantCoeff (g a) = 0) (h0' : constantCoeff ψ = 0) :
    CoeffTendsto N l (fun a => (f a).subst (g a)) (φ.subst ψ) := fun k hk => by
  simp only [coeff_subst_range h0', coeff_subst_range (h0 _)]
  refine tendsto_finsetSum _ fun d hd => ?_
  have := Finset.mem_range.mp hd
  exact (hf d (by omega)).mul (hg.pow d k hk)

theorem expS (hf : CoeffTendsto N l f φ) (h0 : ∀ a, constantCoeff (f a) = 0)
    (h0' : constantCoeff φ = 0) : CoeffTendsto N l (fun a => expS (f a)) (expS φ) :=
  (const _).subst hf h0 h0'

end CoeffTendsto

/-- Splitting off the linear part of the outer series in a composition. -/
theorem coeff_subst_split {f g : ℝ⟦X⟧} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    {n : ℕ} (hn : 1 ≤ n) : coeff n (f.subst g) =
      coeff 1 f * coeff n g + ∑ d ∈ Finset.Ico 2 (n + 1), coeff d f * coeff n (g ^ d) := by
  rw [coeff_subst_range hg, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.sum_eq_sum_Ico_succ_bot (by omega), coeff_zero_eq_constantCoeff_apply, hf, zero_mul,
    zero_add, zero_add, pow_one]

namespace SlopeSeries

/-- The topology of convergence of all coefficients. -/
noncomputable instance : TopologicalSpace (SlopeSeries ℝ) :=
  .induced (fun φ (n : ℕ) => coeff n φ.ser) inferInstance

theorem isInducing_coeff :
    IsInducing fun (φ : SlopeSeries ℝ) (n : ℕ) => coeff n φ.ser := ⟨rfl⟩

theorem injective_coeff :
    Function.Injective fun (φ : SlopeSeries ℝ) (n : ℕ) => coeff n φ.ser := fun _ _ h =>
  SlopeSeries.ext (PowerSeries.ext fun n => congrFun h n)

/-- Convergence of slope series is convergence of all coefficients. -/
theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → SlopeSeries ℝ} {φ : SlopeSeries ℝ} :
    Tendsto f l (𝓝 φ) ↔ ∀ N, CoeffTendsto N l (fun a => (f a).ser) φ.ser := by
  rw [isInducing_coeff.tendsto_nhds_iff, tendsto_pi_nhds]
  exact ⟨fun h N k _ => h k, fun h n => h (n + 1) n n.lt_succ_self⟩

theorem continuous_coeff (n : ℕ) : Continuous fun φ : SlopeSeries ℝ => coeff n φ.ser :=
  (continuous_apply n).comp isInducing_coeff.continuous

instance : T2Space (SlopeSeries ℝ) :=
  T2Space.of_injective_continuous injective_coeff isInducing_coeff.continuous

/-- Convergence of inverses, up to a given order. -/
theorem coeffTendsto_inv {α : Type*} {l : Filter α} {f : α → SlopeSeries ℝ} {φ : SlopeSeries ℝ}
    (h : ∀ N, CoeffTendsto N l (fun a => (f a).ser) φ.ser) (N : ℕ) :
    CoeffTendsto N l (fun a => (f a)⁻¹.ser) φ⁻¹.ser := by
  have key : ∀ χ : SlopeSeries ℝ, ∀ n, 1 ≤ n → coeff n χ⁻¹.ser = (coeff n (X : ℝ⟦X⟧) -
      ∑ d ∈ Finset.Ico 2 (n + 1), coeff d χ.ser * coeff n (χ⁻¹.ser ^ d)) / coeff 1 χ.ser := by
    intro χ n hn
    have h1 := coeff_subst_split χ.zero' χ⁻¹.zero' hn
    rw [← ser_mul, mul_inv_cancel, ser_one] at h1
    rw [h1, add_sub_cancel_right, mul_div_cancel_left₀ _ χ.pos'.ne']
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih k hk
    · rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp only [coeff_zero_eq_constantCoeff_apply, zero']
        exact tendsto_const_nhds
      · simp only [key _ k hk1]
        refine (tendsto_const_nhds.sub (tendsto_finsetSum _ fun d hd => ?_)).div
          (h 2 1 (by norm_num)) φ.pos'.ne'
        have hd := Finset.mem_Ico.mp hd
        exact (h (k + 1) d hd.2).mul
          (ih.coeff_pow (fun a => (f a)⁻¹.zero') φ⁻¹.zero' hd.1)

/-- The slope series form a topological coppice. -/
instance : IsTopologicalCoppice (SlopeSeries ℝ) where
  continuous_mul := continuous_iff_continuousAt.mpr fun p => tendsto_iff.mpr fun N =>
    (tendsto_iff.mp continuous_fst.continuousAt N).subst
      (tendsto_iff.mp continuous_snd.continuousAt N) (fun q => q.2.zero') p.2.zero'
  continuous_inv := continuous_iff_continuousAt.mpr fun _ => tendsto_iff.mpr fun N =>
    coeffTendsto_inv (tendsto_iff.mp continuous_id.continuousAt) N
  continuous_add := continuous_iff_continuousAt.mpr fun p => tendsto_iff.mpr fun N =>
    (tendsto_iff.mp continuous_snd.continuousAt N).add
      (((tendsto_iff.mp continuous_fst.continuousAt N).expS (fun q => q.1.zero') p.1.zero').sub
        (.const 1))

/-- The slope is continuous. -/
theorem continuous_slope : Continuous (slope : SlopeSeries ℝ → {x : ℝ // 0 < x}) :=
  (continuous_coeff 1).subtype_mk _

/-- The slope series form a connected space. -/
instance : ConnectedSpace (SlopeSeries ℝ) := by
  have hrange : (fun (φ : SlopeSeries ℝ) (n : ℕ) => coeff n φ.ser) '' Set.univ =
      {a : ℕ → ℝ | a 0 = 0 ∧ 0 < a 1} := by
    ext a
    constructor
    · rintro ⟨φ, _, rfl⟩
      exact ⟨by simpa using φ.zero', φ.pos'⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨PowerSeries.mk a, by simpa using h0, by simpa using h1⟩, trivial, by
        funext n; exact coeff_mk _ _⟩
  have hconv : Convex ℝ {a : ℕ → ℝ | a 0 = 0 ∧ 0 < a 1} := by
    rintro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ s t hs ht hst
    refine ⟨by simp [ha0, hb0], ?_⟩
    change 0 < s * a 1 + t * b 1
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst
      rw [hst]; linarith
    · have := mul_pos hs ha1
      have := mul_nonneg ht hb1.le
      linarith
  have hpre : IsPreconnected (Set.univ : Set (SlopeSeries ℝ)) := by
    rw [← isInducing_coeff.isPreconnected_image, hrange]
    exact hconv.isPreconnected
  exact { isPreconnected_univ := hpre, toNonempty := ⟨1⟩ }

/-! ### Completeness -/

/-- A filter of real numbers on which `y - z x → 0`, `z → 1` is a Cauchy filter. -/
theorem cauchy_of_tendsto {α : Type*} {F : Filter α} [F.NeBot] {u : α → ℝ} {z : α × α → ℝ}
    (hz : Tendsto z (F ×ˢ F) (𝓝 1))
    (h : Tendsto (fun p : α × α => u p.2 - z p * u p.1) (F ×ˢ F) (𝓝 0)) :
    ∃ c, Tendsto u F (𝓝 c) := by
  -- `u` is bounded on a set of `F`
  have h1 : ∀ᶠ p in F ×ˢ F, |u p.2 - z p * u p.1| < 1 ∧ |z p| < 2 := by
    have h2 := h.abs
    have h3 := hz.abs
    rw [abs_zero] at h2
    rw [abs_one] at h3
    exact (h2.eventually_lt_const one_pos).and (h3.eventually_lt_const one_lt_two)
  obtain ⟨A, hA, hAp⟩ := eventually_prod_self_iff'.mp h1
  obtain ⟨x, hx⟩ := F.nonempty_of_mem hA
  have hbd : ∀ y ∈ A, |u y| ≤ 1 + 2 * |u x| := by
    intro y hy
    obtain ⟨h2, h3⟩ := hAp x hx y hy
    have h4 : |z (x, y) * u x| ≤ 2 * |u x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h3.le (abs_nonneg _)
    have h5 := abs_sub_abs_le_abs_sub (u y) (z (x, y) * u x)
    simp only at h2
    linarith
  -- hence `u y - u x → 0`
  have h2 : Tendsto (fun p : α × α => (z p - 1) * u p.1) (F ×ˢ F) (𝓝 0) := by
    have h3 : Tendsto (fun p => z p - 1) (F ×ˢ F) (𝓝 0) := by
      simpa using hz.sub_const 1
    refine h3.zero_mul_isBoundedUnder_le ⟨1 + 2 * |u x|, ?_⟩
    rw [eventually_map]
    exact (eventually_of_mem hA hbd).prod_inl F
  have h3 : Tendsto (fun p : α × α => u p.2 - u p.1) (F ×ˢ F) (𝓝 0) := by
    have := h.add h2
    rw [add_zero] at this
    exact this.congr fun p => by ring
  have hC : Cauchy (map u F) := by
    refine ⟨inferInstance, ?_⟩
    rw [prod_map_map_eq, Metric.uniformity_eq_comap_nhds_zero, ← tendsto_iff_comap, tendsto_map'_iff]
    have h4 := h3.abs
    rw [abs_zero] at h4
    refine h4.congr fun p => ?_
    simp only [Function.comp_apply]
    rw [dist_comm, Real.dist_eq]
  exact cauchy_map_iff_exists_tendsto.mp hC

/-- The slope series are complete with respect to the right uniformity. -/
theorem completeSpace_right :
    @CompleteSpace (SlopeSeries ℝ) (IsTopologicalGroup.rightUniformSpace _) := by
  let := IsTopologicalGroup.rightUniformSpace (SlopeSeries ℝ)
  refine ⟨fun {F} hF => ?_⟩
  have := hF.1
  -- along `F × F`, the quotient `p.2 * p.1⁻¹` tends to `1`
  have hz : Tendsto (fun p : SlopeSeries ℝ × SlopeSeries ℝ => p.2 * p.1⁻¹) (F ×ˢ F) (𝓝 1) :=
    tendsto_iff_comap.mpr hF.2
  have hz := tendsto_iff.mp hz
  have hz1 : Tendsto (fun p : SlopeSeries ℝ × SlopeSeries ℝ => coeff 1 (p.2 * p.1⁻¹).ser)
      (F ×ˢ F) (𝓝 1) := by
    have := hz 2 1 (by norm_num)
    rwa [ser_one, coeff_one_X] at this
  -- all coefficients converge
  have key : ∀ N, ∃ c : ℕ → ℝ, ∀ k < N, Tendsto (fun φ : SlopeSeries ℝ => coeff k φ.ser) F
      (𝓝 (c k)) := by
    intro N
    induction N with
    | zero => exact ⟨0, fun k hk => by omega⟩
    | succ N ih =>
      obtain ⟨c, hc⟩ := ih
      suffices h : ∃ a, Tendsto (fun φ : SlopeSeries ℝ => coeff N φ.ser) F (𝓝 a) by
        obtain ⟨a, ha⟩ := h
        refine ⟨fun k => if k = N then a else c k, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · simpa [hk.ne] using hc k hk
        · simpa using ha
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact ⟨0, by simp only [coeff_zero_eq_constantCoeff_apply, zero']; exact tendsto_const_nhds⟩
      · -- the limit of the coefficients of index `< N`
        let χ : ℝ⟦X⟧ := PowerSeries.mk fun k => if k = 0 then 0 else c k
        have hχ0 : constantCoeff χ = 0 := by simp [χ, ← coeff_zero_eq_constantCoeff_apply]
        have hχ : CoeffTendsto N F (fun φ : SlopeSeries ℝ => φ.ser) χ := by
          intro k hk
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp only [coeff_zero_eq_constantCoeff_apply, zero', hχ0]
            exact tendsto_const_nhds
          · simpa [χ, hk0.ne'] using hc k hk
        have hχ' : CoeffTendsto N (F ×ˢ F)
            (fun p : SlopeSeries ℝ × SlopeSeries ℝ => p.1.ser) χ :=
          fun k hk => (hχ k hk).comp tendsto_fst
        refine cauchy_of_tendsto hz1 ?_
        have h1 : ∀ p : SlopeSeries ℝ × SlopeSeries ℝ,
            coeff N p.2.ser - coeff 1 (p.2 * p.1⁻¹).ser * coeff N p.1.ser =
              ∑ d ∈ Finset.Ico 2 (N + 1), coeff d (p.2 * p.1⁻¹).ser * coeff N (p.1.ser ^ d) := by
          intro p
          have h2 := coeff_subst_split (p.2 * p.1⁻¹).zero' p.1.zero' hN
          rw [← ser_mul, inv_mul_cancel_right] at h2
          rw [h2, add_sub_cancel_left]
        simp only [h1]
        have h2 : (0 : ℝ) = ∑ d ∈ Finset.Ico 2 (N + 1), 0 * coeff N (χ ^ d) := by simp
        rw [h2]
        refine tendsto_finsetSum _ fun d hd => ?_
        have hd := Finset.mem_Ico.mp hd
        have h3 := hz (d + 1) d d.lt_succ_self
        rw [ser_one, coeff_X, ite_eq_right (by omega : ¬ d = 1)] at h3
        exact h3.mul (hχ'.coeff_pow (fun p => p.1.zero') hχ0 hd.1)
  choose c hc using fun k => key (k + 1)
  have hc : ∀ k, Tendsto (fun φ : SlopeSeries ℝ => coeff k φ.ser) F (𝓝 (c k k)) :=
    fun k => hc k k k.lt_succ_self
  -- the limit of the slopes is positive
  have hpos : 0 < c 1 1 := by
    have h1 : ∀ᶠ p in F ×ˢ F, (1 / 2 : ℝ) < coeff 1 (p.2 * p.1⁻¹).ser :=
      hz1.eventually_const_lt (by norm_num)
    obtain ⟨A, hA, hAp⟩ := eventually_prod_self_iff'.mp h1
    obtain ⟨x, hx⟩ := F.nonempty_of_mem hA
    have h2 : ∀ y ∈ A, 1 / 2 * coeff 1 x.ser ≤ coeff 1 y.ser := by
      intro y hy
      have h3 := coeff_one_subst (φ := (y * x⁻¹).ser) x.zero'
      rw [← ser_mul, inv_mul_cancel_right] at h3
      rw [h3]
      exact mul_le_mul_of_nonneg_right (hAp x hx y hy).le x.pos'.le
    have h3 := ge_of_tendsto (hc 1) (eventually_of_mem hA h2)
    have := x.pos'
    linarith
  have h0 : c 0 0 = 0 := by
    refine tendsto_nhds_unique (hc 0) ?_
    simp only [coeff_zero_eq_constantCoeff_apply, zero']
    exact tendsto_const_nhds
  refine ⟨⟨PowerSeries.mk fun k => c k k, by simpa using h0, by simpa using hpos⟩, ?_⟩
  refine tendsto_id'.mp (tendsto_iff.mpr fun N k _ => ?_)
  simpa using hc k

/-- The bilateral uniformity of a topological group. -/
@[instance_reducible] def _root_.Arborescent.bilateralUniformSpace (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] : UniformSpace G :=
  (IsTopologicalGroup.rightUniformSpace G ⊓ IsTopologicalGroup.leftUniformSpace G).replaceTopology
    (by rw [UniformSpace.toTopologicalSpace_inf]; exact (inf_idem _).symm)

/-- The slope series are complete with respect to the bilateral uniformity. -/
theorem completeSpace_bilateral :
    @CompleteSpace (SlopeSeries ℝ) (bilateralUniformSpace _) := by
  let := bilateralUniformSpace (SlopeSeries ℝ)
  refine ⟨fun {F} hF => ?_⟩
  have h : @Cauchy _ (IsTopologicalGroup.rightUniformSpace _) F := ⟨hF.1, hF.2.trans inf_le_left⟩
  exact (@CompleteSpace.complete _ (IsTopologicalGroup.rightUniformSpace _)
    completeSpace_right F h)

end SlopeSeries

end Arborescent
