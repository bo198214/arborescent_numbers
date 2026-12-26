module

public import ArborescentNumbers.FormalSeries
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Asymptotic expansions at `0+`

`HasExpansion F φ` says that the real function `F` has the formal power series `φ ∈ ℚ⟦X⟧` as
asymptotic expansion for `y → 0+`: for every `n`, `F` agrees with a polynomial congruent to `φ`
modulo `X ^ n` up to an error `O(y ^ n)`.  Expansions are unique and compatible with sums,
products, compositions and the exponential function.
-/

@[expose] public section

namespace Arborescent

open PowerSeries Asymptotics Filter Topology

/-- `F` has the asymptotic expansion `φ` at `0+`. -/
def HasExpansion (F : ℝ → ℝ) (φ : ℚ⟦X⟧) : Prop :=
  ∀ n : ℕ, ∃ p : Polynomial ℚ, (X : ℚ⟦X⟧) ^ n ∣ φ - (p : ℚ⟦X⟧) ∧
    (fun y => F y - Polynomial.aeval y p) =O[𝓝[>] 0] fun y => y ^ n

theorem X_pow_dvd_coe {p : Polynomial ℚ} {n : ℕ} :
    (X : ℚ⟦X⟧) ^ n ∣ (p : ℚ⟦X⟧) ↔ (Polynomial.X : Polynomial ℚ) ^ n ∣ p := by
  rw [X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_coe]

theorem isBigO_one_poly (p : Polynomial ℚ) :
    (fun y : ℝ => Polynomial.aeval y p) =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
  (((Polynomial.continuous_aeval p).tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ

theorem isBigO_poly {p : Polynomial ℚ} {n : ℕ} (h : (X : ℚ⟦X⟧) ^ n ∣ (p : ℚ⟦X⟧)) :
    (fun y : ℝ => Polynomial.aeval y p) =O[𝓝[>] 0] fun y => y ^ n := by
  obtain ⟨q, rfl⟩ := X_pow_dvd_coe.mp h
  have := (isBigO_refl (fun y : ℝ => y ^ n) (𝓝[>] 0)).mul (isBigO_one_poly q)
  simpa using this

theorem dvd_of_isBigO {n : ℕ} : ∀ {p : Polynomial ℚ},
    (fun y : ℝ => Polynomial.aeval y p) =O[𝓝[>] 0] (fun y => y ^ n) →
    (Polynomial.X : Polynomial ℚ) ^ n ∣ p := by
  induction n with
  | zero => intro p _; simp
  | succ n ih =>
    intro p hp
    have h1 : Tendsto (fun y : ℝ => y ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun y : ℝ => y ^ (n + 1)) (𝓝 0) (𝓝 (0 ^ (n + 1))) :=
        (continuous_pow (n + 1)).tendsto 0
      rw [zero_pow (Nat.succ_ne_zero n)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := hp.trans_tendsto h1
    have h3 : Tendsto (fun y : ℝ => Polynomial.aeval y p) (𝓝[>] 0)
        (𝓝 (Polynomial.aeval (0 : ℝ) p)) :=
      ((Polynomial.continuous_aeval p).tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 := tendsto_nhds_unique h3 h2
    have h5 : p.coeff 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_aeval_zero'] at h4
      simpa using h4
    obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr h5
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih ?_)
    have h6 := (isBigO_refl (fun y : ℝ => y⁻¹) (𝓝[>] 0)).mul hp
    refine (h6.congr' ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy : y ≠ 0 := ne_of_gt hy
      simp [hy]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy : y ≠ 0 := ne_of_gt hy
      rw [pow_succ']
      field_simp

namespace HasExpansion

variable {F G : ℝ → ℝ} {φ ψ : ℚ⟦X⟧}

/-- The polynomial may be replaced by any congruent one. -/
theorem isBigO (h : HasExpansion F φ) {n : ℕ} {p : Polynomial ℚ}
    (hp : (X : ℚ⟦X⟧) ^ n ∣ φ - (p : ℚ⟦X⟧)) :
    (fun y => F y - Polynomial.aeval y p) =O[𝓝[>] 0] fun y => y ^ n := by
  obtain ⟨q, hq, h1⟩ := h n
  have h2 : (X : ℚ⟦X⟧) ^ n ∣ ((q - p : Polynomial ℚ) : ℚ⟦X⟧) := by
    have := dvd_sub hp hq
    rw [sub_sub_sub_cancel_left] at this
    simpa using this
  refine (h1.add (isBigO_poly h2)).congr_left fun y => ?_
  rw [map_sub]
  ring

/-- Expansions are unique. -/
theorem unique (hφ : HasExpansion F φ) (hψ : HasExpansion F ψ) : φ = ψ := by
  ext n
  obtain ⟨p, hp, h1⟩ := hφ (n + 1)
  obtain ⟨q, hq, h2⟩ := hψ (n + 1)
  have h3 : (Polynomial.X : Polynomial ℚ) ^ (n + 1) ∣ q - p := by
    refine dvd_of_isBigO ((h1.sub h2).congr_left fun y => ?_)
    rw [map_sub]
    ring
  have h4 : (X : ℚ⟦X⟧) ^ (n + 1) ∣ φ - ψ := by
    have h5 := X_pow_dvd_coe.mpr h3
    rw [Polynomial.coe_sub] at h5
    have := dvd_sub (dvd_sub hp hq) h5
    ring_nf at this ⊢
    exact this
  have := X_pow_dvd_iff.mp h4 n (Nat.lt_succ_self n)
  rw [map_sub] at this
  exact sub_eq_zero.mp this

theorem congr (h : HasExpansion F φ) (hFG : ∀ y, 0 < y → F y = G y) : HasExpansion G φ := by
  intro n
  obtain ⟨p, hp, h1⟩ := h n
  refine ⟨p, hp, h1.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [hFG y hy]

theorem poly (p : Polynomial ℚ) : HasExpansion (fun y => Polynomial.aeval y p) (p : ℚ⟦X⟧) :=
  fun n => ⟨p, by simp, by simpa using isBigO_zero _ _⟩

theorem id : HasExpansion (fun y => y) X := by simpa using poly Polynomial.X

theorem const (q : ℚ) : HasExpansion (fun _ => (q : ℝ)) (C q) := by
  simpa using poly (Polynomial.C q)

theorem add (hF : HasExpansion F φ) (hG : HasExpansion G ψ) :
    HasExpansion (fun y => F y + G y) (φ + ψ) := by
  intro n
  obtain ⟨p, hp, h1⟩ := hF n
  obtain ⟨q, hq, h2⟩ := hG n
  refine ⟨p + q, ?_, (h1.add h2).congr_left fun y => ?_⟩
  · have := dvd_add hp hq
    rw [Polynomial.coe_add]
    ring_nf at this ⊢
    exact this
  · rw [map_add]; ring

theorem isBigO_one (hF : HasExpansion F φ) : F =O[𝓝[>] 0] fun _ => (1 : ℝ) := by
  obtain ⟨p, _, h1⟩ := hF 0
  simp only [pow_zero] at h1
  exact (h1.add (isBigO_one_poly p)).congr_left fun y => by ring

theorem mul (hF : HasExpansion F φ) (hG : HasExpansion G ψ) :
    HasExpansion (fun y => F y * G y) (φ * ψ) := by
  intro n
  obtain ⟨p, hp, h1⟩ := hF n
  obtain ⟨q, hq, h2⟩ := hG n
  refine ⟨p * q, ?_, ?_⟩
  · have := dvd_add (dvd_mul_of_dvd_left hp ψ) (dvd_mul_of_dvd_right hq (p : ℚ⟦X⟧))
    rw [Polynomial.coe_mul]
    ring_nf at this ⊢
    exact this
  · have h3 := h1.mul hG.isBigO_one
    have h4 := (isBigO_one_poly p).mul h2
    simp only [mul_one, one_mul] at h3 h4
    refine (h3.add h4).congr_left fun y => ?_
    rw [map_mul]; ring

/-- Polynomials of functions with an expansion. -/
theorem aeval (hF : HasExpansion F φ) (p : Polynomial ℚ) :
    HasExpansion (fun y => Polynomial.aeval (F y) p) (Polynomial.aeval φ p) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using const a
  | add p q hp hq => simpa using hp.add hq
  | monomial n a h =>
    have := h.mul hF
    simp only [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X] at this ⊢
    exact this

/-- A function whose expansion has no constant term is `O(y)`. -/
theorem isBigO_self (hF : HasExpansion F φ) (h0 : constantCoeff φ = 0) :
    F =O[𝓝[>] 0] fun y => y := by
  have := hF.isBigO (n := 1) (p := 0) (by simpa [X_dvd_iff] using h0)
  simpa using this

/-- Expansions can be composed. -/
theorem comp (hG : HasExpansion G ψ) (hF : HasExpansion F φ) (h0 : constantCoeff φ = 0)
    (hlim : Tendsto F (𝓝[>] 0) (𝓝[>] 0)) :
    HasExpansion (fun y => G (F y)) (ψ.subst φ) := by
  intro n
  have hφ := hasSubst_of_zero h0
  obtain ⟨p, ⟨r, hr⟩, h1⟩ := hG n
  obtain ⟨q, hq, h2⟩ := hF.aeval p n
  refine ⟨q, ?_, ?_⟩
  · have h3 : (X : ℚ⟦X⟧) ^ n ∣ ψ.subst φ - Polynomial.aeval φ p := by
      rw [← subst_coe hφ, ← subst_sub hφ, hr, subst_mul hφ, subst_pow hφ, subst_X hφ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) n) _
    have := dvd_add h3 hq
    ring_nf at this ⊢
    exact this
  · have h3 := (h1.comp_tendsto hlim).trans ((hF.isBigO_self h0).pow n)
    refine (h3.add h2).congr_left fun y => ?_
    simp only [Function.comp_apply]
    ring

theorem exp : HasExpansion Real.exp (PowerSeries.exp ℚ) := by
  intro n
  refine ⟨trunc n (PowerSeries.exp ℚ), ?_, ?_⟩
  · rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hm, sub_self]
  · refine ((Real.exp_sub_sum_range_isBigO_pow n).mono nhdsWithin_le_nhds).congr_left fun y => ?_
    congr 1
    rw [trunc_apply, map_sum, Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.aeval_monomial, coeff_exp]
    simp
    ring

/-- The inverse function has the inverse series as expansion. -/
theorem inverse (hF : HasExpansion F φ) (h0 : constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (hGlim : Tendsto G (𝓝[>] 0) (𝓝[>] 0))
    (hFG : ∀ y, 0 < y → F (G y) = y) (hψ : ψ.subst φ = X) : HasExpansion G ψ := by
  -- `G y = O(y)`
  have hG : G =O[𝓝[>] 0] fun y => y := by
    have h2 : (fun y => F y - y) =O[𝓝[>] 0] fun y => y ^ 2 := by
      have := hF.isBigO (n := 2) (p := Polynomial.X) (by
        rw [X_pow_dvd_iff]
        intro m hm
        interval_cases m
        · simp [h0]
        · simp [h1])
      simpa using this
    have h3 : (fun y => F y - y) =o[𝓝[>] 0] fun y => y := by
      refine h2.trans_isLittleO ?_
      have : (fun y : ℝ => y ^ 2) =o[𝓝 0] fun y => y ^ 1 := isLittleO_pow_pow (by norm_num)
      simp only [pow_one] at this
      exact this.mono nhdsWithin_le_nhds
    have h4 : (fun y => y) =O[𝓝[>] 0] F := h3.right_isBigO_add.congr_right fun y => by ring
    refine (h4.comp_tendsto hGlim).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hFG y hy
  intro n
  obtain ⟨p, ⟨r, hr⟩, -⟩ : ∃ p : Polynomial ℚ, (X : ℚ⟦X⟧) ^ n ∣ ψ - (p : ℚ⟦X⟧) ∧ True := by
    refine ⟨trunc n ψ, ?_, trivial⟩
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hm, sub_self]
  refine ⟨p, ⟨r, hr⟩, ?_⟩
  have hφ := hasSubst_of_zero h0
  have h3 : (X : ℚ⟦X⟧) ^ n ∣ Polynomial.aeval φ p - ((Polynomial.X : Polynomial ℚ) : ℚ⟦X⟧) := by
    have e : Polynomial.aeval φ p - ((Polynomial.X : Polynomial ℚ) : ℚ⟦X⟧) =
        -(ψ - (p : ℚ⟦X⟧)).subst φ := by
      rw [subst_sub hφ, hψ, subst_coe hφ, Polynomial.coe_X, neg_sub]
    rw [e, dvd_neg, hr, subst_mul hφ, subst_pow hφ, subst_X hφ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) n) _
  have h4 := (hF.aeval p).isBigO h3
  have h5 := (h4.comp_tendsto hGlim).trans (hG.pow n)
  refine h5.neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Function.comp_apply, hFG y hy, Polynomial.aeval_X]
  ring

theorem sub (hF : HasExpansion F φ) (hG : HasExpansion G ψ) :
    HasExpansion (fun y => F y - G y) (φ - ψ) := by
  have h := hF.add ((const (-1)).mul hG)
  have e : φ + C (-1) * ψ = φ - ψ := by rw [map_neg, map_one]; ring
  rw [e] at h
  exact h.congr fun y _ => by push_cast; ring

/-- The sign of a function near `0+` is the sign of the first nonzero coefficient. -/
theorem eventually_pos (hF : HasExpansion F φ) {n : ℕ} (h0 : ∀ m < n, coeff m φ = 0)
    (hn : 0 < coeff n φ) : ∀ᶠ y in 𝓝[>] 0, 0 < F y := by
  set c : ℚ := coeff n φ with hc
  have hcR : (0 : ℝ) < c := by exact_mod_cast hn
  have h1 := hF.isBigO (n := n + 1) (p := Polynomial.monomial n c) (by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_monomial]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · rw [h0 m hm, Finsupp.single_eq_of_ne (ne_of_lt hm), sub_zero]
    · rw [Finsupp.single_eq_same, ← hc, sub_self])
  have h2 : (fun y : ℝ => y ^ (n + 1)) =o[𝓝[>] 0] fun y => y ^ n :=
    (isLittleO_pow_pow n.lt_succ_self).mono nhdsWithin_le_nhds
  filter_upwards [(h1.trans_isLittleO h2).def (half_pos hcR), self_mem_nhdsWithin] with y hy hy0
  have hyn : (0 : ℝ) < y ^ n := pow_pos hy0 n
  rw [Polynomial.aeval_monomial, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hyn] at hy
  have h3 := (abs_le.mp hy).1
  have h4 : (algebraMap ℚ ℝ) c = (c : ℝ) := rfl
  rw [h4] at h3
  nlinarith [mul_pos hcR hyn]

/-- Two functions with different expansions are comparable near `0+`. -/
theorem eventually_lt_or_lt (hF : HasExpansion F φ) (hG : HasExpansion G ψ) (h : φ ≠ ψ) :
    (∀ᶠ y in 𝓝[>] 0, F y < G y) ∨ ∀ᶠ y in 𝓝[>] 0, G y < F y := by
  classical
  have hex : ∃ n, coeff n φ ≠ coeff n ψ := by
    by_contra hcon
    push Not at hcon
    exact h (PowerSeries.ext hcon)
  have hmin : ∀ m < Nat.find hex, coeff m φ = coeff m ψ := fun m hm =>
    not_not.mp (Nat.find_min hex hm)
  rcases lt_or_gt_of_ne (Nat.find_spec hex) with hlt | hlt
  · left
    refine ((hG.sub hF).eventually_pos (n := Nat.find hex) (fun m hm => ?_) ?_).mono
      fun y hy => sub_pos.mp hy
    · rw [map_sub, hmin m hm, sub_self]
    · rw [map_sub]; exact sub_pos.mpr hlt
  · right
    refine ((hF.sub hG).eventually_pos (n := Nat.find hex) (fun m hm => ?_) ?_).mono
      fun y hy => sub_pos.mp hy
    · rw [map_sub, hmin m hm, sub_self]
    · rw [map_sub]; exact sub_pos.mpr hlt

end HasExpansion

end Arborescent
