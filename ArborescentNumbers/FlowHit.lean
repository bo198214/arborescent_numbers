module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Rolle's theorem along the orbits of a vector field

Let `ξ` be a vector field, and let `G` be a function whose derivative along `ξ` has the sign of a
function `h`.  Consider points `p` with `G p = 0` and `h p > ε`.  Follow the orbit of `p` until `h`
has decreased to `ε` or a given compact set `{ρ ≤ R}` is left; one of these happens, because `G`
grows at least linearly before.  The points reached in this way are different for different `p`:
if two of them agree, the points `p` are on the same orbit, and `G` is strictly increasing between
them, but it vanishes at both.

So the zeros of `G` with `h > ε` on a common level set of first integrals of `ξ` are not more than the
points of this level set with `h = ε` or `ρ = R` (`exists_hit`).  This replaces Rolle's theorem on the
components of the level set in Khovanskii's argument.
-/

@[expose] public section

namespace Arborescent

open Set Metric Filter Topology
open scoped NNReal

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `γ` solves `γ' = ξ(γ)` on `[0, T]`. -/
def IsOrbit (ξ : E → E) (T : ℝ) (γ : ℝ → E) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (ξ (γ t)) (Icc 0 T) t

theorem IsOrbit.continuousOn {ξ : E → E} {T : ℝ} {γ : ℝ → E} (h : IsOrbit ξ T γ) :
    ContinuousOn γ (Icc 0 T) := fun t ht => (h t ht).continuousWithinAt

/-- A bounded Lipschitz vector field has solutions on every interval `[0, T]`. -/
theorem exists_isOrbit [CompleteSpace E] {ξ : E → E} {K L : ℝ≥0} (hK : LipschitzWith K ξ)
    (hL : ∀ x, ‖ξ x‖ ≤ L) {T : ℝ} (hT : 0 ≤ T) (p : E) : ∃ γ, γ 0 = p ∧ IsOrbit ξ T γ := by
  have h : IsPicardLindelof (fun _ => ξ) (tmin := 0) (tmax := T) ⟨0, le_rfl, hT⟩ p
      (L * ⟨T, hT⟩) 0 L K :=
    { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => hL x
      mul_max_le := by
        simp only [sub_zero, sub_self, max_eq_left hT, NNReal.coe_zero]
        exact le_rfl }
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Two orbits that meet are equal up to a shift of the time. -/
theorem IsOrbit.eq_of_eq {ξ : E → E} {K : ℝ≥0} (hK : LipschitzWith K ξ) {T : ℝ} {γ δ : ℝ → E}
    (hγ : IsOrbit ξ T γ) (hδ : IsOrbit ξ T δ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (h : γ s = δ t) : γ 0 = δ (t - s) := by
  have hsub : ∀ u ∈ Icc 0 s, u + (t - s) ∈ Icc 0 T := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hc : ContinuousOn (fun u => δ (u + (t - s))) (Icc 0 s) :=
    hδ.continuousOn.comp (by fun_prop) hsub
  have key := ODE_solution_unique_of_mem_Icc_left (v := fun _ => ξ) (K := K) (s := fun _ => univ)
    (f := γ) (g := fun u => δ (u + (t - s))) (a := 0) (b := s)
    (fun _ _ => hK.lipschitzOnWith) (hγ.continuousOn.mono (Icc_subset_Icc le_rfl (hst.trans ht)))
    (fun u hu => ?_) (fun _ _ => trivial) hc (fun u hu => ?_) (fun _ _ => trivial) (by
      rw [h]; congr 1; ring)
  · simpa using key ⟨le_rfl, hs⟩
  · refine (hγ u ⟨hu.1.le, by linarith [hu.2]⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (Ioc_mem_nhdsLE hu.1)
      fun x hx => ⟨hx.1.le, by linarith [hx.2, hu.2]⟩
  · have h1 := hδ (u + (t - s)) (hsub u ⟨hu.1.le, hu.2⟩)
    have h2 : HasDerivWithinAt (fun x => x + (t - s)) 1 (Icc 0 s) u :=
      (hasDerivAt_id u).add_const (t - s) |>.hasDerivWithinAt
    have h3 := h1.scomp u h2 hsub
    rw [one_smul] at h3
    refine h3.mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (Ioc_mem_nhdsLE hu.1) fun x hx => ⟨hx.1.le, by linarith [hx.2, hu.2]⟩

end Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A `C¹` vector field can be changed outside a compact set such that it is bounded and Lipschitz. -/
theorem exists_cutoff {ξ : E → E} (hξ : ContDiff ℝ 1 ξ) {S : Set E} (hS : IsCompact S) :
    ∃ (ξ' : E → E) (χ : E → ℝ) (K L : ℝ≥0), LipschitzWith K ξ' ∧ (∀ x, ‖ξ' x‖ ≤ L) ∧
      (∀ x, ξ' x = χ x • ξ x) ∧ ∀ x ∈ S, χ x = 1 := by
  obtain ⟨r, hr0, hr⟩ := hS.isBounded.subset_closedBall_lt 0 (0 : E)
  let f : ContDiffBump (0 : E) := ⟨r, r + 1, hr0, by linarith⟩
  have h1 : ContDiff ℝ 1 fun x => f x • ξ x := f.contDiff.smul hξ
  have h2 : HasCompactSupport fun x => f x • ξ x := f.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := h1.lipschitzWith_of_hasCompactSupport h2 one_ne_zero
  obtain ⟨C, hC⟩ := h2.exists_bound_of_continuous h1.continuous
  refine ⟨_, f, K, C.toNNReal, hK, fun x => (hC x).trans (Real.le_coe_toNNReal C), fun x => rfl,
    fun x hx => f.one_of_mem_closedBall (hr hx)⟩

/-- **Rolle's theorem along orbits.**  Let `G' ξ = w h` with `w > 0`, and let `{ρ ≤ R}` be compact.
There is an injective map `Q` on the set of all `p` with `G p = 0`, `h p > ε` and `ρ p < R` such that
`h (Q p) = ε` or `ρ (Q p) = R`, and every first integral of `ξ` has the same value at `p` and
`Q p`. -/
theorem exists_hit {ξ : E → E} (hξ : ContDiff ℝ 1 ξ) {G h w ρ : E → ℝ} (hG : Differentiable ℝ G)
    (hh : Continuous h) (hw : Continuous w) (hw0 : ∀ x, 0 < w x) (hρ : Continuous ρ) {R ε : ℝ}
    (hR : IsCompact {x | ρ x ≤ R}) (hGh : ∀ x, fderiv ℝ G x (ξ x) = w x * h x) (hε : 0 < ε) :
    ∃ Q : E → E, InjOn Q {p | G p = 0 ∧ ε < h p ∧ ρ p < R} ∧
      ∀ p ∈ {p | G p = 0 ∧ ε < h p ∧ ρ p < R},
        (∀ φ : E → ℝ, Differentiable ℝ φ → (∀ x, fderiv ℝ φ x (ξ x) = 0) → φ (Q p) = φ p) ∧
        (h (Q p) = ε ∨ ρ (Q p) = R) := by
  obtain ⟨ξ', χ, K, L, hK, hL, hχ, hχ1⟩ := exists_cutoff hξ hR
  -- bounds on the compact set
  obtain ⟨M, hM⟩ := hR.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ ∀ x, ρ x ≤ R → c ≤ w x := by
    rcases Set.eq_empty_or_nonempty {x | ρ x ≤ R} with h0 | h0
    · exact ⟨1, one_pos, fun x hx => absurd (show x ∈ {x | ρ x ≤ R} from hx) (by simp [h0])⟩
    · obtain ⟨x, -, hx⟩ := hR.exists_isMinOn h0 hw.continuousOn
      exact ⟨w x, hw0 x, fun y hy => hx hy⟩
  let T := (|M| + 1) / (c * ε)
  have hT : 0 < T := by positivity
  -- a differentiable function along an orbit
  have hcomp : ∀ {φ : E → ℝ}, Differentiable ℝ φ → ∀ {γ : ℝ → E}, IsOrbit ξ' T γ → ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => φ (γ s)) (χ (γ t) * fderiv ℝ φ (γ t) (ξ (γ t))) (Icc 0 T) t := by
    intro φ hφ γ hγ t ht
    have := (hφ (γ t)).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    rwa [hχ, map_smul, smul_eq_mul] at this
  -- `G` is strictly increasing before the orbit hits
  have hmono : ∀ {γ : ℝ → E}, IsOrbit ξ' T γ → ∀ {τ : ℝ}, τ ≤ T →
      (∀ t ∈ Ico 0 τ, ε < h (γ t) ∧ ρ (γ t) < R) → ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, s ≤ t →
      c * ε * (t - s) ≤ G (γ t) - G (γ s) := by
    intro γ hγ τ hτ hbef s hs t ht hst
    have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ
    have hd : ∀ u ∈ Ioo 0 τ, HasDerivAt (fun s => G (γ s)) (w (γ u) * h (γ u)) u := by
      intro u hu
      have h1 := hcomp hG hγ u (hsub ⟨hu.1.le, hu.2.le⟩)
      rw [hχ1 _ (hbef u ⟨hu.1.le, hu.2⟩).2.le, one_mul, hGh] at h1
      exact h1.hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le hτ))
    refine (convex_Icc 0 τ).mul_sub_le_image_sub_of_le_deriv
      (hG.continuous.comp_continuousOn (hγ.continuousOn.mono hsub)) ?_ ?_ s hs t ht hst
    · rw [interior_Icc]
      exact fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      change c * ε ≤ deriv (fun s => G (γ s)) u
      rw [(hd u hu).deriv]
      have h1 := hbef u ⟨hu.1.le, hu.2⟩
      exact mul_le_mul (hc _ h1.2.le) h1.1.le hε.le (hw0 _).le
  -- the orbits and the hitting times
  choose γ hγ0 hγ using exists_isOrbit (T := T) hK hL hT.le
  have hex : ∀ p, ∃ τ, p ∈ {p | G p = 0 ∧ ε < h p ∧ ρ p < R} →
      τ ∈ Icc 0 T ∧ (h (γ p τ) = ε ∨ ρ (γ p τ) = R) ∧
      ∀ t ∈ Ico 0 τ, ε < h (γ p t) ∧ ρ (γ p t) < R := by
    intro p
    by_cases hp : p ∈ {p | G p = 0 ∧ ε < h p ∧ ρ p < R}
    swap
    · exact ⟨0, fun h => absurd h hp⟩
    obtain ⟨hp1, hp2, hp3⟩ := hp
    let S := {t ∈ Icc 0 T | h (γ p t) ≤ ε ∨ R ≤ ρ (γ p t)}
    have hcl : IsClosed S := by
      have h1 := (hh.comp_continuousOn (hγ p).continuousOn).preimage_isClosed_of_isClosed
        isClosed_Icc (isClosed_Iic (a := ε))
      have h2 := (hρ.comp_continuousOn (hγ p).continuousOn).preimage_isClosed_of_isClosed
        isClosed_Icc (isClosed_Ici (a := R))
      convert h1.union h2 using 1
      ext t
      simp only [S, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_Iic, mem_Ici,
        Function.comp_apply]
      tauto
    have hne : S.Nonempty := by
      by_contra hS
      have h1 : ∀ t ∈ Icc 0 T, ε < h (γ p t) ∧ ρ (γ p t) < R := fun t ht => by
        by_contra h2
        rw [not_and_or, not_lt, not_lt] at h2
        exact hS ⟨t, ht, h2⟩
      have h2 := hmono (hγ p) le_rfl (fun t ht => h1 t ⟨ht.1, ht.2.le⟩) 0 ⟨le_rfl, hT.le⟩ T
        ⟨hT.le, le_rfl⟩ hT.le
      rw [hγ0, hp1, sub_zero, sub_zero] at h2
      have h3 : c * ε * T = |M| + 1 := by
        have := (mul_pos hc0 hε).ne'
        simp only [T]
        field_simp
      have h4 := hM _ (show γ p T ∈ {x | ρ x ≤ R} from (h1 T ⟨hT.le, le_rfl⟩).2.le)
      rw [Real.norm_eq_abs] at h4
      linarith [le_abs_self (G (γ p T)), le_abs_self M]
    have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    have hmem : sInf S ∈ S := hcl.csInf_mem hne hbdd
    have hbef : ∀ t ∈ Ico 0 (sInf S), ε < h (γ p t) ∧ ρ (γ p t) < R := fun t ht => by
      by_contra h2
      rw [not_and_or, not_lt, not_lt] at h2
      exact absurd (csInf_le hbdd (show t ∈ S from ⟨⟨ht.1, ht.2.le.trans hmem.1.2⟩, h2⟩))
        (not_le.mpr ht.2)
    refine ⟨sInf S, fun _ => ⟨hmem.1, ?_, hbef⟩⟩
    have hpos : 0 < sInf S := by
      refine lt_of_le_of_ne hmem.1.1 fun h0 => ?_
      have h1 := hmem.2
      rw [← h0, hγ0] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 (not_le.mpr hp2)
      · exact absurd h1 (not_le.mpr hp3)
    -- the inequalities at the hitting time
    have hlim : Tendsto (γ p) (𝓝[Ico 0 (sInf S)] (sInf S)) (𝓝 (γ p (sInf S))) :=
      ((hγ p).continuousOn _ hmem.1).mono_left
        (nhdsWithin_mono _ fun t ht => ⟨ht.1, ht.2.le.trans hmem.1.2⟩)
    have hnb : (𝓝[Ico 0 (sInf S)] (sInf S)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hpos.ne]
      exact ⟨hpos.le, le_rfl⟩
    have h5 : ε ≤ h (γ p (sInf S)) := ge_of_tendsto ((hh.tendsto _).comp hlim)
      (eventually_mem_nhdsWithin.mono fun t ht => (hbef t ht).1.le)
    have h6 : ρ (γ p (sInf S)) ≤ R := le_of_tendsto ((hρ.tendsto _).comp hlim)
      (eventually_mem_nhdsWithin.mono fun t ht => (hbef t ht).2.le)
    exact hmem.2.imp (fun h => le_antisymm h h5) fun h => le_antisymm h6 h
  choose τ hτ using hex
  refine ⟨fun p => γ p (τ p), ?_, fun p hp => ⟨fun φ hφ hφ0 => ?_, (hτ p hp).2.1⟩⟩
  · have key : ∀ p ∈ {p | G p = 0 ∧ ε < h p ∧ ρ p < R}, ∀ q ∈ {p | G p = 0 ∧ ε < h p ∧ ρ p < R},
        γ p (τ p) = γ q (τ q) → τ p ≤ τ q → p = q := by
      intro p hp q hq hpq hle
      have h1 := (hγ p).eq_of_eq hK (hγ q) (hτ p hp).1.1 hle (hτ q hq).1.2 hpq
      rw [hγ0] at h1
      have h2 := hmono (hγ q) (hτ q hq).1.2 (hτ q hq).2.2 0 ⟨le_rfl, (hτ q hq).1.1⟩ (τ q - τ p)
        ⟨by linarith, by linarith [(hτ p hp).1.1]⟩ (by linarith)
      rw [← h1, hγ0, hp.1, hq.1, sub_zero, sub_zero] at h2
      have h3 : τ q - τ p = 0 := by
        refine le_antisymm ?_ (by linarith)
        by_contra h4
        exact absurd h2 (not_le.mpr (mul_pos (mul_pos hc0 hε) (not_le.mp h4)))
      rw [h3, hγ0] at h1
      exact h1
    intro p hp q hq hpq
    rcases le_total (τ p) (τ q) with hle | hle
    · exact key p hp q hq hpq hle
    · exact (key q hq p hp hpq.symm hle).symm
  · have h1 := (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun s => φ (γ p s)) (fun t ht => (hcomp hφ (hγ p) t ht).differentiableWithinAt)
      (fun t ht => by
        have h2 := hcomp hφ (hγ p) t ht
        rw [hφ0, mul_zero] at h2
        have h3 := h2.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT t ht)
        rw [h3]; ext; simp) (hτ p hp).1 ⟨le_rfl, hT.le⟩
    change φ (γ p (τ p)) = φ (γ p 0) at h1
    rw [h1, hγ0]

end Arborescent
