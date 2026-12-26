module

public import ArborescentNumbers.PowerInverseIterated
public import ArborescentNumbers.SlopeTopology
public import Mathlib.Topology.Order.Compact

/-!
# The topology of pointwise convergence on the increasing bijections of `ℝ_{>1}`

With pointwise convergence the coppice `Ciu` of all increasing bijections of `ℝ_{>1}` is a Hausdorff
coppice, and it is complete in the bilateral uniformity.  Everything follows from monotonicity: the
values of an increasing function at two points control all values between them.
-/

@[expose] public section

namespace Arborescent

open Filter Topology Set

/-! ### Cauchy filters of the bilateral uniformity -/

theorem cauchy_bilateral_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {F : Filter G} : @Cauchy G (bilateralUniformSpace G) F ↔ F.NeBot ∧
      Tendsto (fun p : G × G => p.2 * p.1⁻¹) (F ×ˢ F) (𝓝 1) ∧
      Tendsto (fun p : G × G => p.1⁻¹ * p.2) (F ×ˢ F) (𝓝 1) := by
  change F.NeBot ∧ F ×ˢ F ≤ comap (fun p : G × G => p.2 * p.1⁻¹) (𝓝 1) ⊓
    comap (fun p : G × G => p.1⁻¹ * p.2) (𝓝 1) ↔ _
  rw [le_inf_iff, tendsto_iff_comap, tendsto_iff_comap]

/-- A continuous homomorphism maps Cauchy filters to Cauchy filters. -/
theorem cauchy_bilateral_map {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (f : G →* H) (hf : Continuous f)
    {F : Filter G} (hF : @Cauchy G (bilateralUniformSpace G) F) :
    @Cauchy H (bilateralUniformSpace H) (F.map f) := by
  rw [cauchy_bilateral_iff] at hF ⊢
  obtain ⟨h0, h1, h2⟩ := hF
  have hf1 : Tendsto f (𝓝 1) (𝓝 1) := by simpa using hf.tendsto 1
  refine ⟨h0.map f, ?_, ?_⟩
  · rw [prod_map_map_eq, tendsto_map'_iff]
    refine (hf1.comp h1).congr fun p => ?_
    simp
  · rw [prod_map_map_eq, tendsto_map'_iff]
    refine (hf1.comp h2).congr fun p => ?_
    simp

/-- A group that is a closed subgroup of a product of two complete groups is complete. -/
theorem completeSpace_of_isClosedEmbedding {G H K : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] (f : G →* H) (g : G →* K)
    (h : IsClosedEmbedding fun x => (f x, g x))
    (hH : @CompleteSpace H (bilateralUniformSpace H))
    (hK : @CompleteSpace K (bilateralUniformSpace K)) :
    @CompleteSpace G (bilateralUniformSpace G) := by
  refine @CompleteSpace.mk G (bilateralUniformSpace G) fun {F} hF => ?_
  have hne : F.NeBot := hF.1
  obtain ⟨a, ha⟩ := @CompleteSpace.complete H (bilateralUniformSpace H) hH _
    (cauchy_bilateral_map f (continuous_fst.comp h.continuous) hF)
  obtain ⟨b, hb⟩ := @CompleteSpace.complete K (bilateralUniformSpace K) hK _
    (cauchy_bilateral_map g (continuous_snd.comp h.continuous) hF)
  have hab : Tendsto (fun x => (f x, g x)) F (𝓝 (a, b)) := Tendsto.prodMk_nhds ha hb
  obtain ⟨x, hx⟩ := h.isClosed_range.mem_of_tendsto hab (Eventually.of_forall mem_range_self)
  refine ⟨x, ?_⟩
  rw [← hx] at hab
  exact h.isInducing.tendsto_nhds_iff.mpr hab

namespace Ciu

/-- The topology of pointwise convergence. -/
noncomputable instance : TopologicalSpace Ciu := .induced (fun f (x : R1) => f x) inferInstance

theorem isInducing_coe : IsInducing fun (f : Ciu) (x : R1) => f x := ⟨rfl⟩

theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → Ciu} {g : Ciu} :
    Tendsto f l (𝓝 g) ↔ ∀ x, Tendsto (fun a => f a x) l (𝓝 (g x)) := by
  rw [isInducing_coe.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

instance : T2Space Ciu :=
  T2Space.of_injective_continuous (f := fun (f : Ciu) (x : R1) => f x)
    (fun _ _ h => DFunLike.coe_injective h) isInducing_coe.continuous

/-- The evaluation `(f, x) ↦ f x` is continuous. -/
theorem tendsto_apply {α : Type*} {l : Filter α} {f : α → Ciu} {g : Ciu} (hf : Tendsto f l (𝓝 g))
    {u : α → R1} {x : R1} (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun a => f a (u a)) l (𝓝 (g x)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have h1 : g.symm b < x := by rwa [OrderIso.symm_apply_lt]
    obtain ⟨m, hm1, hm2⟩ := exists_between h1
    have h2 : b < g m := by rwa [OrderIso.symm_apply_lt] at hm1
    filter_upwards [(tendsto_order.mp (tendsto_iff.mp hf m)).1 b h2,
      (tendsto_order.mp hu).1 m hm2] with a ha hb
    exact ha.trans ((f a).strictMono hb)
  · intro b hb
    have h1 : x < g.symm b := by rwa [OrderIso.lt_symm_apply]
    obtain ⟨m, hm1, hm2⟩ := exists_between h1
    have h2 : g m < b := by rwa [OrderIso.lt_symm_apply] at hm2
    filter_upwards [(tendsto_order.mp (tendsto_iff.mp hf m)).2 b h2,
      (tendsto_order.mp hu).2 m hm1] with a ha hb
    exact ((f a).strictMono hb).trans ha

theorem lt_inv_apply {f : Ciu} {x y : R1} : x < f⁻¹ y ↔ f x < y := OrderIso.lt_symm_apply f
theorem inv_apply_lt {f : Ciu} {x y : R1} : f⁻¹ y < x ↔ y < f x := OrderIso.symm_apply_lt f

/-- The increasing bijections of `ℝ_{>1}` form a topological coppice. -/
instance : IsTopologicalCoppice Ciu where
  continuous_mul := continuous_iff_continuousAt.mpr fun p => tendsto_iff.mpr fun x =>
    tendsto_apply (continuous_fst.tendsto p) (tendsto_iff.mp (continuous_snd.tendsto p) x)
  continuous_inv := continuous_iff_continuousAt.mpr fun f => tendsto_iff.mpr fun y => by
    rw [tendsto_order]
    constructor
    · intro b hb
      replace hb : f b < y := lt_inv_apply.mp hb
      filter_upwards [(tendsto_order.mp (tendsto_iff.mp (continuous_id.tendsto f) b)).2 y hb]
        with g hg
      exact lt_inv_apply.mpr hg
    · intro b hb
      replace hb : y < f b := inv_apply_lt.mp hb
      filter_upwards [(tendsto_order.mp (tendsto_iff.mp (continuous_id.tendsto f) b)).1 y hb]
        with g hg
      exact inv_apply_lt.mpr hg
  continuous_add := continuous_iff_continuousAt.mpr fun p => tendsto_iff.mpr fun x => by
    have h1 := tendsto_iff.mp (continuous_fst.tendsto p) x
    have h2 := tendsto_iff.mp (continuous_snd.tendsto p) x
    rw [tendsto_subtype_rng] at h1 h2 ⊢
    exact h2.rpow h1 (Or.inl (zero_lt_one.trans (p.2 x).2).ne')

/-! ### Completeness -/

theorem isCompact_Icc (a b : R1) : IsCompact (Icc a b) := by
  rw [Subtype.isCompact_iff]
  convert CompactIccSpace.isCompact_Icc (a := (a : ℝ)) (b := (b : ℝ)) using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, a.2.trans_le hx.1⟩, hx, rfl⟩

/-- Along an ultrafilter that is Cauchy on one side, the functions converge pointwise to a strictly
increasing function. -/
theorem exists_strictMono_limit (U : Ultrafilter Ciu) (u : Ciu → Ciu)
    (h : Tendsto (fun p : Ciu × Ciu => (u p.1)⁻¹ * u p.2) (↑U ×ˢ ↑U) (𝓝 1)) :
    ∃ φ : R1 → R1, StrictMono φ ∧ ∀ x, Tendsto (fun f => u f x) U (𝓝 (φ x)) := by
  have hx : ∀ x, Tendsto (fun p : Ciu × Ciu => (u p.1)⁻¹ (u p.2 x)) (↑U ×ˢ ↑U) (𝓝 x) :=
    tendsto_iff.mp h
  -- for `a < x` a fixed function `u j` is at `a` below all `u i` at `x`, and similarly above
  have hlow : ∀ a x, a < x → ∀ᶠ j in (U : Filter Ciu), ∀ᶠ i in (U : Filter Ciu),
      u j a < u i x := fun a x hax => by
    filter_upwards [((tendsto_order.mp (hx x)).1 a hax).curry] with j hj
    filter_upwards [hj] with i hi
    exact lt_inv_apply.mp hi
  have hupp : ∀ a x, x < a → ∀ᶠ j in (U : Filter Ciu), ∀ᶠ i in (U : Filter Ciu),
      u i x < u j a := fun a x hax => by
    filter_upwards [((tendsto_order.mp (hx x)).2 a hax).curry] with j hj
    filter_upwards [hj] with i hi
    exact inv_apply_lt.mp hi
  have hlim : ∀ x, ∃ y, Tendsto (fun f => u f x) U (𝓝 y) := by
    intro x
    obtain ⟨a, ha⟩ := exists_lt x
    obtain ⟨b, hb⟩ := exists_gt x
    obtain ⟨j, hj1, hj2⟩ := ((hlow a x ha).and (hupp b x hb)).exists
    obtain ⟨y, -, hy⟩ := (isCompact_Icc (u j a) (u j b)).ultrafilter_le_nhds
      (U.map fun f => u f x) (by
        rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
        filter_upwards [hj1, hj2] with i h1 h2
        exact ⟨h1.le, h2.le⟩)
    exact ⟨y, hy⟩
  choose φ hφ using hlim
  refine ⟨φ, fun x y hxy => ?_, hφ⟩
  obtain ⟨a, hxa, hay⟩ := exists_between hxy
  obtain ⟨b, hab, hby⟩ := exists_between hay
  obtain ⟨j, hj1, hj2⟩ := ((hupp a x hxa).and (hlow b y hby)).exists
  calc φ x ≤ u j a := le_of_tendsto (hφ x) (hj1.mono fun _ h => h.le)
    _ < u j b := (u j).strictMono hab
    _ ≤ φ y := ge_of_tendsto (hφ y) (hj2.mono fun _ h => h.le)

/-- The increasing bijections of `ℝ_{>1}` are complete in the bilateral uniformity. -/
theorem completeSpace_bilateral : @CompleteSpace Ciu (bilateralUniformSpace Ciu) := by
  refine @CompleteSpace.mk Ciu (bilateralUniformSpace Ciu) fun {F} hF => ?_
  have hne : F.NeBot := hF.1
  obtain ⟨-, h1, h2⟩ := cauchy_bilateral_iff.mp hF
  let U := Ultrafilter.of F
  have hU : (U : Filter Ciu) ×ˢ (U : Filter Ciu) ≤ F ×ˢ F :=
    Filter.prod_mono (Ultrafilter.of_le F) (Ultrafilter.of_le F)
  obtain ⟨φ, hφ, hφ'⟩ := exists_strictMono_limit U id (h2.mono_left hU)
  obtain ⟨ψ, hψ, hψ'⟩ := exists_strictMono_limit U (·⁻¹) (by
    have h3 := (h1.mono_left hU).inv
    rw [inv_one] at h3
    exact h3.congr fun p => by group)
  have h3 : ∀ x y, φ x < y → x ≤ ψ y := fun x y hxy =>
    ge_of_tendsto (hψ' y) (((tendsto_order.mp (hφ' x)).2 y hxy).mono
      fun f hf => (lt_inv_apply.mpr hf).le)
  have h4 : ∀ x y, y < φ x → ψ y ≤ x := fun x y hxy =>
    le_of_tendsto (hψ' y) (((tendsto_order.mp (hφ' x)).1 y hxy).mono
      fun f hf => (inv_apply_lt.mpr hf).le)
  have h5 : Function.RightInverse ψ φ := fun y => by
    refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
    · obtain ⟨z, hz1, hz2⟩ := exists_between h
      exact absurd (h4 _ _ hz2) (not_le.mpr (hψ hz1))
    · obtain ⟨z, hz1, hz2⟩ := exists_between h
      exact absurd (h3 _ _ hz1) (not_le.mpr (hψ hz2))
  let g : Ciu := hφ.orderIsoOfRightInverse φ ψ h5
  have h6 : (U : Filter Ciu) ≤ 𝓝 g := tendsto_iff.mpr hφ'
  refine ⟨g, @le_nhds_of_cauchy_adhp Ciu (bilateralUniformSpace Ciu) F g hF ?_⟩
  exact ClusterPt.mono (ClusterPt.of_le_nhds h6) (Ultrafilter.of_le F)

end Ciu

end Arborescent
