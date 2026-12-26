module

public import ArborescentNumbers.ExpIndependence
public import ArborescentNumbers.Loop
public import ArborescentNumbers.SlopeSeries

/-!
# Fractional trees embed into the slope series

A set `S` of slope series is *closed* if for every `s ∈ S` the series `s - X` is an integral
combination of the series `exp t - 1`, `t ∈ S`.  The image of every fractional tree lies in a finite
closed set, and by `linearIndependent_expS` the exponentials of the elements of a finite closed set
are linearly independent.  So the bracket `[α₁, …, αₖ] = X + ∑ (exp αᵢ - 1)` determines the multiset
of the `αᵢ`, and `FracTree.injective_of_bracket` applies.
-/

@[expose] public section

namespace Arborescent

open PowerSeries

namespace SlopeSeries

/-- The `ℤ`-span of the series `exp t - 1` with `t ∈ S`. -/
noncomputable def expSpan (S : Set (SlopeSeries ℚ)) : Submodule ℤ ℚ⟦X⟧ :=
  Submodule.span ℤ ((fun t => expS t.ser - 1) '' S)

/-- For every `s ∈ S` the series `s - X` is in the `ℤ`-span of the `exp t - 1`, `t ∈ S`. -/
def Closed (S : Set (SlopeSeries ℚ)) : Prop := ∀ s ∈ S, s.ser - X ∈ expSpan S

theorem expSpan_mono {S T : Set (SlopeSeries ℚ)} (h : S ⊆ T) : expSpan S ≤ expSpan T :=
  Submodule.span_mono (Set.image_mono h)

theorem mem_expSpan {S : Set (SlopeSeries ℚ)} {s : SlopeSeries ℚ} (hs : s ∈ S) :
    expS s.ser - 1 ∈ expSpan S := Submodule.subset_span ⟨s, hs, rfl⟩

theorem subst_mem_expSpan {S : Set (SlopeSeries ℚ)} (ψ : SlopeSeries ℚ) {v : ℚ⟦X⟧}
    (hv : v ∈ expSpan S) : v.subst ψ.ser ∈ expSpan ((· * ψ) '' S) := by
  rw [← coe_substAlgHom ψ.hasSubst]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [map_sub, map_one, coe_substAlgHom ψ.hasSubst, subst_expS s.zero' ψ.zero']
    exact mem_expSpan (s := s * ψ) ⟨s, hs, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul n x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ n hx

theorem ser_mul_sub (s ψ : SlopeSeries ℚ) :
    (s * ψ).ser - X = (ψ.ser - X) + (s.ser - X).subst ψ.ser := by
  rw [ser_mul, subst_sub ψ.hasSubst, subst_X ψ.hasSubst]
  ring

theorem closed_one : Closed {1} := by
  rintro _ rfl
  rw [ser_one, sub_self]
  exact zero_mem _

theorem Closed.union {S T : Set (SlopeSeries ℚ)} (hS : Closed S) (hT : Closed T) :
    Closed (S ∪ T) := by
  rintro s (hs | hs)
  · exact expSpan_mono Set.subset_union_left (hS s hs)
  · exact expSpan_mono Set.subset_union_right (hT s hs)

theorem Closed.insert_add {S : Set (SlopeSeries ℚ)} (hS : Closed S) {φ ψ : SlopeSeries ℚ}
    (hφ : φ ∈ S) (hψ : ψ ∈ S) : Closed (insert (φ + ψ) S) := by
  have hmono := expSpan_mono (Set.subset_insert (φ + ψ) S)
  rintro s (rfl | hs)
  · rw [ser_add, add_sub_right_comm]
    exact add_mem (hmono (hS ψ hψ)) (hmono (mem_expSpan hφ))
  · exact hmono (hS s hs)

theorem Closed.mul {S T : Set (SlopeSeries ℚ)} (hS : Closed S) (hT : Closed T)
    {ψ : SlopeSeries ℚ} (hψ : ψ ∈ T) : Closed ((· * ψ) '' S ∪ T) := by
  rintro _ (⟨s, hs, rfl⟩ | hs)
  · change (s * ψ).ser - X ∈ _
    rw [ser_mul_sub]
    exact add_mem (expSpan_mono Set.subset_union_right (hT ψ hψ))
      (expSpan_mono Set.subset_union_left (subst_mem_expSpan ψ (hS s hs)))
  · exact expSpan_mono Set.subset_union_right (hT _ hs)

theorem Closed.inv {S : Set (SlopeSeries ℚ)} (hS : Closed S) {φ : SlopeSeries ℚ} (hφ : φ ∈ S) :
    Closed ((· * φ⁻¹) '' S) := by
  have h1 : φ⁻¹.ser - X ∈ expSpan ((· * φ⁻¹) '' S) := by
    have h2 := ser_mul_sub φ φ⁻¹
    rw [mul_inv_cancel, ser_one, sub_self] at h2
    rw [eq_neg_of_add_eq_zero_left h2.symm]
    exact neg_mem (subst_mem_expSpan φ⁻¹ (hS φ hφ))
  rintro _ ⟨s, hs, rfl⟩
  change (s * φ⁻¹).ser - X ∈ _
  rw [ser_mul_sub]
  exact add_mem h1 (subst_mem_expSpan φ⁻¹ (hS s hs))

theorem ser_ne_zero (φ : SlopeSeries ℚ) : φ.ser ≠ 0 := fun h => by
  have := φ.pos'
  rw [h, map_zero] at this
  exact lt_irrefl _ this

/-- The exponentials of the elements of a finite closed set, together with the constant `1`, are
linearly independent over `ℚ`. -/
theorem Closed.linearIndependent {S : Set (SlopeSeries ℚ)} (hfin : S.Finite) (hS : Closed S) :
    LinearIndepOn ℚ expS (insert 0 (ser '' S)) := by
  refine (linearIndependent_expS (hfin.image ser)
    (fun s hs => by obtain ⟨s, _, rfl⟩ := hs; exact s.zero') ?_).mono ?_
  · rintro _ ⟨s, hs, rfl⟩
    set A := Algebra.adjoin ℚ (insert X (expS '' (Submodule.span ℤ (ser '' S) : Set ℚ⟦X⟧)))
    have hX : X ∈ A := Algebra.subset_adjoin (Set.mem_insert _ _)
    have h1 : ∀ v ∈ expSpan S, v ∈ A := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t, ht, rfl⟩ := hx
        exact sub_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _
          ⟨t.ser, Submodule.subset_span ⟨t, ht, rfl⟩, rfl⟩)) (one_mem A)
      | zero => exact zero_mem A
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul n x _ hx => exact zsmul_mem hx n
    have := add_mem (h1 _ (hS s hs)) hX
    rwa [sub_add_cancel] at this
  · rintro _ (rfl | hs)
    · exact zero_mem _
    · exact Submodule.subset_span hs

/-- In a finite closed set, the bracket determines the multiset. -/
theorem Closed.eq_of_bracket_eq {S : Set (SlopeSeries ℚ)} (hfin : S.Finite) (hS : Closed S)
    {α β : Multiset (SlopeSeries ℚ)} (hα : ∀ a ∈ α, a ∈ S) (hβ : ∀ a ∈ β, a ∈ S)
    (h : bracket α = bracket β) : α = β := by
  classical
  have hind := hS.linearIndependent hfin
  obtain ⟨T, rfl⟩ := hfin.exists_finset_coe
  have hsum : ∀ γ : Multiset (SlopeSeries ℚ), (∀ a ∈ γ, a ∈ T) →
      (γ.map fun a => expS a.ser - 1).sum = ∑ s ∈ T, (γ.count s : ℚ) • (expS s.ser - 1) := by
    intro γ hγ
    rw [Finset.sum_multiset_map_count]
    refine (Finset.sum_subset (fun s hs => hγ s (Multiset.mem_toFinset.mp hs)) ?_).trans ?_
    · intro s _ hs
      rw [Multiset.count_eq_zero_of_notMem (fun h => hs (Multiset.mem_toFinset.mpr h)), zero_smul]
    · exact Finset.sum_congr rfl fun s _ => (Nat.cast_smul_eq_nsmul ℚ _ _).symm
  let c : SlopeSeries ℚ → ℚ := fun s => (α.count s : ℚ) - β.count s
  have h0 : ∑ s ∈ T, c s • (expS s.ser - 1) = 0 := by
    have h1 := congrArg ser h
    rw [ser_bracket, ser_bracket, hsum α hα, hsum β hβ] at h1
    simp only [c, sub_smul, Finset.sum_sub_distrib]
    rw [add_left_cancel h1, sub_self]
  -- rewrite as a relation between exponentials
  have hinj : Set.InjOn ser (T : Set (SlopeSeries ℚ)) := fun s _ t _ hst => SlopeSeries.ext hst
  have hi : LinearIndepOn ℚ (fun s : Option (SlopeSeries ℚ) => expS (s.elim 0 ser))
      ((insert none (T.map .some) : Finset (Option (SlopeSeries ℚ))) : Set _) := by
    refine (hind.mono (?_ : (fun s : Option (SlopeSeries ℚ) => s.elim 0 ser) ''
      ((insert none (T.map .some) : Finset _) : Set _) ⊆ _)).comp_of_image ?_
    · rintro _ ⟨o, ho, rfl⟩
      cases o with
      | none => exact Or.inl rfl
      | some s => exact Or.inr ⟨s, by simpa using ho, rfl⟩
    · intro o _ o' _ hoo
      cases o with
      | none =>
        cases o' with
        | none => rfl
        | some t => exact absurd hoo.symm (ser_ne_zero t)
      | some s =>
        cases o' with
        | none => exact absurd hoo (ser_ne_zero s)
        | some t => exact congrArg _ (SlopeSeries.ext hoo)
  have h2 := (linearIndepOn_finset_iff.mp hi) (fun o => o.elim (-∑ s ∈ T, c s) c) (by
    rw [Finset.sum_insert (by simp), Finset.sum_map]
    change (-∑ s ∈ T, c s) • expS (0 : ℚ⟦X⟧) + ∑ s ∈ T, c s • expS s.ser = 0
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at h0
    rw [expS_zero, neg_smul, ← h0]
    abel)
  ext s
  by_cases hs : s ∈ T
  · have := h2 (some s) (by simp [hs])
    exact_mod_cast sub_eq_zero.mp this
  · rw [Multiset.count_eq_zero_of_notMem fun h => hs (hα s h),
      Multiset.count_eq_zero_of_notMem fun h => hs (hβ s h)]

end SlopeSeries

namespace FracTree

open SlopeSeries

theorem exists_slopeClosed (π : FracTree →ᶜ SlopeSeries ℚ) (t : FracTree) :
    ∃ S : Set (SlopeSeries ℚ), S.Finite ∧ SlopeSeries.Closed S ∧ π t ∈ S := by
  induction t using FracTree.induction with
  | one => exact ⟨{1}, Set.finite_singleton _, SlopeSeries.closed_one, π.map_one⟩
  | add a b ha hb =>
    obtain ⟨S, hS, hS', ha⟩ := ha
    obtain ⟨T, hT, hT', hb⟩ := hb
    refine ⟨_, (hS.union hT).insert _,
      (hS'.union hT').insert_add (Or.inl ha) (Or.inr hb), Or.inl (π.map_add a b)⟩
  | mul a b ha hb =>
    obtain ⟨S, hS, hS', ha⟩ := ha
    obtain ⟨T, hT, hT', hb⟩ := hb
    exact ⟨_, (hS.image _).union hT, hS'.mul hT' hb, Or.inl ⟨_, ha, (π.map_mul a b).symm⟩⟩
  | inv a ha =>
    obtain ⟨S, hS, hS', ha⟩ := ha
    have h1 : SlopeSeries.Closed ({1} ∪ S) := SlopeSeries.closed_one.union hS'
    refine ⟨_, ((Set.finite_singleton _).union hS).image _, h1.inv (Or.inr ha),
      1, Or.inl rfl, ?_⟩
    change 1 * (π a)⁻¹ = π a⁻¹
    rw [one_mul, π.map_inv]

theorem exists_slopeClosed_multiset (π : FracTree →ᶜ SlopeSeries ℚ) (m : Multiset FracTree) :
    ∃ S : Set (SlopeSeries ℚ), S.Finite ∧ SlopeSeries.Closed S ∧ ∀ t ∈ m, π t ∈ S := by
  induction m using Multiset.induction with
  | empty => exact ⟨{1}, Set.finite_singleton _, SlopeSeries.closed_one, by simp⟩
  | cons a m ih =>
    obtain ⟨S, hS, hS', h⟩ := ih
    obtain ⟨T, hT, hT', ha⟩ := exists_slopeClosed π a
    refine ⟨_, hT.union hS, hT'.union hS', fun t ht => ?_⟩
    rcases Multiset.mem_cons.mp ht with rfl | ht
    · exact Or.inl ha
    · exact Or.inr (h t ht)

theorem injective_slopeRat (π : FracTree →ᶜ SlopeSeries ℚ) : Function.Injective π := by
  refine injective_of_bracket π fun α β h => ?_
  obtain ⟨S, hS, hS', hm⟩ := exists_slopeClosed_multiset π (α + β)
  refine hS'.eq_of_bracket_eq hS ?_ ?_ h
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp ha
    exact hm t (Multiset.mem_add.mpr (Or.inl ht))
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp ha
    exact hm t (Multiset.mem_add.mpr (Or.inr ht))

/-- Fractional trees are determined by their series at the fixed point. -/
theorem toSlope_injective : Function.Injective toSlope := by
  intro r s h
  rw [toSlope_eq, toSlope_eq] at h
  exact injective_slopeRat _ (ofRat_injective h)

end FracTree

end Arborescent
