module

public import ArborescentNumbers.ExpIndependence
public import ArborescentNumbers.Loop

/-!
# Fractional trees embed into the formal power series

A set `S` of series tangent to the identity is *closed* if every `s ∈ S` has the form
`X · exp v` with `v` in the `ℤ`-span of `S`.  The image of every fractional tree lies in a finite
closed set.  By Ax's theorem the elements of a finite closed set are linearly independent over `ℚ`.
So the sum of a multiset of images determines the multiset, and hence the bracket does.
With `FracTree.injective_of_bracket` this yields `FracTree.injective_formal`.
-/

@[expose] public section

namespace Arborescent

open PowerSeries

/-! ### Closed sets -/

namespace TSeries

/-- Every element of `S` is `X · exp v` with `v` in the `ℤ`-span of `S`. -/
def Closed (S : Set TSeries) : Prop :=
  ∀ s ∈ S, ∃ v ∈ Submodule.span ℤ (ser '' S), s.ser = X * expS v

theorem constantCoeff_of_mem_span {S : Set TSeries} {v : ℚ⟦X⟧}
    (hv : v ∈ Submodule.span ℤ (ser '' S)) : constantCoeff v = 0 :=
  Arborescent.constantCoeff_of_mem_span
    (fun s hs => by obtain ⟨s, _, rfl⟩ := hs; exact s.zero') hv

theorem mem_span_mono {S T : Set TSeries} (h : S ⊆ T) {v : ℚ⟦X⟧}
    (hv : v ∈ Submodule.span ℤ (ser '' S)) : v ∈ Submodule.span ℤ (ser '' T) :=
  Submodule.span_mono (Set.image_mono h) hv

theorem ser_mem_span {S : Set TSeries} {s : TSeries} (hs : s ∈ S) :
    s.ser ∈ Submodule.span ℤ (ser '' S) := Submodule.subset_span ⟨s, hs, rfl⟩

theorem subst_mem_span {S : Set TSeries} (ψ : TSeries) {v : ℚ⟦X⟧}
    (hv : v ∈ Submodule.span ℤ (ser '' S)) :
    v.subst ψ.ser ∈ Submodule.span ℤ (ser '' ((· * ψ) '' S)) := by
  rw [← coe_substAlgHom ψ.hasSubst]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [coe_substAlgHom ψ.hasSubst]
    exact ser_mem_span (s := s * ψ) ⟨s, hs, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul n x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ n hx

theorem closed_one : Closed {1} := by
  rintro _ rfl
  exact ⟨0, zero_mem _, by rw [expS_zero, mul_one, ser_one]⟩

theorem Closed.union {S T : Set TSeries} (hS : Closed S) (hT : Closed T) : Closed (S ∪ T) := by
  rintro s (hs | hs)
  · obtain ⟨v, hv, h⟩ := hS s hs
    exact ⟨v, mem_span_mono Set.subset_union_left hv, h⟩
  · obtain ⟨v, hv, h⟩ := hT s hs
    exact ⟨v, mem_span_mono Set.subset_union_right hv, h⟩

theorem Closed.insert_add {S : Set TSeries} (hS : Closed S) {φ ψ : TSeries} (hφ : φ ∈ S)
    (hψ : ψ ∈ S) : Closed (insert (φ + ψ) S) := by
  rintro s (rfl | hs)
  · obtain ⟨v, hv, h⟩ := hS ψ hψ
    refine ⟨v + φ.ser, mem_span_mono (Set.subset_insert _ _) (add_mem hv (ser_mem_span hφ)), ?_⟩
    rw [ser_add, h, expS_add (constantCoeff_of_mem_span hv) φ.zero', mul_assoc]
  · obtain ⟨v, hv, h⟩ := hS s hs
    exact ⟨v, mem_span_mono (Set.subset_insert _ _) hv, h⟩

theorem ser_mul_of {S : Set TSeries} {s ψ : TSeries} {v : ℚ⟦X⟧}
    (hv : v ∈ Submodule.span ℤ (ser '' S)) (h : s.ser = X * expS v) :
    (s * ψ).ser = ψ.ser * expS (v.subst ψ.ser) := by
  rw [ser_mul, h, subst_mul ψ.hasSubst, subst_X ψ.hasSubst,
    subst_expS (constantCoeff_of_mem_span hv) ψ.zero']

theorem Closed.mul {S T : Set TSeries} (hS : Closed S) (hT : Closed T) {ψ : TSeries}
    (hψ : ψ ∈ T) : Closed ((· * ψ) '' S ∪ T) := by
  rintro _ (⟨s, hs, rfl⟩ | hs)
  · obtain ⟨v, hv, h⟩ := hS s hs
    obtain ⟨w, hw, h'⟩ := hT ψ hψ
    have hv' := subst_mem_span ψ hv
    refine ⟨w + v.subst ψ.ser, add_mem (mem_span_mono Set.subset_union_right hw)
      (mem_span_mono Set.subset_union_left hv'), ?_⟩
    change (s * ψ).ser = _
    rw [ser_mul_of hv h, expS_add (constantCoeff_of_mem_span hw) (constantCoeff_of_mem_span hv'),
      ← mul_assoc, ← h']
  · obtain ⟨v, hv, h⟩ := hT _ hs
    exact ⟨v, mem_span_mono Set.subset_union_right hv, h⟩

theorem Closed.inv {S : Set TSeries} (hS : Closed S) {φ : TSeries} (hφ : φ ∈ S) :
    Closed ((· * φ⁻¹) '' S) := by
  obtain ⟨w, hw, h'⟩ := hS φ hφ
  have hw' := subst_mem_span φ⁻¹ hw
  have hw0 := constantCoeff_of_mem_span hw'
  have h1 : φ⁻¹.ser = X * expS (-w.subst φ⁻¹.ser) := by
    have h2 := ser_mul_of (ψ := φ⁻¹) hw h'
    rw [mul_inv_cancel, ser_one] at h2
    calc φ⁻¹.ser = φ⁻¹.ser * (expS (-w.subst φ⁻¹.ser) * expS (w.subst φ⁻¹.ser)) := by
          rw [expS_neg_mul hw0, mul_one]
      _ = φ⁻¹.ser * expS (w.subst φ⁻¹.ser) * expS (-w.subst φ⁻¹.ser) := by ring
      _ = _ := by rw [← h2]
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨v, hv, h⟩ := hS s hs
  have hv' := subst_mem_span φ⁻¹ hv
  refine ⟨-w.subst φ⁻¹.ser + v.subst φ⁻¹.ser, add_mem (neg_mem hw') hv', ?_⟩
  change (s * φ⁻¹).ser = _
  rw [ser_mul_of hv h, expS_add (by rw [map_neg, hw0, neg_zero]) (constantCoeff_of_mem_span hv'),
    ← mul_assoc, ← h1]

/-! ### Linear independence -/

/-- The elements of a finite closed set are linearly independent over `ℚ`. -/
theorem Closed.linearIndependent {S : Set TSeries} (hfin : S.Finite) (hS : Closed S) :
    LinearIndepOn ℚ ser S := by
  choose! v hv hsv using hS
  have hE := linearIndependent_expS (hfin.image ser)
    (fun s hs => by obtain ⟨s, _, rfl⟩ := hs; exact s.zero') (fun s hs => by
      obtain ⟨s, hs, rfl⟩ := hs
      rw [hsv s hs]
      exact mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
        (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, hv s hs, rfl⟩)))
  -- the elements of `S` are `X` times distinct exponentials
  have hinj : Set.InjOn v S := fun s hs t ht h =>
    TSeries.ext (by rw [hsv s hs, hsv t ht, h])
  have h1 : LinearIndepOn ℚ (expS ∘ v) S :=
    (hE.mono (Set.image_subset_iff.mpr hv)).comp_of_image hinj
  have hX : LinearMap.ker (LinearMap.mulLeft ℚ (X : ℚ⟦X⟧)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (mul_right_injective₀ X_ne_zero)
  refine (h1.map_injOn (LinearMap.mulLeft ℚ (X : ℚ⟦X⟧))
    (LinearMap.ker_eq_bot.mp hX).injOn).congr fun s hs => ?_
  exact (hsv s hs).symm

/-- The sum of a multiset with elements in a finite closed set determines the multiset. -/
theorem Closed.eq_of_sum_eq {S : Set TSeries} (hfin : S.Finite) (hS : Closed S)
    {α β : Multiset TSeries} (hα : ∀ a ∈ α, a ∈ S) (hβ : ∀ a ∈ β, a ∈ S)
    (h : (α.map ser).sum = (β.map ser).sum) : α = β := by
  classical
  have hind := hS.linearIndependent hfin
  obtain ⟨T, rfl⟩ := hfin.exists_finset_coe
  have hsum : ∀ γ : Multiset TSeries, (∀ a ∈ γ, a ∈ T) →
      (γ.map ser).sum = ∑ s ∈ T, (γ.count s : ℚ) • s.ser := by
    intro γ hγ
    rw [Finset.sum_multiset_map_count]
    refine (Finset.sum_subset (fun s hs => hγ s (Multiset.mem_toFinset.mp hs)) ?_).trans ?_
    · intro s _ hs
      rw [Multiset.count_eq_zero_of_notMem (fun h => hs (Multiset.mem_toFinset.mpr h)), zero_smul]
    · exact Finset.sum_congr rfl fun s _ => (Nat.cast_smul_eq_nsmul ℚ _ _).symm
  have h0 : ∑ s ∈ T, ((α.count s : ℚ) - β.count s) • s.ser = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hsum α hα, ← hsum β hβ, h, sub_self]
  have h1 := (linearIndepOn_finset_iff.mp hind) _ h0
  ext s
  by_cases hs : s ∈ T
  · exact_mod_cast sub_eq_zero.mp (h1 s hs)
  · rw [Multiset.count_eq_zero_of_notMem fun h => hs (hα s h),
      Multiset.count_eq_zero_of_notMem fun h => hs (hβ s h)]

end TSeries

namespace FracTree

open TSeries

/-- The image of a fractional tree lies in a finite closed set. -/
theorem exists_closed (π : FracTree →ᶜ TSeries) (t : FracTree) :
    ∃ S : Set TSeries, S.Finite ∧ Closed S ∧ π t ∈ S := by
  induction t using FracTree.induction with
  | one => exact ⟨{1}, Set.finite_singleton _, closed_one, π.map_one⟩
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
    have h1 : Closed ({1} ∪ S) := closed_one.union hS'
    refine ⟨_, ((Set.finite_singleton _).union hS).image _, h1.inv (Or.inr ha),
      1, Or.inl rfl, ?_⟩
    change 1 * (π a)⁻¹ = π a⁻¹
    rw [one_mul, π.map_inv]

theorem exists_closed_multiset (π : FracTree →ᶜ TSeries) (m : Multiset FracTree) :
    ∃ S : Set TSeries, S.Finite ∧ Closed S ∧ ∀ t ∈ m, π t ∈ S := by
  induction m using Multiset.induction with
  | empty => exact ⟨{1}, Set.finite_singleton _, closed_one, by simp⟩
  | cons a m ih =>
    obtain ⟨S, hS, hS', h⟩ := ih
    obtain ⟨T, hT, hT', ha⟩ := exists_closed π a
    refine ⟨_, hT.union hS, hT'.union hS', fun t ht => ?_⟩
    rcases Multiset.mem_cons.mp ht with rfl | ht
    · exact Or.inl ha
    · exact Or.inr (h t ht)

/-- The coppice of fractional trees embeds into the formal power series tangent to the identity. -/
theorem injective_formal (π : FracTree →ᶜ TSeries) : Function.Injective π := by
  refine injective_of_bracket π fun α β h => ?_
  obtain ⟨S, hS, hS', hm⟩ := exists_closed_multiset π (α + β)
  refine hS'.eq_of_sum_eq hS ?_ ?_ (sum_eq_of_bracket_eq h)
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp ha
    exact hm t (Multiset.mem_add.mpr (Or.inl ht))
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp ha
    exact hm t (Multiset.mem_add.mpr (Or.inr ht))

end FracTree

end Arborescent
