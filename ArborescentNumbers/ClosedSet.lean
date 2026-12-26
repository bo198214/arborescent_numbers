module

public import ArborescentNumbers.Ax
public import ArborescentNumbers.FormalSeries
public import ArborescentNumbers.Loop
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Valuation.ValuationRing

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

/-! ### The differential field -/

section Field

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ⟦X⟧ K] [IsFractionRing ℚ⟦X⟧ K]

/-- The derivative of power series extends to the field of fractions, with constants `ℚ`. -/
theorem exists_delta : ∃ δ : Derivation ℚ K K,
    (∀ a : ℚ⟦X⟧, δ (algebraMap ℚ⟦X⟧ K a) = algebraMap ℚ⟦X⟧ K (d⁄dX a)) ∧
    ∀ x, δ x = 0 → ∃ q : ℚ, x = q := by
  have hinj : Function.Injective (algebraMap ℚ⟦X⟧ K) := IsFractionRing.injective _ _
  have : FaithfulSMul ℚ⟦X⟧ K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let ψ : ℚ⟦X⟧ →+* Dual K :=
    { toFun := fun a => Dual.mk (algebraMap ℚ⟦X⟧ K a) (algebraMap ℚ⟦X⟧ K (d⁄dX a))
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp [Dual.der_add]
      map_mul' := fun a b => by ext <;> simp [Dual.der_mul] }
  obtain ⟨δ, hδ⟩ := exists_derivation ψ fun a => rfl
  have hδ : ∀ a : ℚ⟦X⟧, δ (algebraMap ℚ⟦X⟧ K a) = algebraMap ℚ⟦X⟧ K (d⁄dX a) := hδ
  refine ⟨δ, hδ, ?_⟩
  have key : ∀ a : ℚ⟦X⟧, δ (algebraMap ℚ⟦X⟧ K a) = 0 → ∃ q : ℚ, algebraMap ℚ⟦X⟧ K a = q := by
    intro a ha
    rw [hδ, map_eq_zero_iff _ hinj] at ha
    refine ⟨constantCoeff a, ?_⟩
    have h1 : a = C (constantCoeff a) :=
      derivative.ext (by rw [ha, derivative_C]) (by simp)
    rw [h1, ← RingHom.comp_apply, constantCoeff_C]
    exact map_ratCast _ _
  intro x hx
  rcases ValuationRing.isInteger_or_isInteger ℚ⟦X⟧ x with ⟨a, ha⟩ | ⟨a, ha⟩
  · rw [← ha] at hx ⊢
    exact key a hx
  · obtain ⟨q, hq⟩ := key a (by rw [ha, δ.leibniz_inv, hx, smul_zero])
    refine ⟨q⁻¹, ?_⟩
    rw [Rat.cast_inv, ← hq, ha, inv_inv]

omit [CharZero K] in
theorem algebraMap_expS_zsmul {l : ℚ⟦X⟧} (hl : constantCoeff l = 0) (n : ℤ) :
    algebraMap ℚ⟦X⟧ K (expS (n • l)) = algebraMap ℚ⟦X⟧ K (expS l) ^ n := by
  have hinj : Function.Injective (algebraMap ℚ⟦X⟧ K) := IsFractionRing.injective _ _
  have hne : algebraMap ℚ⟦X⟧ K (expS l) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (expS_ne_zero hl)
  have hz : ∀ k : ℤ, constantCoeff (k • l) = 0 := fun k => by rw [map_zsmul, hl, smul_zero]
  have hs : ∀ k : ℤ, algebraMap ℚ⟦X⟧ K (expS ((k + 1) • l)) =
      algebraMap ℚ⟦X⟧ K (expS (k • l)) * algebraMap ℚ⟦X⟧ K (expS l) := by
    intro k
    rw [add_smul, one_smul, expS_add (hz k) hl, map_mul]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hs, ih, zpow_add_one₀ hne]
  | pred n ih =>
    have h1 := hs (-n - 1)
    rw [sub_add_cancel, ih] at h1
    rw [zpow_sub_one₀ hne, h1, mul_inv_cancel_right₀ hne]

omit [CharZero K] in
theorem algebraMap_expS_sum {ι : Type*} (s : Finset ι) (l : ι → ℚ⟦X⟧)
    (hl : ∀ i, constantCoeff (l i) = 0) (n : ι → ℤ) :
    algebraMap ℚ⟦X⟧ K (expS (∑ i ∈ s, n i • l i)) =
      ∏ i ∈ s, algebraMap ℚ⟦X⟧ K (expS (l i)) ^ n i := by
  classical
  have hz : ∀ i, constantCoeff (n i • l i) = 0 := fun i => by rw [map_zsmul, hl, smul_zero]
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.prod_insert his, expS_add (hz i), map_mul, ih,
      algebraMap_expS_zsmul (hl i)]
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hz i

/-- The span of the functionals `D ↦ D (x o)` on derivations `D`. -/
def diffSpan {κ : Type*} (x : κ → K) : Submodule K (Derivation ℚ K K → K) :=
  Submodule.span K (Set.range fun (o : κ) (D : Derivation ℚ K K) => D (x o))

/-- The elements whose differential lies in the span of given differentials form a field. -/
def spanField {κ : Type*} (x : κ → K) : Subfield K where
  carrier := {a | (fun D : Derivation ℚ K K => D a) ∈ diffSpan x}
  mul_mem' {a b} ha hb := by
    have h : (fun D : Derivation ℚ K K => D (a * b)) =
        a • (fun D : Derivation ℚ K K => D b) + b • (fun D : Derivation ℚ K K => D a) := by
      funext D; simp [D.leibniz]
    exact (congrArg (· ∈ diffSpan x) h).mpr <| (diffSpan x).add_mem ((diffSpan x).smul_mem a hb) ((diffSpan x).smul_mem b ha)
  one_mem' := by
    have h : (fun D : Derivation ℚ K K => D 1) = 0 := by funext D; simp
    exact (congrArg (· ∈ diffSpan x) h).mpr <| (diffSpan x).zero_mem
  add_mem' {a b} ha hb := by
    have h : (fun D : Derivation ℚ K K => D (a + b)) =
        (fun D : Derivation ℚ K K => D a) + (fun D : Derivation ℚ K K => D b) := by
      funext D; simp
    exact (congrArg (· ∈ diffSpan x) h).mpr <| (diffSpan x).add_mem ha hb
  zero_mem' := by
    have h : (fun D : Derivation ℚ K K => D 0) = 0 := by funext D; simp
    exact (congrArg (· ∈ diffSpan x) h).mpr <| (diffSpan x).zero_mem
  neg_mem' {a} ha := by
    have h : (fun D : Derivation ℚ K K => D (-a)) = -(fun D : Derivation ℚ K K => D a) := by
      funext D; simp
    exact (congrArg (· ∈ diffSpan x) h).mpr <| (diffSpan x).neg_mem ha
  inv_mem' a ha := by
    have h : (fun D : Derivation ℚ K K => D a⁻¹) =
        (-a⁻¹ ^ 2) • (fun D : Derivation ℚ K K => D a) := by
      funext D; simp [D.leibniz_inv]
    exact (congrArg (· ∈ diffSpan x) h).mpr <| (diffSpan x).smul_mem _ ha

end Field

/-! ### Closed sets -/

namespace TSeries

/-- Every element of `S` is `X · exp v` with `v` in the `ℤ`-span of `S`. -/
def Closed (S : Set TSeries) : Prop :=
  ∀ s ∈ S, ∃ v ∈ Submodule.span ℤ (ser '' S), s.ser = X * expS v

theorem constantCoeff_of_mem_span {S : Set TSeries} {v : ℚ⟦X⟧}
    (hv : v ∈ Submodule.span ℤ (ser '' S)) : constantCoeff v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨s, _, rfl⟩ := hx; exact s.zero'
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul n x _ hx => rw [map_zsmul, hx, smul_zero]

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
  classical
  obtain ⟨T, rfl⟩ := hfin.exists_finset_coe
  let K := FractionRing ℚ⟦X⟧
  have hinj : Function.Injective (algebraMap ℚ⟦X⟧ K) := IsFractionRing.injective _ _
  have : CharZero ℚ⟦X⟧ := algebraRat.charZero _
  have : CharZero K := charZero_of_injective_algebraMap hinj
  obtain ⟨δ, hδ, hconst⟩ := exists_delta (K := K)
  -- a `ℤ`-basis of the span
  let L : Submodule ℤ ℚ⟦X⟧ := Submodule.span ℤ (ser '' (T : Set TSeries))
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (hfin.image ser)
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ L
  let l : Module.Free.ChooseBasisIndex ℤ L → ℚ⟦X⟧ := fun i => (b i : ℚ⟦X⟧)
  have hl : ∀ i, constantCoeff (l i) = 0 := fun i => constantCoeff_of_mem_span (b i).2
  have hrepr : ∀ v (hv : v ∈ L), v = ∑ i, b.repr ⟨v, hv⟩ i • l i := by
    intro v hv
    have := congrArg (Subtype.val) (b.sum_repr ⟨v, hv⟩)
    rw [Submodule.coe_sum] at this
    exact this.symm
  choose! v hv hsv using hS
  let n : TSeries → Module.Free.ChooseBasisIndex ℤ L → ℤ := fun s i =>
    if hs : s ∈ T then b.repr ⟨v s, hv s hs⟩ i else 0
  have hvn : ∀ s ∈ T, v s = ∑ i, n s i • l i := by
    intro s hs
    simp only [n, hs, dite_true]
    exact hrepr _ _
  let y : K := algebraMap ℚ⟦X⟧ K X
  let E : Module.Free.ChooseBasisIndex ℤ L → K := fun i => algebraMap ℚ⟦X⟧ K (expS (l i))
  have hy0 : y ≠ 0 := (map_ne_zero_iff _ hinj).mpr X_ne_zero
  have hE0 : ∀ i, E i ≠ 0 := fun i => (map_ne_zero_iff _ hinj).mpr (expS_ne_zero (hl i))
  have hser : ∀ s ∈ T, algebraMap ℚ⟦X⟧ K s.ser = y * ∏ i, E i ^ n s i := by
    intro s hs
    rw [hsv s hs, map_mul, hvn s hs, algebraMap_expS_sum _ _ hl]
  -- Ax's theorem
  have hAx : AlgebraicIndependent ℚ (fun o : Option _ => o.elim y E) := by
    refine algebraicIndependent_of_exp δ hconst y ?_ (fun i => algebraMap ℚ⟦X⟧ K (l i)) E hE0 ?_ ?_ ?_
    · change δ (algebraMap ℚ⟦X⟧ K X) = 1
      rw [hδ, derivative_X, map_one]
    · intro i
      change δ (algebraMap ℚ⟦X⟧ K (expS (l i))) = algebraMap ℚ⟦X⟧ K (expS (l i)) * _
      rw [hδ, hδ, derivative_expS (hl i), map_mul]
    · intro i
      change algebraMap ℚ⟦X⟧ K (l i) ∈ spanField (fun o : Option _ => o.elim y E)
      have hyM : y ∈ spanField (fun o : Option _ => o.elim y E) :=
        Submodule.subset_span ⟨none, rfl⟩
      have hEM : ∀ i, E i ∈ spanField (fun o : Option _ => o.elim y E) :=
        fun i => Submodule.subset_span ⟨some i, rfl⟩
      have : ∀ w ∈ L, algebraMap ℚ⟦X⟧ K w ∈ spanField (fun o : Option _ => o.elim y E) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨s, hs, rfl⟩ := hx
          rw [hser s hs]
          exact mul_mem hyM (prod_mem fun i _ => zpow_mem (hEM i) _)
        | zero => rw [map_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | smul n x _ hx => rw [map_zsmul]; exact zsmul_mem hx n
      exact this _ (b i).2
    · intro m hm
      have h1 : ∑ i, (m i : K) * algebraMap ℚ⟦X⟧ K (l i) = algebraMap ℚ⟦X⟧ K (∑ i, m i • l i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul]
      rw [h1, hδ, map_eq_zero_iff _ hinj] at hm
      have h2 : ∑ i, m i • l i = 0 := by
        refine derivative.ext (by rw [hm, map_zero]) ?_
        rw [map_sum, map_zero]
        exact Finset.sum_eq_zero fun i _ => by rw [map_zsmul, hl, smul_zero]
      have h3 : ∑ i, m i • b i = 0 := by
        apply Subtype.ext
        simpa [l] using h2
      exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent m h3)
  have hE : AlgebraicIndependent ℚ E := hAx.comp some (Option.some_injective _)
  -- distinct elements of `T` give distinct Laurent monomials
  rw [linearIndepOn_finset_iff]
  intro c hc
  let N : ℕ := ∑ s ∈ T, ∑ i, (n s i).natAbs
  have hN : ∀ s ∈ T, ∀ i, 0 ≤ n s i + N := by
    intro s hs i
    have h1 : (n s i).natAbs ≤ ∑ i, (n s i).natAbs :=
      Finset.single_le_sum (f := fun i => (n s i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : ∑ i, (n s i).natAbs ≤ N :=
      Finset.single_le_sum (f := fun s => ∑ i, (n s i).natAbs) (fun _ _ => Nat.zero_le _) hs
    omega
  let e : TSeries → (Module.Free.ChooseBasisIndex ℤ L →₀ ℕ) := fun s =>
    Finsupp.equivFunOnFinite.symm fun i => (n s i + N).toNat
  have he : ∀ s ∈ T, ∀ i, ((e s i : ℕ) : ℤ) = n s i + N := fun s hs i =>
    Int.toNat_of_nonneg (hN s hs i)
  have heinj : ∀ s ∈ T, ∀ t ∈ T, e s = e t → s = t := by
    intro s hs t ht hst
    have h1 : n s = n t := by
      funext i
      have h2 := he s hs i
      rw [hst, he t ht i] at h2
      omega
    apply TSeries.ext
    rw [hsv s hs, hsv t ht, hvn s hs, hvn t ht, h1]
  have hP : (∑ s ∈ T, MvPolynomial.monomial (e s) (c s)) = 0 := by
    refine (algebraicIndependent_iff.mp hE) _ ?_
    have h1 : ∀ s ∈ T, MvPolynomial.aeval E (MvPolynomial.monomial (e s) (c s)) =
        (y⁻¹ * ∏ i, E i ^ N) * algebraMap ℚ⟦X⟧ K (c s • s.ser) := by
      intro s hs
      have h2 : ∏ i, E i ^ e s i = (∏ i, E i ^ n s i) * ∏ i, E i ^ N := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_natCast (E i) (e s i), he s hs, zpow_add₀ (hE0 i), zpow_natCast]
      have h3 : algebraMap ℚ⟦X⟧ K (c s • s.ser) =
          algebraMap ℚ K (c s) * algebraMap ℚ⟦X⟧ K s.ser := by
        rw [Algebra.smul_def, map_mul]
        exact congrArg (fun g : ℚ →+* K => g (c s) * algebraMap ℚ⟦X⟧ K s.ser)
          (Subsingleton.elim ((algebraMap ℚ⟦X⟧ K).comp (algebraMap ℚ ℚ⟦X⟧)) (algebraMap ℚ K))
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), h2,
        h3, hser s hs]
      field_simp
    rw [map_sum, Finset.sum_congr rfl h1, ← Finset.mul_sum, ← map_sum, hc, map_zero, mul_zero]
  intro s hs
  have h1 := congrArg (MvPolynomial.lcoeff ℚ (e s)) hP
  have h2 : ∀ t ∈ T, t ≠ s → MvPolynomial.lcoeff ℚ (e s) (MvPolynomial.monomial (e t) (c t)) = 0 := by
    intro t ht hts
    change (MvPolynomial.monomial (e t) (c t)).coeff (e s) = 0
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right fun h => hts (heinj s hs t ht h).symm
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem s hs h2] at h1
  change (MvPolynomial.monomial (e s) (c s)).coeff (e s) = 0 at h1
  rwa [MvPolynomial.coeff_monomial, ite_eq_left rfl] at h1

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
