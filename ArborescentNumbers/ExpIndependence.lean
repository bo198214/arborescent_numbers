module

public import ArborescentNumbers.Ax
public import ArborescentNumbers.FormalSeries
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Exponentials of power series are linearly independent

Let `S` be a finite set of power series over `ℚ` without constant term, and suppose that every
element of `S` is a polynomial in `X` and the exponentials `exp v`, `v` in the `ℤ`-span of `S`.
Then the exponentials `exp v` are linearly independent over `ℚ` (`linearIndependent_expS`): by Ax's
theorem the exponentials of a `ℤ`-basis of the span are algebraically independent, and the `exp v`
are distinct Laurent monomials in them.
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

/-! ### Linear independence -/

theorem constantCoeff_of_mem_span {S : Set ℚ⟦X⟧} (hS : ∀ s ∈ S, constantCoeff s = 0) {v : ℚ⟦X⟧}
    (hv : v ∈ Submodule.span ℤ S) : constantCoeff v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul n x _ hx => rw [map_zsmul, hx, smul_zero]

/-- If the elements of a finite set `S` are polynomials in `X` and the exponentials of elements of
the `ℤ`-span of `S`, then these exponentials are linearly independent over `ℚ`. -/
theorem linearIndependent_expS {S : Set ℚ⟦X⟧} (hfin : S.Finite)
    (hS0 : ∀ s ∈ S, constantCoeff s = 0)
    (hS : ∀ s ∈ S, s ∈ Algebra.adjoin ℚ (insert X (expS '' (Submodule.span ℤ S : Set ℚ⟦X⟧)))) :
    LinearIndepOn ℚ expS (Submodule.span ℤ S : Set ℚ⟦X⟧) := by
  classical
  let K := FractionRing ℚ⟦X⟧
  have hinj : Function.Injective (algebraMap ℚ⟦X⟧ K) := IsFractionRing.injective _ _
  have : CharZero ℚ⟦X⟧ := algebraRat.charZero _
  have : CharZero K := charZero_of_injective_algebraMap hinj
  obtain ⟨δ, hδ, hconst⟩ := exists_delta (K := K)
  -- a `ℤ`-basis of the span
  let L : Submodule ℤ ℚ⟦X⟧ := Submodule.span ℤ S
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ hfin
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ L
  let l : Module.Free.ChooseBasisIndex ℤ L → ℚ⟦X⟧ := fun i => (b i : ℚ⟦X⟧)
  have hl : ∀ i, constantCoeff (l i) = 0 := fun i => constantCoeff_of_mem_span hS0 (b i).2
  have hrepr : ∀ v (hv : v ∈ L), v = ∑ i, b.repr ⟨v, hv⟩ i • l i := by
    intro v hv
    have := congrArg (Subtype.val) (b.sum_repr ⟨v, hv⟩)
    rw [Submodule.coe_sum] at this
    exact this.symm
  let n : ℚ⟦X⟧ → Module.Free.ChooseBasisIndex ℤ L → ℤ := fun v i =>
    if hv : v ∈ L then b.repr ⟨v, hv⟩ i else 0
  have hvn : ∀ v ∈ L, v = ∑ i, n v i • l i := by
    intro v hv
    simp only [n, hv, dite_true]
    exact hrepr _ _
  let y : K := algebraMap ℚ⟦X⟧ K X
  let E : Module.Free.ChooseBasisIndex ℤ L → K := fun i => algebraMap ℚ⟦X⟧ K (expS (l i))
  have hE0 : ∀ i, E i ≠ 0 := fun i => (map_ne_zero_iff _ hinj).mpr (expS_ne_zero (hl i))
  have hexp : ∀ v ∈ L, algebraMap ℚ⟦X⟧ K (expS v) = ∏ i, E i ^ n v i := by
    intro v hv
    conv_lhs => rw [hvn v hv, algebraMap_expS_sum _ _ hl]
  -- Ax's theorem
  have hAx : AlgebraicIndependent ℚ (fun o : Option _ => o.elim y E) := by
    refine algebraicIndependent_of_exp δ hconst y ?_ (fun i => algebraMap ℚ⟦X⟧ K (l i)) E hE0
      ?_ ?_ ?_
    · change δ (algebraMap ℚ⟦X⟧ K X) = 1
      rw [hδ, derivative_X, map_one]
    · intro i
      change δ (algebraMap ℚ⟦X⟧ K (expS (l i))) = algebraMap ℚ⟦X⟧ K (expS (l i)) * _
      rw [hδ, hδ, derivative_expS (hl i), map_mul]
    · intro i
      let M := spanField (fun o : Option _ => o.elim y E)
      change algebraMap ℚ⟦X⟧ K (l i) ∈ M
      have hyM : y ∈ M := Submodule.subset_span ⟨none, rfl⟩
      have hEM : ∀ i, E i ∈ M := fun i => Submodule.subset_span ⟨some i, rfl⟩
      have hadj : ∀ w ∈ Algebra.adjoin ℚ (insert X (expS '' (L : Set ℚ⟦X⟧))),
          algebraMap ℚ⟦X⟧ K w ∈ M := by
        intro w hw
        induction hw using Algebra.adjoin_induction with
        | mem x hx =>
          rcases hx with rfl | ⟨v, hv, rfl⟩
          · exact hyM
          · rw [hexp v hv]
            exact prod_mem fun i _ => zpow_mem (hEM i) _
        | algebraMap r =>
          have : algebraMap ℚ⟦X⟧ K (algebraMap ℚ ℚ⟦X⟧ r) = (r : K) :=
            map_ratCast ((algebraMap ℚ⟦X⟧ K).comp (algebraMap ℚ ℚ⟦X⟧)) r
          rw [this]
          exact SubfieldClass.ratCast_mem M r
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
      have : ∀ w ∈ L, algebraMap ℚ⟦X⟧ K w ∈ M := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem x hx => exact hadj x (hS x hx)
        | zero => rw [map_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | smul n x _ hx => rw [map_zsmul]; exact zsmul_mem hx n
      exact this _ (b i).2
    · intro m hm
      have h1 : ∑ i, (m i : K) * algebraMap ℚ⟦X⟧ K (l i) =
          algebraMap ℚ⟦X⟧ K (∑ i, m i • l i) := by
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
  -- distinct elements of the span give distinct Laurent monomials
  rw [linearIndepOn_iff']
  intro T c hT hc
  have hT : ∀ v ∈ T, v ∈ L := fun v hv => hT hv
  let N : ℕ := ∑ v ∈ T, ∑ i, (n v i).natAbs
  have hN : ∀ v ∈ T, ∀ i, 0 ≤ n v i + N := by
    intro v hv i
    have h1 : (n v i).natAbs ≤ ∑ i, (n v i).natAbs :=
      Finset.single_le_sum (f := fun i => (n v i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : ∑ i, (n v i).natAbs ≤ N :=
      Finset.single_le_sum (f := fun v => ∑ i, (n v i).natAbs) (fun _ _ => Nat.zero_le _) hv
    omega
  let e : ℚ⟦X⟧ → (Module.Free.ChooseBasisIndex ℤ L →₀ ℕ) := fun v =>
    Finsupp.equivFunOnFinite.symm fun i => (n v i + N).toNat
  have he : ∀ v ∈ T, ∀ i, ((e v i : ℕ) : ℤ) = n v i + N := fun v hv i =>
    Int.toNat_of_nonneg (hN v hv i)
  have heinj : ∀ v ∈ T, ∀ w ∈ T, e v = e w → v = w := by
    intro v hv w hw hvw
    have h1 : n v = n w := by
      funext i
      have h2 := he v hv i
      rw [hvw, he w hw i] at h2
      omega
    rw [hvn v (hT v hv), hvn w (hT w hw), h1]
  have hP : (∑ v ∈ T, MvPolynomial.monomial (e v) (c v)) = 0 := by
    refine (algebraicIndependent_iff.mp hE) _ ?_
    have h1 : ∀ v ∈ T, MvPolynomial.aeval E (MvPolynomial.monomial (e v) (c v)) =
        (∏ i, E i ^ N) * algebraMap ℚ⟦X⟧ K (c v • expS v) := by
      intro v hv
      have h2 : ∏ i, E i ^ e v i = (∏ i, E i ^ n v i) * ∏ i, E i ^ N := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_natCast (E i) (e v i), he v hv, zpow_add₀ (hE0 i), zpow_natCast]
      have h3 : algebraMap ℚ⟦X⟧ K (c v • expS v) =
          algebraMap ℚ K (c v) * algebraMap ℚ⟦X⟧ K (expS v) := by
        rw [Algebra.smul_def, map_mul]
        exact congrArg (fun g : ℚ →+* K => g (c v) * algebraMap ℚ⟦X⟧ K (expS v))
          (Subsingleton.elim ((algebraMap ℚ⟦X⟧ K).comp (algebraMap ℚ ℚ⟦X⟧)) (algebraMap ℚ K))
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), h2,
        h3, hexp v (hT v hv)]
      ring
    rw [map_sum, Finset.sum_congr rfl h1, ← Finset.mul_sum, ← map_sum, hc, map_zero, mul_zero]
  intro s hs
  have h1 := congrArg (MvPolynomial.lcoeff ℚ (e s)) hP
  have h2 : ∀ t ∈ T, t ≠ s →
      MvPolynomial.lcoeff ℚ (e s) (MvPolynomial.monomial (e t) (c t)) = 0 := by
    intro t ht hts
    change (MvPolynomial.monomial (e t) (c t)).coeff (e s) = 0
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right fun h => hts (heinj s hs t ht h).symm
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem s hs h2] at h1
  change (MvPolynomial.monomial (e s) (c s)).coeff (e s) = 0 at h1
  rwa [MvPolynomial.coeff_monomial, ite_eq_left rfl] at h1

end Arborescent
