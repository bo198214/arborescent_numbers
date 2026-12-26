module

public import ArborescentNumbers.ExtendDerivation
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# An exponential is algebraically independent of its exponent

Let `K` be a field of characteristic zero with a derivation `δ`, and let `δ E = E δ f` with
`E ≠ 0` and `δ f ≠ 0`, i.e. `E` behaves like `exp f` for a nonconstant `f`.  Then `f` and `E` are
algebraically independent over `ℚ`; in particular there is a derivation of `K` that sees `f` but
not `E`.
-/

@[expose] public section

namespace Arborescent

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- An element that is not a constant of some derivation is transcendental over `ℚ`. -/
theorem aeval_ne_zero_of_derivation (δ : Derivation ℚ K K) {f : K} (hf : δ f ≠ 0) :
    ∀ P : ℚ[X], aeval f P = 0 → P = 0 := by
  have key : ∀ n, ∀ P : ℚ[X], P.natDegree = n → aeval f P = 0 → P = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hn hP
      by_cases h0 : n = 0
      · rw [h0] at hn
        rw [eq_C_of_natDegree_eq_zero hn, aeval_C] at hP
        rw [eq_C_of_natDegree_eq_zero hn]
        simpa using hP
      · exfalso
        have h1 : aeval f (derivative P) = 0 := by
          have := δ.map_aeval P f
          rw [hP, map_zero, smul_eq_mul] at this
          exact (mul_eq_zero.mp this.symm).resolve_right hf
        have h2 : (derivative P).natDegree < n := hn ▸ natDegree_derivative_lt (by omega)
        have h3 := ih _ h2 _ rfl h1
        have := derivative_eq_zero.mp h3
        omega
  exact fun P => key _ P rfl

/-- Evaluation of a polynomial in `f` and `E`. -/
noncomputable def evalPair (f E : K) : ℚ[X][X] →+* K := eval₂RingHom (aeval f).toRingHom E

theorem evalPair_injective (δ : Derivation ℚ K K) {f E : K} (hf : δ f ≠ 0) (hE : E ≠ 0)
    (hδ : δ E = E * δ f) : Function.Injective (evalPair f E) := by
  rw [injective_iff_map_eq_zero]
  have hρ := aeval_ne_zero_of_derivation δ hf
  have eval_eq : ∀ (n : ℕ) (P : ℚ[X][X]), P.natDegree < n →
      evalPair f E P = ∑ i ∈ Finset.range n, aeval f (P.coeff i) * E ^ i := by
    intro n P hn
    exact eval₂_eq_sum_range' _ hn _
  have key : ∀ n, ∀ P : ℚ[X][X], P.natDegree = n → evalPair f E P = 0 → P = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hn hP
      by_contra hP0
      by_cases h0 : n = 0
      · rw [h0] at hn
        rw [eval_eq 1 P (by omega)] at hP
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hP
        have := hρ _ hP
        rw [eq_C_of_natDegree_eq_zero hn, this, C_0] at hP0
        exact hP0 rfl
      by_cases ha0 : P.coeff 0 = 0
      · -- divide by the second variable
        obtain ⟨Q, rfl⟩ := X_dvd_iff.mpr ha0
        have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hP0
        have hQ : evalPair f E Q = 0 := by
          rw [map_mul] at hP
          have hX : evalPair f E X = E := by simp [evalPair]
          rw [hX] at hP
          exact (mul_eq_zero.mp hP).resolve_left hE
        rw [natDegree_X_mul hQ0] at hn
        exact hQ0 (ih _ (by omega) Q rfl hQ)
      · -- eliminate the leading term using the derivation
        set a := P.coeff with ha
        have han : a n ≠ 0 := by
          rw [ha, ← hn]
          exact leadingCoeff_ne_zero.mpr hP0
        set u : ℚ[X] := derivative (a n) + (n : ℚ[X]) * a n with hu
        set q : ℕ → ℚ[X] := fun i =>
          a n * (derivative (a i) + (i : ℚ[X]) * a i) - u * a i with hq
        have hqn : q n = 0 := by simp only [hq, hu]; ring
        let Q : ℚ[X][X] := ∑ i ∈ Finset.range n, monomial i (q i)
        have hQcoeff : ∀ i < n, Q.coeff i = q i := by
          intro i hi
          change (∑ j ∈ Finset.range n, monomial j (q j)).coeff i = q i
          rw [finsetSum_coeff, Finset.sum_eq_single i, coeff_monomial_same]
          · exact fun j _ hj => coeff_monomial_of_ne _ hj.symm
          · exact fun h => absurd (Finset.mem_range.mpr hi) h
        have hQdeg : Q.natDegree < n := by
          refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := n - 1) _ _ ?_) (by omega)
          intro i hi
          refine (natDegree_monomial_le _).trans ?_
          have := Finset.mem_range.mp hi
          omega
        have hsum : ∑ i ∈ Finset.range (n + 1), aeval f (a i) * E ^ i = 0 := by
          rw [← eval_eq (n + 1) P (by omega), hP]
        have hsum' : ∑ i ∈ Finset.range (n + 1),
            aeval f (derivative (a i) + (i : ℚ[X]) * a i) * E ^ i = 0 := by
          have h1 : δ (∑ i ∈ Finset.range (n + 1), aeval f (a i) * E ^ i) = 0 := by
            rw [hsum, map_zero]
          have h2 : δ (∑ i ∈ Finset.range (n + 1), aeval f (a i) * E ^ i) =
              (∑ i ∈ Finset.range (n + 1),
                aeval f (derivative (a i) + (i : ℚ[X]) * a i) * E ^ i) * δ f := by
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [δ.leibniz, δ.map_aeval, δ.leibniz_pow, hδ]
            simp only [smul_eq_mul, map_add, map_mul, map_natCast, nsmul_eq_mul]
            rcases i with _ | i
            · simp
            · simp only [Nat.add_sub_cancel]; ring
          rw [h1] at h2
          exact (mul_eq_zero.mp h2.symm).resolve_right hf
        have hQ : evalPair f E Q = 0 := by
          rw [eval_eq n Q hQdeg]
          have h1 : ∑ i ∈ Finset.range n, aeval f (Q.coeff i) * E ^ i =
              ∑ i ∈ Finset.range (n + 1), aeval f (q i) * E ^ i := by
            rw [Finset.sum_range_succ, hqn, map_zero, zero_mul, add_zero]
            exact Finset.sum_congr rfl fun i hi => by rw [hQcoeff i (Finset.mem_range.mp hi)]
          have h2 : ∑ i ∈ Finset.range (n + 1), aeval f (q i) * E ^ i =
              aeval f (a n) * (∑ i ∈ Finset.range (n + 1),
                aeval f (derivative (a i) + (i : ℚ[X]) * a i) * E ^ i) -
              aeval f u * ∑ i ∈ Finset.range (n + 1), aeval f (a i) * E ^ i := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [hq, map_sub, map_mul]
            ring
          rw [h1, h2, hsum, hsum']
          ring
        have hQ0 := ih _ hQdeg Q rfl hQ
        have h0' : q 0 = 0 := by rw [← hQcoeff 0 (by omega), hQ0, coeff_zero]
        -- compare degrees in `a n * (a 0)' - (a n)' * a 0 = n * (a n * a 0)`
        have hrel : a n * derivative (a 0) - derivative (a n) * a 0 =
            (n : ℚ[X]) * (a n * a 0) := by
          simp only [hq, hu] at h0'
          push_cast at h0'
          linear_combination h0'
        have hprod : a n * a 0 ≠ 0 := mul_ne_zero han ha0
        have hd1 : (a n * derivative (a 0)).degree < (a n * a 0).degree := by
          rw [degree_mul, degree_mul]
          exact WithBot.add_lt_add_left (degree_ne_bot.mpr han) (degree_derivative_lt ha0)
        have hd2 : (derivative (a n) * a 0).degree < (a n * a 0).degree := by
          rw [degree_mul, degree_mul]
          exact WithBot.add_lt_add_right (degree_ne_bot.mpr ha0) (degree_derivative_lt han)
        have hd3 : ((n : ℚ[X]) * (a n * a 0)).degree = (a n * a 0).degree := by
          have hC : (n : ℚ[X]) = C (n : ℚ) := by simp
          rw [hC, degree_C_mul (by exact_mod_cast h0)]
        have := lt_of_le_of_lt (degree_sub_le _ _) (max_lt hd1 hd2)
        rw [hrel, hd3] at this
        exact lt_irrefl _ this
  exact fun P => key _ P rfl

/-- There is a derivation that kills the exponential `E`, but not its exponent `f`. -/
theorem exists_derivation_exp (δ : Derivation ℚ K K) {f E : K} (hf : δ f ≠ 0) (hE : E ≠ 0)
    (hδ : δ E = E * δ f) : ∃ D : Derivation ℚ K K, D f = 1 ∧ D E = 0 := by
  let : Algebra ℚ[X][X] K := (evalPair f E).toAlgebra
  have : FaithfulSMul ℚ[X][X] K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (evalPair_injective δ hf hE hδ)
  let ψ : ℚ[X][X] →+* Dual K := eval₂RingHom
    (eval₂RingHom ((Dual.inl (K := K)).comp (algebraMap ℚ K)) (Dual.mk f 1)) (Dual.inl E)
  have hψ : ∀ a, Dual.val (ψ a) = algebraMap ℚ[X][X] K a := by
    intro a
    have : (Dual.val (K := K)).comp ψ = evalPair f E := by
      refine Polynomial.ringHom_ext (fun p => ?_) (by simp [ψ, evalPair])
      have : ((Dual.val (K := K)).comp ψ).comp C = (evalPair f E).comp C := by
        refine Polynomial.ringHom_ext (fun r => ?_) (by simp [ψ, evalPair])
        simp [ψ, evalPair]
      exact congrArg (fun g : ℚ[X] →+* K => g p) this
    exact congrArg (fun g : ℚ[X][X] →+* K => g a) this
  obtain ⟨D, hD⟩ := exists_derivation ψ hψ
  refine ⟨D, ?_, ?_⟩
  · have h1 : algebraMap ℚ[X][X] K (C X) = f := by
      change evalPair f E (C X) = f
      simp [evalPair]
    rw [← h1, hD]
    simp [ψ]
  · have h1 : algebraMap ℚ[X][X] K X = E := by
      change evalPair f E X = E
      simp [evalPair]
    rw [← h1, hD]
    simp [ψ]

end Arborescent
