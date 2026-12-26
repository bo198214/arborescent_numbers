module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# Nondegenerate zeros of polynomial systems

A system of `n` real polynomials in `n` variables of degree at most `d` in each variable has at most
`(1 + n d) ^ n` nondegenerate real zeros (`card_le_of_polynomial`).

By counting coefficients there is a nontrivial relation `∑ a(k, b) u ^ k F ^ b = 0` between the
polynomials `F₁, …, Fₙ` and a linear form `u`.  Near a nondegenerate zero `z` the values `y = F(x)` are
coordinates, and the terms of lowest order `s` in `y` give `∑_{|b| = s} a(k, b) u(z) ^ k y ^ b = 0`.  So
`u(z)` is a zero of a fixed polynomial in one variable.
-/

@[expose] public section

namespace Arborescent

open Filter Topology

/-- The derivative of `Φ` at `x` is injective. -/
def NondegAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : E → F) (x : E) : Prop := ∀ v, fderiv ℝ Φ x v = 0 → v = 0

theorem NondegAt.exists_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : E → E} {x : E} (hΦ : ContDiffAt ℝ 1 Φ x) (h : NondegAt Φ x) :
    ∃ e : E ≃L[ℝ] E, HasStrictFDerivAt Φ (e : E →L[ℝ] E) x := by
  have hinj : Function.Injective (fderiv ℝ Φ x : E →ₗ[ℝ] E) :=
    (injective_iff_map_eq_zero _).mpr h
  refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
  have h1 := hΦ.hasStrictFDerivAt (hΦ.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  convert h1 using 1
  ext v
  rfl

open MvPolynomial

variable {ι : Type*} [Fintype ι]

theorem contDiff_eval {n : ℕ∞} (p : MvPolynomial ι ℝ) :
    ContDiff ℝ n fun x : ι → ℝ => eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff

variable [DecidableEq ι]

/-- The bound for the number of nondegenerate zeros. -/
def polyBound (n d : ℕ) : ℕ := (1 + n * d) ^ n

/-- A relation between `n + 1` polynomials in `n` variables, with a bound for the degree. -/
theorem exists_relation (F : ι → MvPolynomial ι ℝ) (U : MvPolynomial ι ℝ) {d : ℕ}
    (hF : ∀ i j, degreeOf j (F i) ≤ d) (hU : ∀ j, degreeOf j U ≤ 1) {D : ℕ}
    (hD : polyBound (Fintype.card ι) d ≤ D) :
    ∃ a : Fin (D + 1) × (ι → Fin (D + 1)) → ℝ, a ≠ 0 ∧
      ∀ x, ∑ m, a m * (eval x U ^ (m.1 : ℕ) * ∏ i, eval x (F i) ^ (m.2 i : ℕ)) = 0 := by
  set n := Fintype.card ι with hn
  let M := D * (1 + n * d)
  let mon : Fin (D + 1) × (ι → Fin (D + 1)) → MvPolynomial ι ℝ := fun m =>
    U ^ (m.1 : ℕ) * ∏ i, F i ^ (m.2 i : ℕ)
  have hmon : ∀ m j, degreeOf j (mon m) ≤ M := by
    intro m j
    have h1 : degreeOf j (U ^ (m.1 : ℕ)) ≤ D := by
      refine (degreeOf_pow_le j U _).trans ?_
      calc (m.1 : ℕ) * degreeOf j U ≤ D * 1 := Nat.mul_le_mul (Nat.lt_succ_iff.mp m.1.2) (hU j)
        _ = D := mul_one D
    have h2 : degreeOf j (∏ i, F i ^ (m.2 i : ℕ)) ≤ n * (D * d) := by
      refine (degreeOf_prod_le j _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (D * d) fun i _ => ?_).trans ?_
      · exact (degreeOf_pow_le j _ _).trans
          (Nat.mul_le_mul (Nat.lt_succ_iff.mp (m.2 i).2) (hF i j))
      · rw [Finset.card_univ, smul_eq_mul]
    calc degreeOf j (mon m) ≤ D + n * (D * d) := (degreeOf_mul_le j _ _).trans (add_le_add h1 h2)
      _ = M := by simp only [M]; ring
  let L : (Fin (D + 1) × (ι → Fin (D + 1)) → ℝ) →ₗ[ℝ] ((ι → Fin (M + 1)) → ℝ) :=
    { toFun := fun a g => ∑ m, a m * eval (fun i => ((g i : ℕ) : ℝ)) (mon m)
      map_add' := fun a b => by
        ext g; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext g; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  have hker : LinearMap.ker L ≠ ⊥ := by
    refine L.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← hn]
    calc (M + 1) ^ n ≤ ((D + 1) * (1 + n * d)) ^ n := by
          refine Nat.pow_le_pow_left ?_ n
          simp only [M]
          nlinarith [Nat.zero_le (n * d)]
      _ = (1 + n * d) ^ n * (D + 1) ^ n := by rw [mul_pow, mul_comm]
      _ < (D + 1) * (D + 1) ^ n :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hD) (pow_pos (Nat.succ_pos D) n)
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨a, ha0, fun x => ?_⟩
  have hp : ∑ m, C (a m) * mon m = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (M + 1)).image fun k : ℕ => (k : ℝ)) (fun j => ?_) fun g hg => ?_
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      refine Nat.lt_succ_of_le ((degreeOf_sum_le j _ _).trans (Finset.sup_le fun m _ => ?_))
      exact (degreeOf_C_mul_le _ _ _).trans (hmon m j)
    · have h1 : ∀ i, ∃ k : Fin (M + 1), ((k : ℕ) : ℝ) = g i := fun i => by
        obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp (hg i)
        exact ⟨⟨k, Finset.mem_range.mp hk⟩, hk'⟩
      choose k hk using h1
      have h2 := congrFun (LinearMap.mem_ker.mp ha) k
      rw [map_sum]
      simp only [map_mul, eval_C]
      have h3 : (fun i => ((k i : ℕ) : ℝ)) = g := funext hk
      change ∑ m, a m * eval (fun i => ((k i : ℕ) : ℝ)) (mon m) = 0 at h2
      rwa [h3] at h2
  have h1 := congrArg (eval x) hp
  simpa only [mon, map_sum, map_mul, eval_C, map_zero, map_pow, map_prod] using h1

/-- A finite set of vectors is separated by a linear form. -/
theorem exists_separating (Z : Finset (ι → ℝ)) :
    ∃ U : MvPolynomial ι ℝ, (∀ j, degreeOf j U ≤ 1) ∧ Set.InjOn (fun z => eval z U) Z := by
  let I := {p : Z × Z // p.1 ≠ p.2}
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : I => (p.1.1 : ι → ℝ) - p.1.2)
    fun p => sub_ne_zero.mpr fun h => p.2 (Subtype.ext h)
  refine ⟨∑ i, C (f (Pi.single i 1)) * X i, fun j => ?_, fun z hz w hw hzw => ?_⟩
  · refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    rw [degreeOf_X]
    split_ifs <;> simp
  · have h1 : ∀ x : ι → ℝ, eval x (∑ i, C (f (Pi.single i 1)) * X i) = f x := fun x => by
      rw [map_sum]
      simp only [map_mul, eval_C, eval_X]
      conv_rhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    simp only [h1] at hzw
    by_contra hne
    refine hf ⟨(⟨z, hz⟩, ⟨w, hw⟩), fun h => hne (congrArg Subtype.val h)⟩ ?_
    rw [map_sub, hzw, sub_self]

omit [DecidableEq ι] in
/-- **The polynomial case.**  A system of `n` polynomials in `n` variables, of degree at most `d` in
each variable, has at most `(1 + n d) ^ n` nondegenerate zeros. -/
theorem card_le_of_polynomial (F : ι → MvPolynomial ι ℝ) {d : ℕ}
    (hF : ∀ i j, degreeOf j (F i) ≤ d) (Z : Finset (ι → ℝ))
    (hZ : ∀ z ∈ Z, (fun x i => eval x (F i)) z = 0 ∧ NondegAt (fun x i => eval x (F i)) z) :
    Z.card ≤ polyBound (Fintype.card ι) d := by
  classical
  set D := polyBound (Fintype.card ι) d with hD
  obtain ⟨U, hU, hinj⟩ := exists_separating Z
  obtain ⟨a, ha0, ha⟩ := exists_relation F U hF hU hD.ge
  -- the lowest order in `F`
  let S := Finset.univ.filter fun m => a m ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨m, hm⟩ := Function.ne_iff.mp ha0
    exact ⟨m, by simpa [S] using hm⟩
  obtain ⟨m₀, hm₀, hmin⟩ := S.exists_min_image (fun m => ∑ i, (m.2 i : ℕ)) hS
  set s := ∑ i, (m₀.2 i : ℕ) with hs
  have hmin' : ∀ m, a m ≠ 0 → s ≤ ∑ i, (m.2 i : ℕ) := fun m hm => hmin m (by simp [S, hm])
  let p : Polynomial ℝ := ∑ k : Fin (D + 1), Polynomial.C (a (k, m₀.2)) * Polynomial.X ^ (k : ℕ)
  have hcoeff : ∀ k : Fin (D + 1), p.coeff k = a (k, m₀.2) := fun k => by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      rw [ite_eq_right]
      exact fun h => hl (Fin.ext h.symm)
    · simp
  have hp0 : p ≠ 0 := fun h => by
    have h1 := hcoeff m₀.1
    rw [h, Polynomial.coeff_zero] at h1
    exact (Finset.mem_filter.mp hm₀).2 h1.symm
  have hdeg : p.natDegree ≤ D := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.2)
  -- the values of `U` are zeros of `p`
  have hroot : ∀ z ∈ Z, p.IsRoot (eval z U) := by
    intro z hz
    obtain ⟨hz0, hz1⟩ := hZ z hz
    have hcd : ContDiff ℝ 1 fun x : ι → ℝ => fun i => eval x (F i) :=
      contDiff_pi.mpr fun i => contDiff_eval (n := 1) (F i)
    obtain ⟨e, he⟩ := hz1.exists_equiv hcd.contDiffAt
    have hU' : Continuous fun x : ι → ℝ => eval x U :=
      (contDiff_eval (n := 0) U).continuous
    have key : ∀ v : ι → ℝ, ∑ m, a m * (eval z U ^ (m.1 : ℕ) *
        ((0 : ℝ) ^ (∑ i, (m.2 i : ℕ) - s) * ∏ i, v i ^ (m.2 i : ℕ))) = 0 := by
      intro v
      let H : ((ι → ℝ) × ℝ) → ℝ := fun q => ∑ m, a m * (eval q.1 U ^ (m.1 : ℕ) *
        (q.2 ^ (∑ i, (m.2 i : ℕ) - s) * ∏ i, v i ^ (m.2 i : ℕ)))
      have hH : Continuous H := by
        refine continuous_finsetSum _ fun m _ => continuous_const.mul ?_
        exact ((hU'.comp continuous_fst).pow _).mul ((continuous_snd.pow _).mul continuous_const)
      have hline : Tendsto (fun τ : ℝ => τ • v) (𝓝 0) (𝓝 ((fun x i => eval x (F i)) z)) := by
        rw [hz0]
        have : Continuous fun τ : ℝ => τ • v := by fun_prop
        simpa using this.tendsto 0
      have h1 : Tendsto (fun τ : ℝ => (he.localInverse _ _ _ (τ • v), τ)) (𝓝[≠] 0)
          (𝓝 (z, 0)) :=
        ((he.localInverse_tendsto.comp hline).mono_left nhdsWithin_le_nhds).prodMk_nhds
          nhdsWithin_le_nhds
      have h2 := (hH.tendsto (z, 0)).comp h1
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [(hline.eventually he.eventually_right_inverse).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with τ hτ hτ0
      set x := he.localInverse _ _ _ (τ • v)
      have h3 : ∀ i, eval x (F i) = τ * v i := fun i => congrFun hτ i
      have h4 := ha x
      have hτ0 : τ ≠ 0 := hτ0
      have h5 : τ ^ s * H (x, τ) = 0 := by
        rw [← h4, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : a m = 0
        · simp [hm]
        · simp only [h3, mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, ← Nat.add_sub_cancel' (hmin' m hm), pow_add,
            Nat.add_sub_cancel' (hmin' m hm)]
          ring
      exact ((mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ hτ0)).symm
    -- a polynomial in `v` that vanishes identically
    let Q : MvPolynomial ι ℝ := ∑ m : Fin (D + 1) × (ι → Fin (D + 1)),
      monomial (Finsupp.equivFunOnFinite.symm fun i => (m.2 i : ℕ))
        (a m * eval z U ^ (m.1 : ℕ) * (0 : ℝ) ^ (∑ i, (m.2 i : ℕ) - s))
    have hQ : Q = 0 := by
      refine MvPolynomial.funext fun v => ?_
      rw [map_zero, ← key v]
      simp only [Q, map_sum, eval_monomial]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      ring
    have h1 := congrArg (fun P : MvPolynomial ι ℝ =>
      P.coeff (Finsupp.equivFunOnFinite.symm fun i => (m₀.2 i : ℕ))) hQ
    simp only [Q, MvPolynomial.coeff_sum, coeff_monomial, AddMonoidAlgebra.coeff_zero,
      FunLike.coe_zero, Pi.zero_apply] at h1
    rw [Fintype.sum_prod_type] at h1
    change Polynomial.eval _ p = 0
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single m₀.2]
    · simp [← hs]
    · intro b _ hb
      rw [ite_eq_right]
      intro h
      refine hb (_root_.funext fun i => Fin.ext ?_)
      exact (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i).symm
    · simp
  calc Z.card = (Z.image fun z => eval z U).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card fun y hy => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hroot z hz))
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := p.card_roots'
    _ ≤ D := hdeg

end Arborescent
