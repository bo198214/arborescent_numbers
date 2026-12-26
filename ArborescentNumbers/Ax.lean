module

public import ArborescentNumbers.Exponential
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Derivation.Lie

/-!
# The theorem of Ax, in the form needed here

J. Ax, *On Schanuel's conjectures*, Ann. of Math. 93 (1971): exponentials of `ℚ`-linearly
independent functions satisfy only the algebraic relations forced by dimension.

`algebraicIndependent_of_exp`: let `K` be a field of characteristic zero with a derivation `δ` whose
constants are the rational numbers, let `δ y = 1` and `δ Eᵢ = Eᵢ δ lᵢ` with `Eᵢ ≠ 0`, where no
nontrivial integral combination of the `lᵢ` is constant.  If the `lᵢ` are, at the level of
differentials, algebraic over `y` and the `Eⱼ`, then `y, E₁, …, E_d` are algebraically independent
over `ℚ`.

The proof is Ax's, with the differential forms `d lᵢ - d Eᵢ / Eᵢ` replaced by the functionals
`D ↦ D lᵢ - D Eᵢ / Eᵢ` on the space of all derivations `D` of `K`, and with the Lie derivative
along `δ` replaced by the bracket `D ↦ ⁅δ, D⁆`.
-/

@[expose] public section

namespace Arborescent

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The derivation `D` applied to a polynomial expression. -/
theorem derivation_aeval {σ : Type*} [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℚ) :
    D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using D.map_algebraMap a
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, D.leibniz, hp, smul_eq_mul, Derivation.leibniz, map_add,
      pderiv_X, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · simp
    · exact Finset.sum_congr rfl fun j _ => by ring

/-- An algebraic relation between the `x j` gives a linear relation between their differentials. -/
theorem exists_relation_of_not_algebraicIndependent {σ : Type*} [Fintype σ] (x : σ → K)
    (hx : ¬ AlgebraicIndependent ℚ x) :
    ∃ a : σ → K, a ≠ 0 ∧ ∀ D : Derivation ℚ K K, ∑ j, a j * D (x j) = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have key : ∀ n, ∀ P : MvPolynomial σ ℚ, P.totalDegree ≤ n → aeval x P = 0 → P = 0 := by
    intro n
    induction n with
    | zero =>
      intro P hn hP
      rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hn)] at hP ⊢
      rw [aeval_C] at hP
      have : P.coeff 0 = 0 := by simpa using hP
      rw [this, C_0]
    | succ n ih =>
      intro P hn hP
      have hgrad : (fun j => aeval x (pderiv j P)) = 0 := by
        by_contra h
        obtain ⟨D, hD⟩ := hcon _ h
        exact hD (by rw [← derivation_aeval, hP, map_zero])
      have hpd : ∀ j, pderiv j P = 0 := by
        intro j
        refine ih _ ?_ (congrFun hgrad j)
        refine Finset.sup_le fun m hm => ?_
        have h1 : m + Finsupp.single j 1 ∈ P.support := by
          rw [mem_support_iff, coeff_pderiv] at hm
          exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
        have h2 := le_totalDegree h1
        have h3 : ((m + Finsupp.single j 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
        omega
      have hconst : P = C (P.coeff 0) := by
        ext m
        rw [coeff_C]
        split_ifs with hm
        · rw [hm]
        · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp (Ne.symm hm)
          have hj : m j ≠ 0 := Ne.symm hj
          have hm' : m = (m - Finsupp.single j 1) + Finsupp.single j 1 := by
            ext i
            by_cases hi : j = i
            · subst hi; simp; omega
            · simp [hi]
          have := coeff_pderiv (i := j) P (m - Finsupp.single j 1)
          rw [hpd j, ← hm'] at this
          refine (mul_eq_zero.mp this.symm).resolve_right ?_
          positivity
      rw [hconst, aeval_C] at hP
      have : P.coeff 0 = 0 := by simpa using hP
      rw [hconst, this, C_0]
  exact hx (algebraicIndependent_iff.mpr fun P hP => key _ P le_rfl hP)

/-- A family of functionals on derivations that is invariant under `D ↦ ⁅δ, D⁆` and linearly
dependent over `K` satisfies a linear relation whose coefficients are constants of `δ`. -/
theorem exists_constant_relation {ι : Type*} [Fintype ι] (δ : Derivation ℚ K K)
    (h : ι → Derivation ℚ K K → K) (hδ : ∀ i D, δ (h i D) = h i ⁅δ, D⁆)
    (hdep : ∃ c : ι → K, c ≠ 0 ∧ ∀ D, ∑ i, c i * h i D = 0) :
    ∃ c : ι → K, c ≠ 0 ∧ (∀ i, δ (c i) = 0) ∧ ∀ D, ∑ i, c i * h i D = 0 := by
  classical
  -- a relation with minimal support
  have key : ∀ n, ∀ c : ι → K, (Finset.univ.filter (c · ≠ 0)).card = n → c ≠ 0 →
      (∀ D, ∑ i, c i * h i D = 0) →
      ∃ c : ι → K, c ≠ 0 ∧ (∀ i, δ (c i) = 0) ∧ ∀ D, ∑ i, c i * h i D = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hn hc hrel
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
      have hi₀ : c i₀ ≠ 0 := hi₀
      -- normalise
      set b : ι → K := fun i => (c i₀)⁻¹ * c i with hb
      have hb0 : b i₀ = 1 := inv_mul_cancel₀ hi₀
      have hbrel : ∀ D, ∑ i, b i * h i D = 0 := by
        intro D
        simp only [hb, mul_assoc]
        rw [← Finset.mul_sum, hrel D, mul_zero]
      have hdrel : ∀ D, ∑ i, δ (b i) * h i D = 0 := by
        intro D
        have h1 := congrArg δ (hbrel D)
        rw [map_sum, map_zero] at h1
        simp only [δ.leibniz, hδ, smul_eq_mul, Finset.sum_add_distrib] at h1
        rw [hbrel, zero_add] at h1
        rw [← h1]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      by_cases hz : (fun i => δ (b i)) = 0
      · refine ⟨b, fun h => ?_, fun i => congrFun hz i, hbrel⟩
        rw [h] at hb0
        exact zero_ne_one hb0
      · refine ih _ ?_ (fun i => δ (b i)) rfl hz hdrel
        rw [← hn]
        refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          intro h0
          apply hi
          simp [hb, h0]
        · have h1 : i₀ ∈ Finset.univ.filter (c · ≠ 0) := by simp [hi₀]
          have h2 := hsub h1
          simp [hb0] at h2
  obtain ⟨c, hc, hrel⟩ := hdep
  exact key _ c rfl hc hrel

omit [CharZero K] in
/-- Functionals in the span of `d + 1` linearly dependent functionals that vanish at a common point
where the span does not vanish: `d` of them are linearly dependent. -/
theorem exists_dependence {ι V : Type*} [Fintype ι] (e : Option ι → V → K) (v : V)
    (hv : e none v ≠ 0) (a : Option ι → K) (ha : a ≠ 0) (hrel : ∀ w, ∑ j, a j * e j w = 0)
    (h : ι → V → K) (hspan : ∀ i, h i ∈ Submodule.span K (Set.range e)) (hh : ∀ i, h i v = 0) :
    ∃ c : ι → K, c ≠ 0 ∧ ∀ w, ∑ i, c i * h i w = 0 := by
  by_contra hcon
  push Not at hcon
  have hind : LinearIndependent K h := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hi
    obtain ⟨w, hw⟩ := hcon g (fun h0 => hi (congrFun h0 i))
    apply hw
    have := congrFun hg w
    simpa using this
  -- together with `e none` they are still independent
  have hind' : LinearIndependent K (fun o : Option ι => o.elim (e none) h) := by
    rw [linearIndependent_option]
    refine ⟨hind, fun hmem => hv ?_⟩
    have hle : Submodule.span K (Set.range h) ≤
        LinearMap.ker (LinearMap.proj v : (V → K) →ₗ[K] K) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hh i
    exact hle hmem
  have hnind : ¬ LinearIndependent K e := by
    rw [Fintype.not_linearIndependent_iff]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    exact ⟨a, funext fun w => by simpa using hrel w, j, hj⟩
  apply hnind
  rw [linearIndependent_iff_card_le_finrank_span]
  have h1 := (linearIndependent_iff_card_eq_finrank_span.mp hind').le
  refine h1.trans ?_
  have : FiniteDimensional K (Submodule.span K (Set.range e)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range e)
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨o, rfl⟩
  cases o with
  | none => exact Submodule.subset_span ⟨none, rfl⟩
  | some i => exact hspan i

/-- **Ax's theorem**, in the form needed for Conjecture 16. -/
theorem algebraicIndependent_of_exp {ι : Type*} [Fintype ι] (δ : Derivation ℚ K K)
    (hconst : ∀ x, δ x = 0 → ∃ q : ℚ, x = q) (y : K) (hy : δ y = 1)
    (l E : ι → K) (hE0 : ∀ i, E i ≠ 0) (hE : ∀ i, δ (E i) = E i * δ (l i))
    (hspan : ∀ i, (fun D : Derivation ℚ K K => D (l i)) ∈ Submodule.span K
      (Set.range fun (o : Option ι) (D : Derivation ℚ K K) => D (o.elim y E)))
    (hind : ∀ n : ι → ℤ, δ (∑ i, n i * l i) = 0 → n = 0) :
    AlgebraicIndependent ℚ (fun o : Option ι => o.elim y E) := by
  classical
  by_contra hx
  obtain ⟨a, ha, hrel⟩ := exists_relation_of_not_algebraicIndependent _ hx
  -- the functionals `D ↦ D lᵢ - D Eᵢ / Eᵢ`
  let h : ι → Derivation ℚ K K → K := fun i D => D (l i) - (E i)⁻¹ * D (E i)
  let e : Option ι → Derivation ℚ K K → K := fun o D => D (o.elim y E)
  have hhδ : ∀ i, h i δ = 0 := by
    intro i
    simp only [h, hE, inv_mul_cancel_left₀ (hE0 i), sub_self]
  have hspan' : ∀ i, h i ∈ Submodule.span K (Set.range e) := by
    intro i
    refine Submodule.sub_mem _ (hspan i) ?_
    exact Submodule.smul_mem _ (E i)⁻¹ (Submodule.subset_span ⟨some i, rfl⟩)
  have hbr : ∀ i D, δ (h i D) = h i ⁅δ, D⁆ := by
    intro i D
    have hEi := hE0 i
    simp only [h, Derivation.commutator_apply, map_sub, δ.leibniz, δ.leibniz_inv, hE, D.leibniz,
      smul_eq_mul]
    field_simp
    ring
  have hdep := exists_dependence e δ (by simp [e, hy]) a ha hrel h hspan' hhδ
  obtain ⟨c, hc, hcδ, hcrel⟩ := exists_constant_relation δ h hbr hdep
  -- the coefficients are rational; clear denominators
  choose q hq using fun i => hconst (c i) (hcδ i)
  let N : ℕ := ∏ i, (q i).den
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (q i).den_nz
  have hint : ∀ i, ∃ n : ℤ, (n : ℚ) = N * q i := by
    intro i
    obtain ⟨k, hk⟩ : (q i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨k * (q i).num, ?_⟩
    have := Rat.mul_den_eq_num (q i)
    rw [hk]
    push_cast
    rw [← this]
    ring
  choose n hn using hint
  have hn0 : n ≠ 0 := by
    intro h0
    apply hc
    funext i
    have h1 := hn i
    rw [h0] at h1
    have h2 : q i = 0 := by
      have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
      simpa [hN'] using h1.symm
    rw [hq i, h2]
    simp
  -- `f = ∑ nᵢ lᵢ` and `F = ∏ Eᵢ ^ nᵢ` have the same differential
  set f : K := ∑ i, n i * l i with hf
  set F : K := ∏ i, E i ^ n i with hF
  have hF0 : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hE0 i)
  have hDf : ∀ D : Derivation ℚ K K, D f = ∑ i, n i * D (l i) := by
    intro D
    rw [hf, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.leibniz, D.map_intCast, smul_zero, add_zero, smul_eq_mul]
  have hDF : ∀ D : Derivation ℚ K K, D F = F * ∑ i, n i * ((E i)⁻¹ * D (E i)) := by
    intro D
    have : ∀ s : Finset ι, D (∏ i ∈ s, E i ^ n i) =
        (∏ i ∈ s, E i ^ n i) * ∑ i ∈ s, n i * ((E i)⁻¹ * D (E i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        rw [Finset.prod_insert his, Finset.sum_insert his, D.leibniz, ih, D.leibniz_zpow]
        simp only [smul_eq_mul, zsmul_eq_mul, zpow_sub_one₀ (hE0 i)]
        ring
    exact this _
  have hsame : ∀ D : Derivation ℚ K K, D F = F * D f := by
    intro D
    rw [hDF, hDf]
    congr 1
    have h1 := hcrel D
    have h2 : (N : K) * ∑ i, c i * h i D = ∑ i, n i * h i D := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (n i : K) = N * c i := by
        rw [hq i]
        exact_mod_cast congrArg (fun r : ℚ => (r : K)) (hn i)
      rw [this, mul_assoc]
    rw [h1, mul_zero] at h2
    simp only [h, mul_sub, Finset.sum_sub_distrib] at h2
    exact (sub_eq_zero.mp h2.symm).symm
  have hfδ : δ f ≠ 0 := fun h0 => hn0 (hind n h0)
  obtain ⟨D, hD1, hD2⟩ := exists_derivation_exp δ hfδ hF0 (hsame δ)
  have := hsame D
  rw [hD1, hD2, mul_one] at this
  exact hF0 this.symm

end Arborescent
