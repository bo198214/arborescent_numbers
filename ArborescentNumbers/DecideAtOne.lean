module

public import ArborescentNumbers.DecideEq
public import ArborescentNumbers.OrderAtOne

/-!
# The order at `1` is decidable

The order `FracTree.LtAtOne` compares two functions close to `1`.  In logarithmic coordinates every
fractional tree has an expansion at `0` with rational coefficients, and the first coefficient in
which two expansions differ decides.

* `Word.evalT w N p` computes the first `N` coefficients of `w ∘ p` from those of `p`.  For a letter
  `[x]∼` it solves the equation `q · exp (x ∘ q) = p` coefficient by coefficient.
* `Word.cmpAtOne` first decides the equality in `F`.  If the trees are different then their
  expansions are different, so the search for the first different coefficient ends.
-/

@[expose] public section

namespace Arborescent

open PowerSeries

/-- The first `N` coefficients of `a` and `φ` agree. -/
def Agree (N : ℕ) (a : Array ℚ) (φ : ℚ⟦X⟧) : Prop := ∀ n < N, cf a n = coeff n φ

theorem Agree.mono {N M : ℕ} {a : Array ℚ} {φ : ℚ⟦X⟧} (h : Agree N a φ) (hM : M ≤ N) :
    Agree M a φ := fun n hn => h n (by omega)

theorem cf_ofFn {N n : ℕ} (f : Fin N → ℚ) (hn : n < N) : cf (Array.ofFn f) n = f ⟨n, hn⟩ := by
  simp [cf, hn]

theorem cf_push {a : Array ℚ} {x : ℚ} {n : ℕ} :
    cf (a.push x) n = if n = a.size then x else cf a n := by
  unfold cf
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

theorem sumTo_eq (n : ℕ) (f : ℕ → ℚ) : sumTo n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem mulCoeff_eq {a b : Array ℚ} {φ ψ : ℚ⟦X⟧} {n : ℕ} (ha : Agree (n + 1) a φ)
    (hb : ∀ i ≤ n, cf a i = 0 ∨ cf b (n - i) = coeff (n - i) ψ) :
    mulCoeff a b n = coeff n (φ * ψ) := by
  rw [mulCoeff, sumTo_eq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i φ * coeff j ψ)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i < n + 1 := Finset.mem_range.mp hi
  rcases hb i (by omega) with h | h
  · rw [← ha i hi, h, zero_mul, zero_mul]
  · rw [ha i hi, h]

theorem Agree.mulT {N : ℕ} {a b : Array ℚ} {φ ψ : ℚ⟦X⟧} (ha : Agree N a φ) (hb : Agree N b ψ) :
    Agree N (mulT N a b) (φ * ψ) := fun n hn => by
  rw [Arborescent.mulT, cf_ofFn _ hn]
  exact mulCoeff_eq (ha.mono (by omega)) fun i _ => .inr (hb _ (by omega))

theorem size_expT (a : Array ℚ) (N : ℕ) : (expT a N).size = N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => rw [expT, Array.size_push, ih]

theorem coeff_expS_succ {φ : ℚ⟦X⟧} (h : constantCoeff φ = 0) (n : ℕ) :
    coeff (n + 1) (expS φ) =
      (∑ k ∈ Finset.range (n + 1), coeff (n - k) (expS φ) * (coeff (k + 1) φ * (k + 1))) /
        (n + 1) := by
  have h1 := congrArg (coeff n) (derivative_expS h)
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_swap.symm,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff (Prod.swap (i, j)).1 (expS φ) * coeff (Prod.swap (i, j)).2 (d⁄dX φ))] at h1
  rw [eq_div_iff (by positivity), h1]
  exact Finset.sum_congr rfl fun k _ => by rw [Prod.swap, coeff_derivative]

theorem Agree.expT {N : ℕ} {a : Array ℚ} {φ : ℚ⟦X⟧} (ha : Agree N a φ)
    (h0 : constantCoeff φ = 0) : Agree N (expT a N) (expS φ) := by
  induction N with
  | zero => intro n hn; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro n hn
      obtain rfl : n = 0 := by omega
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_expS h0]
      rfl
    | succ m =>
      have ih := ih (ha.mono (by omega))
      intro n hn
      rw [Arborescent.expT, cf_push, size_expT]
      split_ifs with h
      · subst h
        rw [coeff_expS_succ h0, sumTo_eq]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk : k < m + 1 := Finset.mem_range.mp hk
        rw [ih _ (by omega), ha _ (by omega)]
      · exact ih n (by omega)

theorem cf_negT (a : Array ℚ) (n : ℕ) : cf (negT a) n = -cf a n := by
  unfold cf negT
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[n]? <;> simp

theorem Agree.negT {N : ℕ} {a : Array ℚ} {φ : ℚ⟦X⟧} (ha : Agree N a φ) :
    Agree N (negT a) (-φ) := fun n hn => by rw [cf_negT, ha n hn, map_neg]

theorem size_solveT (f : ℕ → Array ℚ → Array ℚ) (q : Array ℚ) (N : ℕ) :
    (solveT f q N).size = N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [solveT, Array.size_push, ih]

theorem agree_solveT {f : ℕ → Array ℚ → Array ℚ} {q : Array ℚ} {N : ℕ} {ρ σ χ : ℚ⟦X⟧}
    (hf : ∀ k p, Agree k p ρ → Agree k (f k p) σ) (hq : Agree N q χ) (hσ : constantCoeff σ = 0)
    (hχ : constantCoeff χ = 0) (h : ρ = χ * expS (-σ)) : Agree N (solveT f q N) ρ := by
  induction N with
  | zero => intro n hn; omega
  | succ k ih =>
    have ih := ih (hq.mono (by omega))
    intro n hn
    rw [solveT, cf_push, size_solveT]
    split_ifs with hnk
    · subst hnk
      rw [h]
      refine mulCoeff_eq hq fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · left
        rw [hq 0 (by omega), coeff_zero_eq_constantCoeff_apply, hχ]
      · right
        exact ((hf n _ ih).negT.expT (by rw [map_neg, hσ, neg_zero])) _ (by omega)
    · exact ih n (by omega)

namespace Word

theorem agree_evalT (w : Word) : ∀ (N : ℕ) (p : Array ℚ) (ψ : TSeries), Agree N p ψ.ser →
    Agree N (evalT w N p) (ev TSeries w * ψ).ser := by
  induction w with
  | nil => intro N p ψ h; rwa [ev_nil, one_mul]
  | cons s x w ihx ihw =>
    intro N p ψ h
    have hq := ihw N p ψ h
    cases s with
    | true =>
      have h1 : (ev TSeries (cons true x w) * ψ).ser =
          (ev TSeries w * ψ).ser * expS (ev TSeries x * (ev TSeries w * ψ)).ser := by
        rw [ev_cons_true, mul_assoc, add_mul, one_mul, TSeries.ser_add]
      rw [h1]
      exact hq.mulT ((ihx N _ _ hq).expT (TSeries.zero' _))
    | false =>
      set ρ := ev TSeries (cons false x w) * ψ with hρ
      have h1 : ev TSeries w * ψ = ev TSeries x * ρ + ρ := by
        rw [hρ, ev_cons_false' x w, add_mul, mul_assoc]
      refine agree_solveT (σ := (ev TSeries x * ρ).ser) (fun k p' hp' => ihx k p' ρ hp') hq
        (TSeries.zero' _) (TSeries.zero' _) ?_
      rw [h1, TSeries.ser_add, mul_assoc, mul_comm (expS _), expS_neg_mul (TSeries.zero' _), mul_one]

theorem agree_series (w : Word) (N : ℕ) : Agree N (series w N) (ev TSeries w).ser := by
  have h : Agree N #[0, 1] (1 : TSeries).ser := by
    intro n _
    rw [TSeries.ser_one, coeff_X]
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => simp [cf]
  have h1 := agree_evalT w N _ 1 h
  rwa [mul_one] at h1

theorem firstDiff_some {u v : Word} {N n : ℕ} (h : firstDiff u v N = some n) :
    coeff n (ev TSeries u).ser ≠ coeff n (ev TSeries v).ser ∧
      ∀ m < n, coeff m (ev TSeries u).ser = coeff m (ev TSeries v).ser := by
  unfold firstDiff at h
  rw [List.find?_range_eq_some] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hn : n < N := List.mem_range.mp h2
  refine ⟨?_, fun m hm => ?_⟩
  · rw [← agree_series u N n hn, ← agree_series v N n hn]
    simpa using h1
  · rw [← agree_series u N m (by omega), ← agree_series v N m (by omega)]
    simpa using h3 m hm

theorem exists_firstDiff {u v : Word} (h : ev FracTree u ≠ ev FracTree v) :
    ∃ k, (firstDiff u v (2 ^ k)).isSome := by
  have hne : (ev TSeries u).ser ≠ (ev TSeries v).ser := by
    intro h1
    refine h (FracTree.injective_formal (FracTree.lift TSeries) ?_)
    rw [map_ev, map_ev]
    exact TSeries.ext h1
  have hex : ∃ n, coeff n (ev TSeries u).ser ≠ coeff n (ev TSeries v).ser := by
    by_contra hcon
    push Not at hcon
    exact hne (PowerSeries.ext hcon)
  obtain ⟨n, hn⟩ := hex
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  refine ⟨n, ?_⟩
  unfold firstDiff
  rw [List.find?_isSome]
  refine ⟨n, List.mem_range.mpr hlt, ?_⟩
  rw [agree_series u _ n hlt, agree_series v _ n hlt]
  simpa using hn

/-- The algorithm: compares the functions of two words close to `1`. -/
def cmpAtOne (u v : Word) : Ordering :=
  if h : isOne (u ++ inv v) = true then .eq
  else
    cmpSeries u v (2 ^ Nat.find (exists_firstDiff (u := u) (v := v) fun h' => h (by
      rw [isOne_iff, ev_append, ev_inv, h', mul_inv_cancel])))

end Word

/-- The first different coefficient decides. -/
theorem FracTree.ltAtOne_of_coeff {r s : FracTree} {n : ℕ}
    (h0 : ∀ m < n, coeff m (FracTree.lift TSeries r).ser = coeff m (FracTree.lift TSeries s).ser)
    (hn : coeff n (FracTree.lift TSeries r).ser < coeff n (FracTree.lift TSeries s).ser) :
    FracTree.LtAtOne r s := by
  apply ltAtOne_of_eventually
  refine (((hasExpansion s).sub (hasExpansion r)).eventually_pos (n := n) (fun m hm => ?_)
    ?_).mono fun y hy => sub_pos.mp hy
  · rw [map_sub, h0 m hm, sub_self]
  · rw [map_sub]; exact sub_pos.mpr hn

/-- A difference of the first coefficients decides. -/
theorem Word.cmpSeries_spec (u v : Word) (N : ℕ) :
    match cmpSeries u v N with
    | .lt => FracTree.LtAtOne (ev FracTree u) (ev FracTree v)
    | .eq => firstDiff u v N = none
    | .gt => FracTree.LtAtOne (ev FracTree v) (ev FracTree u) := by
  unfold cmpSeries
  cases hn : firstDiff u v N with
  | none => rfl
  | some n =>
    dsimp only
    obtain ⟨h1, h2⟩ := firstDiff_some hn
    have hnN : n < N := by
      unfold firstDiff at hn
      exact List.mem_range.mp (List.mem_of_find?_eq_some hn)
    rw [agree_series u _ n hnN, agree_series v _ n hnN]
    split_ifs with hlt
    · exact FracTree.ltAtOne_of_coeff (n := n) (by simpa only [map_ev] using h2)
        (by simpa only [map_ev] using hlt)
    · exact FracTree.ltAtOne_of_coeff (n := n) (by simpa only [map_ev] using fun m hm => (h2 m hm).symm)
        (by simpa only [map_ev] using lt_of_le_of_ne (not_lt.mp hlt) h1.symm)

/-- **Correctness of the algorithm.** -/
theorem Word.cmpAtOne_spec (u v : Word) :
    match cmpAtOne u v with
    | .lt => FracTree.LtAtOne (ev FracTree u) (ev FracTree v)
    | .eq => ev FracTree u = ev FracTree v
    | .gt => FracTree.LtAtOne (ev FracTree v) (ev FracTree u) := by
  unfold cmpAtOne
  by_cases h : isOne (u ++ inv v) = true
  · rw [dite_eq_left h]
    rwa [isOne_iff, ev_append, ev_inv, mul_inv_eq_one] at h
  · rw [dite_eq_right h]
    have hex := exists_firstDiff (u := u) (v := v) fun h' => h (by
      rw [isOne_iff, ev_append, ev_inv, h', mul_inv_cancel])
    have h1 := cmpSeries_spec u v (2 ^ Nat.find hex)
    cases hc : cmpSeries u v (2 ^ Nat.find hex) with
    | lt => rwa [hc] at h1
    | gt => rwa [hc] at h1
    | eq =>
      rw [hc] at h1
      have h2 := Nat.find_spec hex
      rw [show firstDiff u v (2 ^ Nat.find hex) = none from h1] at h2
      exact absurd h2 (by simp)

/-- **Every answer of the version with a bound is correct.** -/
theorem Word.compareAtOne?_spec {k : ℕ} {u v : Word} {r : Ordering}
    (h : compareAtOne? k u v = some r) :
    match r with
    | .lt => FracTree.LtAtOne (ev FracTree u) (ev FracTree v)
    | .eq => ev FracTree u = ev FracTree v
    | .gt => FracTree.LtAtOne (ev FracTree v) (ev FracTree u) := by
  unfold compareAtOne? at h
  split_ifs at h with h1
  · obtain rfl := Option.some.inj h
    rwa [isOne_iff, ev_rapp, ev_inv, inv_mul_eq_one] at h1
  · obtain ⟨j, _, hj⟩ := List.exists_of_findSome?_eq_some h
    have h2 := cmpSeries_spec u v (2 ^ j)
    cases hc : cmpSeries u v (2 ^ j) with
    | eq => rw [hc] at hj; exact absurd hj (by simp)
    | lt =>
      rw [hc] at h2 hj
      obtain rfl := Option.some.inj hj
      exact h2
    | gt =>
      rw [hc] at h2 hj
      obtain rfl := Option.some.inj hj
      exact h2

/-- With sufficiently many coefficients the version with a bound gives an answer. -/
theorem Word.exists_compareAtOne? (u v : Word) : ∃ k, (compareAtOne? k u v).isSome := by
  by_cases h : isOne (rapp (inv u) v) = true
  · exact ⟨0, by rw [compareAtOne?, ite_eq_left h]; rfl⟩
  · obtain ⟨k, hk⟩ := exists_firstDiff (u := u) (v := v) fun h' => h (by
      rw [isOne_iff, ev_rapp, ev_inv, h', inv_mul_cancel])
    refine ⟨k, ?_⟩
    rw [compareAtOne?, ite_eq_right h, List.findSome?_isSome_iff]
    refine ⟨k, List.mem_range.mpr k.lt_succ_self, ?_⟩
    have h2 := cmpSeries_spec u v (2 ^ k)
    cases hc : cmpSeries u v (2 ^ k) with
    | lt => rfl
    | gt => rfl
    | eq =>
      rw [hc] at h2
      rw [show firstDiff u v (2 ^ k) = none from h2] at hk
      exact absurd hk (by simp)

theorem Word.cmpAtOne_eq_lt (u v : Word) :
    cmpAtOne u v = .lt ↔ FracTree.LtAtOne (ev FracTree u) (ev FracTree v) := by
  have h := cmpAtOne_spec u v
  have hO := FracTree.isLinearCoppiceOrder_ltAtOne
  cases hc : cmpAtOne u v with
  | lt => rw [hc] at h; simpa using h
  | eq =>
    rw [hc] at h
    simp only [reduceCtorEq, false_iff]
    rw [show ev FracTree u = ev FracTree v from h]
    exact hO.irrefl _
  | gt =>
    rw [hc] at h
    simp only [reduceCtorEq, false_iff]
    exact fun h' => hO.irrefl _ (hO.trans _ _ _ h h')

/-- **The order at `1` is decidable on `F`.** -/
instance : DecidableRel FracTree.LtAtOne := fun r s =>
  Quotient.recOnSubsingleton₂ (motive := fun r s => Decidable (FracTree.LtAtOne r s)) r s fun a b =>
    decidable_of_iff (a.toWord.cmpAtOne b.toWord = .lt) (by
      rw [Word.cmpAtOne_eq_lt, CTerm.ev_toWord, CTerm.ev_toWord, ← CTerm.mk_eq_eval,
        ← CTerm.mk_eq_eval])

end Arborescent
