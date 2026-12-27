module

public import ArborescentNumbers.Algorithm.Infinity
public import ArborescentNumbers.DecideEq
public import ArborescentNumbers.OrderAtInfinity

/-!
# Certificates for the order at infinity

For the order at infinity on all of `F` no algorithm is known that is proved to answer always.  This
file contains a proof system for it with a checker `Cert.check`, and proves that everything the checker
accepts is true (`Cert.sound`).  A certificate can be found by any search program.

Let `lc r y = ln r(eʸ)`.  If the word `w` has the elements `P` at its positive letters and `N` at its
negative letters then `ln (lc w y) = ln y + ∑ P - ∑ N` (`lc_word`), where `∑ P` is the sum of the functions
`lc p`.  So the comparison of two trees is reduced to the sign of such a difference.  The statements of the
system are "`∑ P - ∑ N` tends to `∞`" and "`∑ P - ∑ N ≥ 0` for large `y`".  The rules are:

* an element of `N` can be compared with an element of `P`, and all variables can be substituted;
* an element of `P` dominates all elements of `N` that are negligible in comparison with it;
* in order to prove that a difference tends to `∞` one may assume that it is bounded above.

The last rule needs Khovanskii's theorem: a difference tends to `∞` or is bounded above.
-/

@[expose] public section

namespace Arborescent

open Filter Set

/-- A difference of two tame functions tends to `∞` or is bounded above. -/
theorem Tame.tendsto_or_bounded {φ ψ : ℝ → ℝ} (h : Tame φ) (h' : Tame ψ) :
    Tendsto (fun y => φ y - ψ y) atTop atTop ∨ ∃ C : ℝ, ∀ᶠ y in atTop, φ y - ψ y ≤ C := by
  by_cases hb : ∃ C : ℝ, ∀ᶠ y in atTop, φ y - ψ y ≤ C
  · exact .inr hb
  left
  push Not at hb
  rw [tendsto_atTop]
  intro C
  obtain ⟨N, hN⟩ := h.bounded_level h'
  have hu : AnalyticOnNhd ℝ (fun y => φ y - ψ y - C) (Ioi 0) := fun y hy =>
    ((h.good y hy).2.1.sub (h'.good y hy).2.1).sub analyticAt_const
  have hz := zero_or_finite hu (N := N) fun ε Z hZ => hN (ε + C) Z fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hZ y hy
    refine ⟨h1, by linarith, fun h4 => h3 ?_⟩
    rw [deriv_sub_const, deriv_fun_sub (h.good y h1).2.1.differentiableAt
      (h'.good y h1).2.1.differentiableAt, h4, sub_self]
  rcases hz with h0 | hfin
  · filter_upwards [eventually_gt_atTop 0] with y hy
    linarith [h0 y hy]
  · obtain ⟨M, hM⟩ := hfin.bddAbove
    let M' := max M 0
    have hcont : ContinuousOn (fun y => φ y - ψ y - C) (Ioi M') := fun y hy =>
      (hu y ((le_max_right M 0).trans_lt hy)).continuousAt.continuousWithinAt
    have hne : ∀ y ∈ Ioi M', φ y - ψ y - C ≠ 0 := fun y hy h =>
      (hM ⟨(le_max_right M 0).trans_lt hy, h⟩).not_gt ((le_max_left M 0).trans_lt hy)
    obtain ⟨b, hb1, hb2⟩ := ((hb C).and_eventually (eventually_gt_atTop M')).exists
    filter_upwards [eventually_gt_atTop M'] with a ha
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hy, hy'⟩ := isPreconnected_Ioi.intermediate_value ha hb2 hcont
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    exact hne y hy hy'

/-- The function of a fractional tree in logarithmic coordinates. -/
noncomputable def lc (r : FracTree) (y : ℝ) : ℝ := logCoord (toPowInvFun r) y

theorem lc_pos (r : FracTree) {y : ℝ} (hy : 0 < y) : 0 < lc r y := logCoord_pos _ hy

theorem lc_one {y : ℝ} (hy : 0 < y) : lc 1 y = y := by
  rw [lc, toPowInvFun.map_one, logCoord_one hy]

theorem lc_mul (r s : FracTree) {y : ℝ} (hy : 0 < y) : lc (r * s) y = lc r (lc s y) := by
  rw [lc, toPowInvFun.map_mul, logCoord_mul _ _ hy]; rfl

theorem lc_add (r s : FracTree) {y : ℝ} (hy : 0 < y) :
    lc (r + s) y = lc s y * Real.exp (lc r y) := by
  rw [lc, toPowInvFun.map_add, logCoord_add _ _ hy]; rfl

theorem lc_lt (r : FracTree) {y z : ℝ} (hy : 0 < y) (hyz : y < z) : lc r y < lc r z :=
  logCoord_strictMono _ hy hyz

theorem lc_apply_inv (r : FracTree) {y : ℝ} (hy : 0 < y) : lc r (lc r⁻¹ y) = y := by
  rw [← lc_mul _ _ hy, mul_inv_cancel, lc_one hy]

theorem lc_inv_apply (r : FracTree) {y : ℝ} (hy : 0 < y) : lc r⁻¹ (lc r y) = y := by
  rw [← lc_mul _ _ hy, inv_mul_cancel, lc_one hy]

theorem tendsto_lc (r : FracTree) : Tendsto (lc r) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have hM : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [eventually_gt_atTop (lc r⁻¹ (max M 1))] with y hy
  have := lc_lt r (lc_pos _ hM) hy
  rw [lc_apply_inv r hM] at this
  exact (le_max_left _ _).trans this.le

theorem tame_lc (r : FracTree) : Tame (lc r) := by
  induction r using FracTree.induction with
  | one => exact Tame.id.congr fun y hy => (lc_one hy).symm
  | add r s hr hs => exact (hr.pow hs).congr fun y hy => (lc_add r s hy).symm
  | mul r s hr hs => exact (hr.comp hs).congr fun y hy => (lc_mul r s hy).symm
  | inv r hr => exact hr.inv fun y hy => ⟨lc_pos _ hy, lc_apply_inv r hy⟩

open Word

/-- The function of a word in logarithmic coordinates. -/
noncomputable def lw (w : Word) : ℝ → ℝ := lc (ev FracTree w)

/-- The sum of the functions of a list of words. -/
noncomputable def ssum (P : List Word) (y : ℝ) : ℝ := (P.map fun w => lw w y).sum

@[simp] theorem ssum_nil (y : ℝ) : ssum [] y = 0 := rfl
@[simp] theorem ssum_cons (p : Word) (P : List Word) (y : ℝ) :
    ssum (p :: P) y = lw p y + ssum P y := by simp [ssum]
@[simp] theorem ssum_append (P Q : List Word) (y : ℝ) : ssum (P ++ Q) y = ssum P y + ssum Q y := by
  simp [ssum]

theorem ssum_eraseIdx {P : List Word} {j : ℕ} {p : Word} (h : P[j]? = some p) (y : ℝ) :
    ssum P y = lw p y + ssum (P.eraseIdx j) y := by
  induction P generalizing j with
  | nil => simp at h
  | cons q P ih =>
    cases j with
    | zero => simp_all
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      rw [List.eraseIdx_cons_succ, ssum_cons, ssum_cons, ih h]
      ring

theorem ssum_nonneg (P : List Word) {y : ℝ} (hy : 0 < y) : 0 ≤ ssum P y := by
  induction P with
  | nil => simp
  | cons p P ih => rw [ssum_cons]; exact add_nonneg (lc_pos _ hy).le ih

theorem lw_rapp (u v : Word) {y : ℝ} (hy : 0 < y) : lw (rapp u v) y = lw u (lw v y) := by
  rw [lw, ev_rapp, lc_mul _ _ hy]; rfl

theorem ssum_map_rapp (P : List Word) (t : Word) {y : ℝ} (hy : 0 < y) :
    ssum (P.map (rapp · t)) y = ssum P (lw t y) := by
  induction P with
  | nil => rfl
  | cons p P ih => simp [ih, lw_rapp _ _ hy]

/-- `ln (lw w y) = ln y + ∑ posW w - ∑ negW w`. -/
theorem lc_word (w : Word) {y : ℝ} (hy : 0 < y) :
    lw w y * Real.exp (ssum (negW w) y) = y * Real.exp (ssum (posW w) y) := by
  induction w with
  | nil => simp [negW, posW, lw, lc_one hy]
  | cons s x w _ ih =>
    cases s with
    | true =>
      have h1 : lw (cons true x w) y = lw w y * Real.exp (lw (rapp x w) y) := by
        rw [lw, ev_cons_true', lc_add _ _ hy, lw, lw, ev_rapp]
      rw [negW, posW, h1, ssum_cons, Real.exp_add, mul_right_comm, ih]
      ring
    | false =>
      have h1 : lw w y =
          lw (cons false x w) y * Real.exp (lw (rapp x (cons false x w)) y) := by
        conv_lhs => rw [lw, ev_cons_false' x w, lc_add _ _ hy]
        rw [lw, lw, ev_rapp]
      rw [negW, posW, ssum_cons, Real.exp_add, ← mul_assoc, ← h1, ih]

theorem lw_quot (a b : Word) {y : ℝ} (hy : 0 < y) :
    lw b y = lw a y * Real.exp (ssum (quot a b).1 y - ssum (quot a b).2 y) := by
  have ha := lc_word a hy
  have hb := lc_word b hy
  have h1 := Real.exp_pos (ssum (negW b) y)
  have h2 := Real.exp_pos (ssum (posW a) y)
  rw [quot, ssum_append, ssum_append, Real.exp_sub, Real.exp_add, Real.exp_add, ← mul_div_assoc,
    eq_div_iff (mul_pos h1 h2).ne']
  linear_combination Real.exp (ssum (posW a) y) * hb - Real.exp (ssum (posW b) y) * ha

/-- The meaning of the statements. -/
def Mode.Sem : Mode → List Word → List Word → Prop
  | inf, P, N => Tendsto (fun y => ssum P y - ssum N y) atTop atTop
  | nonneg none, P, N => ∀ᶠ y in atTop, 0 ≤ ssum P y - ssum N y
  | nonneg (some p), P, N => ∀ δ : ℝ, 0 < δ → ∀ᶠ y in atTop, -(δ * lw p y) ≤ ssum P y - ssum N y

/-- The assumption that a difference is bounded above. -/
def Bounded (g : List Word × List Word) : Prop :=
  ∃ C : ℝ, ∀ᶠ y in atTop, ssum g.1 y - ssum g.2 y ≤ C

theorem eq_of_eqW {a b : Word} (h : eqW a b = true) : ev FracTree a = ev FracTree b := by
  rw [eqW, Bool.or_eq_true, isOne_iff, ev_rapp, ev_inv, inv_mul_eq_one] at h
  rcases h with h | h
  · rw [beq_iff_eq.mp h]
  · exact h

/-- The words `P` and `N` give tame functions; the summand `y` makes the empty sum tame. -/
theorem tame_ssum (P : List Word) : Tame fun y => y + ssum P y := by
  induction P with
  | nil => exact Tame.id.congr fun y _ => by simp
  | cons p P ih =>
    exact ((tame_lc (ev FracTree p)).add ih).congr fun y _ => by
      rw [ssum_cons, lw]; ring

theorem tendsto_or_bounded (P N : List Word) : Mode.inf.Sem P N ∨ Bounded (P, N) := by
  have h := (tame_ssum P).tendsto_or_bounded (tame_ssum N)
  have h1 : (fun y => y + ssum P y - (y + ssum N y)) = fun y => ssum P y - ssum N y :=
    funext fun y => by ring
  rw [h1] at h
  exact h.imp_right fun ⟨C, hC⟩ => ⟨C, hC.mono fun y hy => by linarith⟩

/-- A statement about large values of `lw t y` is a statement about large values of `y`. -/
theorem eventually_of_subst {p : ℝ → Prop} (t : Word) (h : ∀ᶠ y in atTop, p (lw t y)) :
    ∀ᶠ y in atTop, p y := by
  filter_upwards [(tendsto_lc (ev FracTree t)⁻¹).eventually h, eventually_gt_atTop 0] with y h1 hy
  rwa [lw, lc_apply_inv _ hy] at h1

theorem tendsto_lw (t : Word) : Tendsto (lw t) atTop atTop := tendsto_lc _

theorem Bounded.subst {G : List (List Word × List Word)} (hG : ∀ g ∈ G, Bounded g) (t : Word) :
    ∀ g ∈ substG t G, Bounded g := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  obtain ⟨C, hC⟩ := hG g' hg'
  refine ⟨C, ?_⟩
  filter_upwards [(tendsto_lw t).eventually hC, eventually_gt_atTop 0] with y h1 hy
  rwa [ssum_map_rapp _ _ hy, ssum_map_rapp _ _ hy]

/-- Remove a comparable pair. -/
theorem sem_nonneg_cons {d : Option Word} {P N : List Word} {n p : Word} {j : ℕ} (hj : P[j]? = some p)
    (hle : ∀ᶠ y in atTop, lw n y ≤ lw p y) (h : (Mode.nonneg d).Sem (P.eraseIdx j) N) :
    (Mode.nonneg d).Sem P (n :: N) := by
  cases d with
  | none =>
    filter_upwards [hle, h] with y h1 h2
    rw [ssum_eraseIdx hj, ssum_cons]
    linarith
  | some q =>
    intro δ hδ
    filter_upwards [hle, h δ hδ] with y h1 h2
    rw [ssum_eraseIdx hj, ssum_cons]
    linarith

/-- **Everything that the checker accepts is true.** -/
theorem Cert.sound (c : Cert) : ∀ (G : List (List Word × List Word)) (m : Mode) (P N : List Word),
    (∀ g ∈ G, Bounded g) → c.check G m P N = true → m.Sem P N := by
  induction c with
  | dom j c ih =>
    intro G m P N hG h
    cases m with
    | nonneg d => simp [check] at h
    | inf =>
      rw [check] at h
      split at h
      · rename_i p hp
        have h1 := ih _ _ _ _ hG h (1 / 2) (by norm_num)
        refine tendsto_atTop_mono' _ ?_ ((tendsto_lw p).const_mul_atTop (r := 1 / 2) (by norm_num))
        filter_upwards [h1] with y h2
        rw [ssum_eraseIdx hp]
        linarith
      · exact absurd h (by simp)
  | ctx i c ih =>
    intro G m P N hG h
    cases m with
    | nonneg d => simp [check] at h
    | inf =>
      rw [check] at h
      split at h
      · rename_i g hg
        have h1 := ih _ _ _ _ hG h
        obtain ⟨C, hC⟩ := hG g (List.mem_of_getElem? hg)
        have h2 := tendsto_atTop_add_const_right atTop (-C) h1
        refine tendsto_atTop_mono' _ ?_ h2
        filter_upwards [hC] with y h3
        simp only [ssum_append]
        linarith
      · exact absurd h (by simp)
  | assume c ih =>
    intro G m P N hG h
    cases m with
    | nonneg d => simp [check] at h
    | inf =>
      rw [check] at h
      rcases tendsto_or_bounded P N with h1 | h1
      · exact h1
      · exact ih _ _ _ _ (fun g hg => (List.mem_cons.mp hg).elim (fun h => h ▸ h1) (hG g)) h
  | ofInf c ih =>
    intro G m P N hG h
    cases m with
    | inf => simp [check] at h
    | nonneg d =>
      cases d with
      | some q => simp [check] at h
      | none =>
        rw [check] at h
        exact (ih _ _ _ _ hG h).eventually_ge_atTop 0
  | done =>
    intro G m P N hG h
    cases m with
    | inf => simp [check] at h
    | nonneg d =>
      cases N with
      | cons n N => simp [check] at h
      | nil =>
        cases d with
        | none =>
          filter_upwards [eventually_gt_atTop 0] with y hy
          rw [ssum_nil, sub_zero]
          exact ssum_nonneg P hy
        | some q =>
          intro δ hδ
          filter_upwards [eventually_gt_atTop 0] with y hy
          rw [ssum_nil, sub_zero]
          have := mul_pos hδ (lc_pos (ev FracTree q) hy)
          exact (neg_nonpos.mpr this.le).trans (ssum_nonneg P hy)
  | same j c ih =>
    intro G m P N hG h
    cases m with
    | inf => simp [check] at h
    | nonneg d =>
      cases N with
      | nil => simp [check] at h
      | cons n N =>
        rw [check] at h
        split at h
        · rename_i p hp
          rw [Bool.and_eq_true] at h
          refine sem_nonneg_cons hp (.of_forall fun y => ?_) (ih _ _ _ _ hG h.2)
          rw [lw, lw, eq_of_eqW h.1]
        · exact absurd h (by simp)
  | le j l t a b c c' ih ih' =>
    intro G m P N hG h
    cases m with
    | inf => simp [check] at h
    | nonneg d =>
      cases N with
      | nil => simp [check] at h
      | cons n N =>
        rw [check] at h
        split at h
        · rename_i p hp
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨ha, hb⟩, h⟩, h'⟩ := h
          have ha : lw a = lw (rapp l (rapp n t)) := by rw [lw, lw, eq_of_eqW ha]
          have hb : lw b = lw (rapp l (rapp p t)) := by rw [lw, lw, eq_of_eqW hb]
          have h1 := ih _ _ _ _ (Bounded.subst hG t) h
          refine sem_nonneg_cons hp (eventually_of_subst t ?_) (ih' _ _ _ _ hG h')
          filter_upwards [h1, eventually_gt_atTop 0] with y h2 hy
          have hy' : 0 < lw t y := lc_pos _ hy
          have h3 : lw (rapp l (rapp n t)) y ≤ lw (rapp l (rapp p t)) y := by
            rw [← ha, ← hb, lw_quot a b hy]
            exact le_mul_of_one_le_right (lc_pos _ hy).le (Real.one_le_exp h2)
          rw [lw_rapp _ _ hy, lw_rapp _ _ hy, lw_rapp _ _ hy, lw_rapp _ _ hy] at h3
          by_contra hlt
          exact absurd (lc_lt (ev FracTree l) (lc_pos _ hy') (not_le.mp hlt)) (not_lt.mpr h3)
        · exact absurd h (by simp)
  | negl t a b c c' ih ih' =>
    intro G m P N hG h
    cases m with
    | inf => simp [check] at h
    | nonneg d =>
      cases d with
      | none => cases N <;> simp [check] at h
      | some p =>
        cases N with
        | nil => simp [check] at h
        | cons n N =>
          simp only [check, Bool.and_eq_true] at h
          obtain ⟨⟨⟨ha, hb⟩, h⟩, h'⟩ := h
          have ha : lw a = lw (rapp n t) := by rw [lw, lw, eq_of_eqW ha]
          have hb : lw b = lw (rapp p t) := by rw [lw, lw, eq_of_eqW hb]
          have h1 := ih _ _ _ _ (Bounded.subst hG t) h
          intro δ hδ
          have h2 := ih' _ _ _ _ hG h' (δ / 2) (half_pos hδ)
          have h3 : ∀ᶠ y in atTop, lw n y ≤ δ / 2 * lw p y := by
            refine eventually_of_subst t ?_
            filter_upwards [(Real.tendsto_exp_atTop.comp h1).eventually_ge_atTop (2 / δ),
              eventually_gt_atTop 0] with y h4 hy
            rw [← lw_rapp _ _ hy, ← lw_rapp _ _ hy, ← ha, ← hb, lw_quot a b hy]
            have h5 : 0 < lw a y := lc_pos _ hy
            calc lw a y = δ / 2 * (lw a y * (2 / δ)) := by field_simp
              _ ≤ _ := by gcongr; exact h4
          filter_upwards [h2, h3] with y h4 h5
          rw [ssum_cons]
          linarith

/-- A certificate for `a ≤ b`, for two words with different values, proves that `a` is smaller than `b` at
infinity. -/
theorem Cert.ltAtInfty {c : Cert} {a b : Word} (h : c.check [] (.nonneg none) [b] [a] = true)
    (hne : ev FracTree a ≠ ev FracTree b) :
    FracTree.LtAtInfty (ev FracTree a) (ev FracTree b) := by
  have h1 := c.sound _ _ _ _ (by simp) h
  rcases FracTree.isLinearCoppiceOrder_ltAtInfty.trichotomous (ev FracTree a) (ev FracTree b)
    with h2 | h2 | h2
  · exact h2
  · exact absurd h2 hne
  · obtain ⟨x₀, h2⟩ := h2
    have h3 : ∀ᶠ y in atTop, lw b y < lw a y := by
      filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (Real.log (max x₀ 1))] with y hy hy'
      have h4 := h2 ⟨Real.exp y, Real.one_lt_exp_iff.mpr hy⟩ ((le_max_left x₀ 1).trans_lt
        ((Real.log_lt_iff_lt_exp (zero_lt_one.trans_le (le_max_right x₀ 1))).mp hy'))
      have h5 : Real.exp (lw b y) < Real.exp (lw a y) := by
        rw [lw, lw, lc, lc, exp_logCoord _ hy, exp_logCoord _ hy]
        exact h4
      exact Real.exp_lt_exp.mp h5
    obtain ⟨y, h4, h5⟩ := (h1.and h3).exists
    simp only [ssum_cons, ssum_nil] at h4
    linarith

/-- **Every answer is correct.** -/
theorem Word.compareAtInfty?_spec {k : ℕ} {a b : Word} {r : Ordering}
    (h : compareAtInfty? k a b = some r) :
    match r with
    | .lt => FracTree.LtAtInfty (ev FracTree a) (ev FracTree b)
    | .eq => ev FracTree a = ev FracTree b
    | .gt => FracTree.LtAtInfty (ev FracTree b) (ev FracTree a) := by
  unfold compareAtInfty? at h
  split_ifs at h with h1
  · obtain rfl := Option.some.inj h
    rwa [isOne_iff, ev_rapp, ev_inv, inv_mul_eq_one] at h1
  · have hne : ev FracTree a ≠ ev FracTree b := fun h' => h1 (by
      rw [isOne_iff, ev_rapp, ev_inv, h', inv_mul_cancel])
    split at h
    · split_ifs at h with h2
      obtain rfl := Option.some.inj h
      exact Cert.ltAtInfty h2 hne
    · split_ifs at h with h2
      obtain rfl := Option.some.inj h
      exact Cert.ltAtInfty h2 hne.symm
    · exact absurd h (by simp)

end Arborescent
