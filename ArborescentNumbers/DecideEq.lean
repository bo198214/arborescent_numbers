module

public import ArborescentNumbers.ClosedSet

/-!
# Equality of fractional trees is decidable

`Word.isOne` is an algorithm that decides whether a word has the value `1` in `F`.  A negative and a
positive letter of the word `w` cut `w` into pieces, and `Word.pairWord` combines some of the pieces
to a shorter word.  The algorithm looks for a matching of the negative with the positive letters such
that the words of all matched pairs have the value `1`, which is checked recursively.

* If there is such a matching then `w = 1`; this is the argument of `Loop.lean`.
* Words are freely reduced first, and a word whose series starts differently from the series of `1` is
  rejected at once.
* If `w = 1` then the elements of the letters agree as multisets, because brackets in `F` determine
  the multiset.  Hence there is such a matching, and a greedy search finds it.

`FracTree.instDecidableEq` is the resulting decision procedure for the equality in `F`.
-/

@[expose] public section

namespace Arborescent

/-- Brackets of fractional trees determine the multiset. -/
theorem FracTree.bracket_injective {α β : Multiset FracTree} (h : bracket α = bracket β) :
    α = β := by
  set π := FracTree.lift TSeries
  have h' : bracket (α.map π) = bracket (β.map π) := by
    have := congrArg π h
    unfold bracket at this ⊢
    rwa [π.map_shift, π.map_shift, π.map_one] at this
  obtain ⟨S, hS, hS', hm⟩ := exists_closed_multiset π (α + β)
  refine Multiset.map_injective (FracTree.injective_formal π)
    (hS'.eq_of_sum_eq hS ?_ ?_ (TSeries.sum_eq_of_bracket_eq h'))
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp ha
    exact hm t (Multiset.mem_add.mpr (Or.inl ht))
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp ha
    exact hm t (Multiset.mem_add.mpr (Or.inr ht))

section Matching

variable {α β γ : Type*}

theorem extractFirst_some {p : β → Bool} {l : List β} {x : β × List β}
    (h : extractFirst p l = some x) : p x.1 ∧ l.Perm (x.1 :: x.2) := by
  induction l generalizing x with
  | nil => simp [extractFirst] at h
  | cons b bs ih =>
    unfold extractFirst at h
    split_ifs at h with hb
    · obtain rfl := Option.some.inj h
      exact ⟨hb, .refl _⟩
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := ih hy
      exact ⟨h1, (h2.cons b).trans (.swap _ _ _)⟩

theorem extractFirst_none {p : β → Bool} {l : List β} (h : extractFirst p l = none) :
    ∀ b ∈ l, ¬ p b := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    unfold extractFirst at h
    split_ifs at h with hb
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hb
    · exact ih (Option.map_eq_none_iff.mp h) c hc

theorem rel_of_matchLists {r : α → β → Bool} {as : List α} {bs : List β}
    (h : matchLists r as bs = true) : Multiset.Rel (fun a b => r a b = true) ↑as ↑bs := by
  induction as generalizing bs with
  | nil =>
    obtain rfl := List.isEmpty_iff.mp h
    exact Multiset.Rel.zero
  | cons a as ih =>
    unfold matchLists at h
    split at h
    · exact absurd h (by simp)
    · rename_i x hx
      obtain ⟨h1, h2⟩ := extractFirst_some hx
      rw [Multiset.coe_eq_coe.mpr h2, ← Multiset.cons_coe, ← Multiset.cons_coe]
      exact Multiset.Rel.cons h1 (ih h)

theorem matchLists_of_perm {r : α → β → Bool} {f : α → γ} {g : β → γ} {as : List α} {bs : List β}
    (hr : ∀ a ∈ as, ∀ b ∈ bs, (r a b = true ↔ f a = g b)) (h : (as.map f).Perm (bs.map g)) :
    matchLists r as bs = true := by
  induction as generalizing bs with
  | nil =>
    have : bs = [] := by simpa using h.symm.eq_nil
    simp [matchLists, this]
  | cons a as ih =>
    unfold matchLists
    split
    · rename_i hx
      have h1 : f a ∈ bs.map g := h.subset (by simp)
      obtain ⟨b, hb, hab⟩ := List.mem_map.mp h1
      exact absurd ((hr a (by simp) b hb).mpr hab.symm) (extractFirst_none hx b hb)
    · rename_i x hx
      obtain ⟨h1, h2⟩ := extractFirst_some hx
      have h3 : f a = g x.1 := (hr a (by simp) x.1 (h2.symm.subset (by simp))).mp h1
      refine ih (fun a' ha' b hb => hr a' (by simp [ha']) b (h2.symm.subset (by simp [hb]))) ?_
      have h4 := h.trans (h2.map g)
      rw [List.map_cons, List.map_cons, h3] at h4
      exact h4.cons_inv

end Matching

namespace Jet

instance : Group Jet :=
  @Group.ofLeftAxioms Jet ⟨mul⟩ ⟨inv⟩ ⟨one⟩
    (fun f g h => by
      change mul (mul f g) h = mul f (mul g h)
      ext <;> simp only [mul] <;> ring)
    (fun f => by
      change mul one f = f
      ext <;> simp only [mul, one] <;> ring)
    (fun f => by
      change mul (inv f) f = one
      ext <;> simp only [mul, inv, one] <;> ring)

instance : Add Jet := ⟨add⟩

theorem mul_def (f g : Jet) : f * g = mul f g := rfl
theorem add_def (f g : Jet) : f + g = add f g := rfl

/-- The first coefficients form a left-commutative coppice. -/
instance : LcCoppice Jet where
  right_distrib f g h := by ext <;> simp only [mul_def, add_def, mul, add] <;> ring
  add_left_comm f g h := by ext <;> simp only [add_def, add] <;> ring

end Jet

namespace Word

theorem jet_eq_ev (w : Word) : jet w = ev Jet w := by
  induction w with
  | nil => rfl
  | cons s x w hx hw => cases s <;> (rw [jet, ev, hx, hw]; rfl)

theorem ev_rcons (X : Type*) [LcCoppice X] (s : Bool) (x w : Word) :
    ev X (rcons s x w) = ev X (cons s x w) := by
  cases w with
  | nil => rfl
  | cons s' x' w' =>
    rw [rcons]
    split_ifs with h
    · obtain ⟨h1, rfl⟩ := h
      cases s <;> cases s' <;> simp_all [ev]
    · rfl

theorem ev_rapp (X : Type*) [LcCoppice X] (u v : Word) : ev X (rapp u v) = ev X u * ev X v := by
  induction u with
  | nil => simp [rapp]
  | cons s x w _ ih => rw [rapp, ev_rcons]; cases s <;> simp [ev, ih, mul_assoc]

theorem ev_red (X : Type*) [LcCoppice X] (w : Word) : ev X (red w) = ev X w := by
  induction w with
  | nil => rfl
  | cons s x w hx hw => rw [red, ev_rcons]; cases s <;> simp [ev, hx, hw]

theorem size_rcons (s : Bool) (x w : Word) : size (rcons s x w) ≤ size (cons s x w) := by
  cases w with
  | nil => exact le_rfl
  | cons s' x' w' =>
    rw [rcons]
    split_ifs
    · simp only [size]; omega
    · exact le_rfl

theorem size_red (w : Word) : size (red w) ≤ size w := by
  induction w with
  | nil => exact le_rfl
  | cons s x w hx hw =>
    refine (size_rcons _ _ _).trans ?_
    simp only [size]
    omega

@[simp] theorem len_append (u v : Word) : len (u ++ v) = len u + len v := by
  induction u with
  | nil => simp [len]
  | cons s x w _ ih => simp [len, ih]; omega

theorem take_append (u v : Word) : take (len u) (u ++ v) = u := by
  induction u with
  | nil => rfl
  | cons s x w _ ih => simp [len, take, ih]

theorem append_assoc' (u v w : Word) : u ++ v ++ w = u ++ (v ++ w) := by
  induction u with
  | nil => rfl
  | cons s x u _ ih => simp [ih]

theorem eq_of_mem_cuts {s : Bool} {u w : Word} {c : Word × Word × Word} (h : c ∈ cuts s u w) :
    u ++ w = c.1 ++ cons s c.2.1 c.2.2 := by
  induction w generalizing u with
  | nil => simp [cuts] at h
  | cons s' x t _ ih =>
    have key : c ∈ cuts s (u ++ cons s' x nil) t → u ++ cons s' x t = c.1 ++ cons s c.2.1 c.2.2 := by
      intro h
      rw [← ih h, append_assoc']
      rfl
    unfold cuts at h
    split_ifs at h with hs
    · rcases List.mem_cons.mp h with rfl | h
      · rw [hs]
      · exact key h
    · exact key h

section Eval

variable {X : Type*} [LcCoppice X]

/-- The element of a negative letter, compare `Word.neg`. -/
def negVal (X : Type*) [LcCoppice X] (c : Word × Word × Word) : ℕ × X :=
  (len c.2.2, ev X c.2.1 * ev X (cons false c.2.1 c.2.2))

/-- The element of a positive letter, compare `Word.pos`. -/
def posVal (X : Type*) [LcCoppice X] (c : Word × Word × Word) : ℕ × X :=
  (len c.2.2, ev X c.2.1 * ev X c.2.2)

theorem neg_eq_cuts (u w : Word) : neg X w = ((cuts false u w).map (negVal X) : List _) := by
  induction w generalizing u with
  | nil => rfl
  | cons s x t _ ih =>
    cases s with
    | true => simpa [neg, cuts] using ih _
    | false =>
      simp only [neg, cuts, ih (u ++ cons false x nil)]
      rfl

theorem pos_eq_cuts (u w : Word) : pos X w = ((cuts true u w).map (posVal X) : List _) := by
  induction w generalizing u with
  | nil => rfl
  | cons s x t _ ih =>
    cases s with
    | true =>
      simp only [pos, cuts, ih (u ++ cons true x nil)]
      rfl
    | false => simpa [pos, cuts] using ih _

end Eval

/-- Two decompositions of the same word are comparable. -/
theorem exists_of_append_eq {u₁ u₂ a b : Word} (h : u₁ ++ a = u₂ ++ b) (hl : len a ≤ len b) :
    ∃ v, b = v ++ a ∧ u₁ = u₂ ++ v := by
  induction u₂ generalizing u₁ with
  | nil => exact ⟨u₁, h.symm, rfl⟩
  | cons s x u₂ _ ih =>
    cases u₁ with
    | nil =>
      have := congrArg len h
      simp [len] at this
      omega
    | cons s' x' u₁ =>
      simp only [cons_append, cons.injEq] at h
      obtain ⟨v, h1, h2⟩ := ih h.2.2
      exact ⟨v, h1, by simp [h.1, h.2.1, h2]⟩

theorem pairWord_spec {X : Type*} [LcCoppice X] {w : Word} {a b : Word × Word × Word}
    (ha : w = a.1 ++ cons false a.2.1 a.2.2) (hb : w = b.1 ++ cons true b.2.1 b.2.2) :
    size (pairWord a b) < size w ∧
      ((len a.2.2 < len b.2.2 ∧
          (ev X (pairWord a b) = 1 ↔ (negVal X a).2 = (posVal X b).2)) ∨
        (ev X (pairWord a b) = 1 ↔ (negVal X a).2 = (posVal X b).2 * ev X w)) := by
  obtain ⟨u₁, x, t₁⟩ := a
  obtain ⟨u₂, y, t₂⟩ := b
  dsimp only at ha hb
  by_cases hlt : len t₁ < len t₂
  · obtain ⟨v, h1, h2⟩ := exists_of_append_eq (ha.symm.trans hb) (by simp only [len]; omega)
    cases v with
    | nil => simp at h1
    | cons s z v =>
      simp only [cons_append, cons.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      have hl : len (v ++ cons false x t₁) - len t₁ - 1 = len v := by
        simp only [len_append, len]; omega
      have hp : pairWord (u₁, x, t₁) (u₂, y, v ++ cons false x t₁) = inv x ++ (y ++ v) := by
        unfold pairWord
        dsimp only
        rw [ite_eq_left hlt, hl, take_append]
      rw [hp]
      refine ⟨by rw [hb]; simp [size]; omega, .inl ⟨hlt, ?_⟩⟩
      rw [ev_append, ev_inv, inv_mul_eq_one, ev_append]
      simp only [negVal, posVal, ev_append, ← mul_assoc, mul_left_inj]
  · obtain ⟨v, h1, h2⟩ := exists_of_append_eq (hb.symm.trans ha) (by simp only [len]; omega)
    have hp : pairWord (u₁, x, t₁) (u₂, y, t₂) = inv x ++ (y ++ (t₂ ++ u₁)) := by
      unfold pairWord
      dsimp only
      rw [ite_eq_right hlt]
    rw [hp]
    cases v with
    | nil => simp at h1
    | cons s z v =>
      simp only [cons_append, cons.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      refine ⟨by rw [ha]; simp [size]; omega, .inr ?_⟩
      have h3 : ev X w = ev X u₁ * ev X (cons false x (v ++ cons true y t₂)) := by
        rw [ha, ev_append]
      simp only [negVal, posVal, ev_append, ev_inv, inv_mul_eq_one]
      rw [h3, ← mul_assoc _ (ev X u₁), mul_left_inj, ← mul_assoc]

theorem isOneAux_iff (n : ℕ) (w : Word) (hn : size w ≤ n) :
    isOneAux n w = true ↔ ev FracTree w = 1 := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp [isOneAux]
    | cons s x w => simp [size] at hn
  | succ n ih =>
    have hspec : ∀ a ∈ cuts false nil w, ∀ b ∈ cuts true nil w, _ := fun a ha b hb =>
      pairWord_spec (X := FracTree) (w := w) (eq_of_mem_cuts ha) (eq_of_mem_cuts hb)
    have hrec : ∀ a ∈ cuts false nil w, ∀ b ∈ cuts true nil w,
        (isOneAux n (red (pairWord a b)) = true ↔ ev FracTree (pairWord a b) = 1) :=
      fun a ha b hb => by
        rw [← ev_red]
        exact ih _ (by have := (hspec a ha b hb).1; have := size_red (pairWord a b); omega)
    have hjet : ev FracTree w = 1 → decide (jet w = .one) = true := fun h => by
      rw [decide_eq_true_eq, jet_eq_ev, ← map_ev (FracTree.lift Jet), h]
      exact (FracTree.lift Jet).map_one
    rw [isOneAux, Bool.and_eq_true]
    constructor
    · rintro ⟨-, h⟩
      apply ev_eq_one_of_rel
      rw [neg_eq_cuts nil, pos_eq_cuts nil, ← Multiset.map_coe, ← Multiset.map_coe,
        Multiset.rel_map]
      refine (rel_of_matchLists h).mono fun a ha b hb hab => ?_
      have h1 := (hrec a ha b hb).mp hab
      rcases (hspec a ha b hb).2 with ⟨hlt, h2⟩ | h2
      · exact .inl ⟨hlt, h2.mp h1⟩
      · exact .inr (h2.mp h1)
    · intro h
      refine ⟨hjet h, ?_⟩
      refine matchLists_of_perm (f := fun a => (negVal FracTree a).2)
        (g := fun b => (posVal FracTree b).2) (fun a ha b hb => ?_) ?_
      · rw [hrec a ha b hb]
        rcases (hspec a ha b hb).2 with ⟨_, h2⟩ | h2
        · exact h2
        · rw [h2, h, mul_one]
      · have h1 : bracket ((neg FracTree w).map Prod.snd) = bracket ((pos FracTree w).map Prod.snd) := by
          rw [← shift_neg_ev, h]
          rfl
        have h2 := FracTree.bracket_injective h1
        rw [neg_eq_cuts nil, pos_eq_cuts nil, Multiset.map_coe, Multiset.map_coe,
          Multiset.coe_eq_coe, List.map_map, List.map_map] at h2
        exact h2

/-- **Correctness of the algorithm.** -/
theorem isOne_iff (w : Word) : isOne w = true ↔ ev FracTree w = 1 := by
  rw [← ev_red]
  exact isOneAux_iff _ _ (size_red w)

end Word

namespace CTerm

theorem ev_toWord (X : Type*) [LcCoppice X] (t : CTerm) : (toWord t).ev X = eval X t := by
  induction t with
  | one => rfl
  | add r s hr hs => simp [toWord, eval, Word.ev_cons_true, hr, hs, add_eq_mul (eval X r)]
  | mul r s hr hs => simp [toWord, eval, hr, hs]
  | inv r hr => simp [toWord, eval, hr]

theorem mk_eq_eval (t : CTerm) : (Quotient.mk _ t : FracTree) = eval FracTree t := by
  induction t with
  | one => rfl
  | add r s hr hs => rw [eval, ← hr, ← hs]; rfl
  | mul r s hr hs => rw [eval, ← hr, ← hs]; rfl
  | inv r hr => rw [eval, ← hr]; rfl

/-- Decides whether two terms are equal in `F`. -/
def beq (r s : CTerm) : Bool := (toWord r ++ (toWord s).inv).isOne

theorem beq_iff (r s : CTerm) :
    beq r s = true ↔ (Quotient.mk _ r : FracTree) = Quotient.mk _ s := by
  rw [beq, Word.isOne_iff, Word.ev_append, Word.ev_inv, ev_toWord, ev_toWord, mul_inv_eq_one,
    mk_eq_eval, mk_eq_eval]
  exact Iff.rfl

/-- The word problem of left-commutative coppices is decidable. -/
instance (r s : CTerm) : Decidable (Rel r s) :=
  decidable_of_iff (beq r s = true) ((beq_iff r s).trans Quotient.eq)

end CTerm

/-- **Equality in `F` is decidable** (compare Section 5.3.1 of the thesis). -/
instance FracTree.instDecidableEq : DecidableEq FracTree := fun r s =>
  Quotient.recOnSubsingleton₂ (motive := fun r s => Decidable (r = s)) r s fun a b =>
    decidable_of_iff (CTerm.beq a b = true) (CTerm.beq_iff a b)

end Arborescent
