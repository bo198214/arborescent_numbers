module

public import ArborescentNumbers.DecideEq
public import ArborescentNumbers.DivisionTree

/-!
# Cancelled words: a normal form for division binary trees

Section 5.2 of the thesis.  A division binary tree is the value of a word in the letters `[x]` and `[x]∼`, where `x` is
again a word.  A word is **cancelled** if on no level two neighbouring letters are inverse to each other
(`Word.IsCancelled`, Definitions 25 to 27).  The algorithm `Word.red` cancels such pairs of letters.

* `Word.red_eq_red_iff`: two words have the same value in `B°` if and only if `Word.red` gives the same word.
* `DivTree.existsUnique_isCancelled`: every division binary tree is the value of exactly one cancelled word.
* `DivTree.equivCancelled` is this bijection (Proposition 53).  The operations of `B°` become the increment
  `x ↦ [x]`, the cancelled multiplication `Word.rapp` and the inversion `Word.inv` (`DivTree.word_add_one`,
  `DivTree.word_mul`, `DivTree.word_inv`).
* `DivTree.instDecidableEq`: equality in `B°` is decidable.

The program `arborder` runs the algorithm with the option `-d`.

**Proof.**  It is clear that `Word.red` does not change the value.  Conversely, the cancelled word of a term does not
change if one of the equations of a coppice is applied (`CTerm.DRel.red_eq`).  This follows from two facts: the cancelled
word of `u v` depends only on those of `u` and `v` (`Word.red_append`), and `u∼ u v` and `v` have the same cancelled word
(`Word.red_inv_append`).
-/

@[expose] public section

namespace Arborescent

namespace Word

@[simp] theorem append_nil (w : Word) : w ++ nil = w := by
  induction w with
  | nil => rfl
  | cons s x w _ ih => rw [cons_append, ih]

theorem inv_append (u v : Word) : inv (u ++ v) = inv v ++ inv u := by
  induction u with
  | nil => simp [inv]
  | cons s x w _ ih => rw [cons_append, inv, ih, inv, append_assoc']

@[simp] theorem inv_inv (w : Word) : inv (inv w) = w := by
  induction w with
  | nil => rfl
  | cons s x w _ ih => simp [inv, inv_append, ih]

/-! ### Cancelled words -/

/-- A word is **cancelled** if no two neighbouring letters are inverse to each other, also inside the letters. -/
def IsCancelled : Word → Prop
  | nil => True
  | cons _ x nil => IsCancelled x
  | cons s x (cons s' x' w) => IsCancelled x ∧ ¬ (s' ≠ s ∧ x' = x) ∧ IsCancelled (cons s' x' w)

theorem IsCancelled.letter {s : Bool} {x w : Word} (h : IsCancelled (cons s x w)) : IsCancelled x := by
  cases w with
  | nil => exact h
  | cons s' x' w => exact h.1

theorem IsCancelled.tail {s : Bool} {x w : Word} (h : IsCancelled (cons s x w)) : IsCancelled w := by
  cases w with
  | nil => trivial
  | cons s' x' w => exact h.2.2

theorem rcons_of_isCancelled {s : Bool} {x w : Word} (h : IsCancelled (cons s x w)) :
    rcons s x w = cons s x w := by
  cases w with
  | nil => rfl
  | cons s' x' w => rw [rcons, ite_eq_right h.2.1]

theorem isCancelled_rcons (s : Bool) {x w : Word} (hx : IsCancelled x) (hw : IsCancelled w) :
    IsCancelled (rcons s x w) := by
  cases w with
  | nil => exact hx
  | cons s' x' w =>
    rw [rcons]
    split_ifs with h
    · exact hw.tail
    · exact ⟨hx, h, hw⟩

/-- The result of the algorithm is cancelled. -/
theorem isCancelled_red (w : Word) : IsCancelled (red w) := by
  induction w with
  | nil => trivial
  | cons s x w hx hw => exact isCancelled_rcons s hx hw

/-- A cancelled word is not changed. -/
theorem IsCancelled.red_eq {w : Word} (h : IsCancelled w) : red w = w := by
  induction w with
  | nil => rfl
  | cons s x w hx hw => rw [red, hx h.letter, hw h.tail, rcons_of_isCancelled h]

@[simp] theorem red_red (w : Word) : red (red w) = red w := (isCancelled_red w).red_eq

theorem isCancelled_rapp {u v : Word} (hu : IsCancelled u) (hv : IsCancelled v) :
    IsCancelled (rapp u v) := by
  induction u with
  | nil => exact hv
  | cons s x w _ ih => exact isCancelled_rcons s hu.letter (ih hu.tail)

/-! ### Calculating with cancelled words -/

/-- Two inverse letters cancel. -/
theorem rcons_not_rcons (s : Bool) (x : Word) {w : Word} (hw : IsCancelled w) :
    rcons (!s) x (rcons s x w) = w := by
  cases w with
  | nil => simp [rcons]
  | cons s' x' w =>
    by_cases h : s' ≠ s ∧ x' = x
    · obtain ⟨h1, rfl⟩ := h
      obtain rfl : s' = !s := Bool.eq_not.mpr h1
      rw [rcons, ite_eq_left ⟨h1, rfl⟩, rcons_of_isCancelled hw]
    · rw [rcons, ite_eq_right h, rcons, ite_eq_left ⟨by simp, rfl⟩]

theorem rapp_rcons (s : Bool) {x w v : Word} (hw : IsCancelled w) (hv : IsCancelled v) :
    rapp (rcons s x w) v = rcons s x (rapp w v) := by
  cases w with
  | nil => rfl
  | cons s' x' w =>
    rw [rcons]
    split_ifs with h
    · obtain ⟨h1, rfl⟩ := h
      obtain rfl : s = !s' := Bool.eq_not.mpr h1.symm
      rw [rapp, rcons_not_rcons s' x' (isCancelled_rapp hw.tail hv)]
    · rfl

/-- The cancelled word of a product depends only on the cancelled words of the factors. -/
theorem red_append (u v : Word) : red (u ++ v) = rapp (red u) (red v) := by
  induction u with
  | nil => rfl
  | cons s x w _ ih =>
    rw [cons_append, red, ih, red, rapp_rcons s (isCancelled_red w) (isCancelled_red v)]

theorem red_append_congr {u u' v v' : Word} (hu : red u = red u') (hv : red v = red v') :
    red (u ++ v) = red (u' ++ v') := by rw [red_append, red_append, hu, hv]

theorem red_inv_append (u v : Word) : red (inv u ++ (u ++ v)) = red v := by
  induction u generalizing v with
  | nil => rfl
  | cons s x w _ ih =>
    rw [inv, append_assoc', red_append, cons_append, nil_append, cons_append, red, red,
      rcons_not_rcons s _ (isCancelled_red _), ← red_append, ih]

theorem red_append_inv (u v : Word) : red (u ++ (inv u ++ v)) = red v := by
  have h := red_inv_append (inv u) v
  rwa [Word.inv_inv] at h

theorem red_inv_congr {u v : Word} (h : red u = red v) : red (inv u) = red (inv v) := by
  have h1 : red (inv u ++ (v ++ (inv v ++ nil))) = red (inv u) := by
    rw [red_append, red_append_inv, ← red_append, append_nil]
  rw [← h1, red_append_congr rfl (red_append_congr h.symm rfl), red_inv_append, append_nil]

/-- If `red` removes nothing, it changes nothing. -/
theorem red_eq_of_size {w : Word} (h : size (red w) = size w) : red w = w := by
  induction w with
  | nil => rfl
  | cons s x w hx hw =>
    have h1 := size_red x
    have h2 := size_red w
    have h3 := size_rcons s (red x) (red w)
    rw [red] at h ⊢
    simp only [size] at h h3
    have h4 : rcons s (red x) (red w) = cons s (red x) (red w) := by
      cases hr : red w with
      | nil => rfl
      | cons s' x' w' =>
        rw [rcons]
        split_ifs with hc
        · rw [hr, rcons, ite_eq_left hc] at h
          rw [hr] at h2
          simp only [size] at h2
          omega
        · rfl
    rw [h4, hx (by omega), hw (by omega)]

/-- The inverse of a cancelled word is cancelled. -/
theorem IsCancelled.inv {w : Word} (h : IsCancelled w) : IsCancelled (inv w) := by
  have h1 : red (Word.inv (red (Word.inv w))) = w := by
    rw [red_inv_congr (red_red _), Word.inv_inv, h.red_eq]
  have h2 := size_red (Word.inv (red (Word.inv w)))
  rw [h1, size_inv] at h2
  have h3 := size_red (Word.inv w)
  rw [← red_eq_of_size (le_antisymm h3 (by rwa [size_inv]))]
  exact isCancelled_red _

theorem red_inv (w : Word) : red (inv w) = inv (red w) := by
  rw [← (isCancelled_red w).inv.red_eq]
  exact red_inv_congr (red_red w).symm

/-! ### Values -/

theorem evc_rcons (X : Type*) [Coppice X] (s : Bool) (x w : Word) :
    evc X (rcons s x w) = evc X (cons s x w) := by
  cases w with
  | nil => rfl
  | cons s' x' w =>
    rw [rcons]
    split_ifs with h
    · obtain ⟨h1, rfl⟩ := h
      cases s <;> cases s' <;> simp_all [evc]
    · rfl

/-- The algorithm does not change the value, in every coppice. -/
theorem evc_red (X : Type*) [Coppice X] (w : Word) : evc X (red w) = evc X w := by
  induction w with
  | nil => rfl
  | cons s x w hx hw => rw [red, evc_rcons]; cases s <;> simp [evc, hx, hw]

/-- A term with the value of the word. -/
def toTerm : Word → CTerm
  | nil => .one
  | cons true x w => .mul (.add (toTerm x) .one) (toTerm w)
  | cons false x w => .mul (.inv (.add (toTerm x) .one)) (toTerm w)

theorem red_toWord_toTerm (w : Word) : red (toTerm w).toWord = red w := by
  induction w with
  | nil => rfl
  | cons s x w hx hw =>
    cases s
    · change rcons false (red ((toTerm x).toWord ++ nil)) (red (nil ++ (toTerm w).toWord)) = _
      rw [append_nil, nil_append, hx, hw, red]
    · change rcons true (red ((toTerm x).toWord ++ nil)) (red (nil ++ (toTerm w).toWord)) = _
      rw [append_nil, nil_append, hx, hw, red]

end Word

namespace CTerm

open Word

theorem evc_toWord (X : Type*) [Coppice X] (t : CTerm) : evc X (toWord t) = eval X t := by
  induction t with
  | one => rfl
  | add r s hr hs => simp [toWord, eval, evc, hr, hs, add_mul]
  | mul r s hr hs => simp [toWord, eval, hr, hs]
  | inv r hr => simp [toWord, eval, hr]

/-- The equations of a coppice do not change the cancelled word. -/
theorem DRel.red_eq {r s : CTerm} (h : DRel r s) : red (toWord r) = red (toWord s) := by
  induction h with
  | right_distrib r s t =>
    change rcons true (red (toWord r ++ (toWord s).inv)) (red (toWord s ++ toWord t)) =
      rcons true (red ((toWord r ++ toWord t) ++ (toWord s ++ toWord t).inv)) (red (toWord s ++ toWord t))
    congr 1
    rw [inv_append, append_assoc']
    exact red_append_congr rfl (red_append_inv _ _).symm
  | mul_assoc r s t => exact congrArg red (append_assoc' _ _ _)
  | one_mul r => rfl
  | inv_mul r =>
    have := red_inv_append (toWord r) nil
    rwa [append_nil] at this
  | refl r => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @add r r' s s' _ _ ih₁ ih₂ =>
    change rcons true (red (toWord r ++ (toWord s).inv)) (red (toWord s)) =
      rcons true (red (toWord r' ++ (toWord s').inv)) (red (toWord s'))
    rw [red_append_congr ih₁ (red_inv_congr ih₂), ih₂]
  | mul _ _ ih₁ ih₂ => exact red_append_congr ih₁ ih₂
  | inv _ ih => exact red_inv_congr ih

theorem mk_eq_eval_divTree (t : CTerm) : (Quotient.mk _ t : DivTree) = eval DivTree t := by
  induction t with
  | one => rfl
  | add r s hr hs => rw [eval, ← hr, ← hs]; rfl
  | mul r s hr hs => rw [eval, ← hr, ← hs]; rfl
  | inv r hr => rw [eval, ← hr]; rfl

/-- **Correctness of the algorithm**: two terms are equal in every coppice if and only if their cancelled words are
equal. -/
theorem drel_iff (r s : CTerm) : DRel r s ↔ red (toWord r) = red (toWord s) := by
  refine ⟨DRel.red_eq, fun h => ?_⟩
  have h1 : eval DivTree r = eval DivTree s := by
    rw [← evc_toWord, ← evc_toWord, ← evc_red, h, evc_red]
  rw [← mk_eq_eval_divTree, ← mk_eq_eval_divTree] at h1
  exact Quotient.exact h1

/-- The word problem of coppices is decidable. -/
instance (r s : CTerm) : Decidable (DRel r s) := decidable_of_iff _ (drel_iff r s).symm

end CTerm

/-! ### The normal form -/

namespace DivTree

open Word

/-- The cancelled word of a division binary tree. -/
def word : DivTree → Word := Quotient.lift (fun t : CTerm => red t.toWord) fun _ _ h => h.red_eq

theorem isCancelled_word (r : DivTree) : IsCancelled (word r) := by
  obtain ⟨t⟩ := r
  exact isCancelled_red _

/-- The value of the cancelled word. -/
theorem evc_word (r : DivTree) : evc DivTree (word r) = r := by
  obtain ⟨t⟩ := r
  change evc DivTree (red t.toWord) = Quotient.mk _ t
  rw [evc_red, CTerm.evc_toWord, CTerm.mk_eq_eval_divTree]

/-- The cancelled word of the value of a word is computed by `red`. -/
theorem word_evc (w : Word) : word (evc DivTree w) = red w := by
  have h : evc DivTree w = Quotient.mk _ (toTerm w) := by
    induction w with
    | nil => rfl
    | cons s x w hx hw => cases s <;> rw [evc, hx, hw] <;> rfl
  rw [h]
  exact red_toWord_toTerm w

theorem word_injective : Function.Injective word := fun r s h => by rw [← evc_word r, h, evc_word]

/-- **Every division binary tree is the value of exactly one cancelled word.** -/
theorem existsUnique_isCancelled (r : DivTree) : ∃! w, IsCancelled w ∧ evc DivTree w = r :=
  ⟨word r, ⟨isCancelled_word r, evc_word r⟩, by
    rintro w ⟨h, rfl⟩
    rw [word_evc, h.red_eq]⟩

/-- Proposition 53: the division binary trees are the cancelled words. -/
def equivCancelled : DivTree ≃ {w : Word // IsCancelled w} where
  toFun r := ⟨word r, isCancelled_word r⟩
  invFun w := evc DivTree w.1
  left_inv := evc_word
  right_inv w := Subtype.ext ((word_evc w.1).trans w.2.red_eq)

theorem word_one : word 1 = nil := rfl

/-- The increment of the thesis: `r ⊕ 1` is the word with the only letter `[r]`. -/
theorem word_add_one (r : DivTree) : word (r + 1) = cons true (word r) nil := by
  have h : evc DivTree (cons true (word r) nil) = r + 1 := by simp [evc, evc_word]
  rw [← h, word_evc]
  exact IsCancelled.red_eq (isCancelled_word r)

/-- The cancelled multiplication (Definition 26). -/
theorem word_mul (r s : DivTree) : word (r * s) = rapp (word r) (word s) := by
  obtain ⟨r⟩ := r
  obtain ⟨s⟩ := s
  exact red_append _ _

theorem word_inv (r : DivTree) : word r⁻¹ = inv (word r) := by
  obtain ⟨r⟩ := r
  exact red_inv _

/-- **Equality in `B°` is decidable.** -/
instance instDecidableEq : DecidableEq DivTree := fun _ _ => decidable_of_iff _ word_injective.eq_iff

end DivTree

/-- **Two words have the same value in `B°` if and only if their cancelled words are equal.** -/
theorem Word.red_eq_red_iff (u v : Word) : red u = red v ↔ evc DivTree u = evc DivTree v := by
  rw [← DivTree.word_evc, ← DivTree.word_evc, DivTree.word_injective.eq_iff]

/-- These two trees are different in `B°`, but equal in `F`. -/
example : (1 + ((1 + 1) + 1) : DivTree) ≠ (1 + 1) + (1 + 1) ∧
    (1 + ((1 + 1) + 1) : FracTree) = (1 + 1) + (1 + 1) :=
  ⟨by decide, LcCoppice.add_left_comm _ _ _⟩

end Arborescent
