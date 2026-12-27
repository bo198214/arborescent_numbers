module

public import ArborescentNumbers.Algorithm.TreeFraction
public import ArborescentNumbers.Difference

/-!
# Tree fractions

Section 5.3 of the thesis.  A **tree fraction** `[a₁, …, aₘ]∼[b₁, …, bₙ]` consists of two finite multisets
of tree fractions, the denominators `aᵢ` and the numerators `bⱼ` (Definition 34).  `TreeFrac` is the type
`F*` of all tree fractions, and `TreeFrac.val : F* → F` is the value.  Different tree fractions can have the
same value; see `Reduction.lean`.

A tree fraction is represented by the list of its numerators and denominators, `FracList`.  Two lists
represent the same tree fraction if they differ only by the order, on each level.  Equality of tree
fractions is decidable (`FracList.eqv_iff`).
-/

@[expose] public section

namespace Arborescent

/-- The lists `u` and `v` differ only by the order of the entries, on each level. -/
inductive FracList.Perm : FracList → FracList → Prop
  | nil : Perm nil nil
  | cons (s : Bool) {x y u v : FracList} : Perm x y → Perm u v → Perm (cons s x u) (cons s y v)
  | swap (s t : Bool) (x y u : FracList) : Perm (cons s x (cons t y u)) (cons t y (cons s x u))
  | trans {u v w : FracList} : Perm u v → Perm v w → Perm u w

theorem FracList.Perm.refl (u : FracList) : Perm u u := by
  induction u with
  | nil => exact .nil
  | cons s x u hx hu => exact .cons s hx hu

theorem FracList.Perm.symm {u v : FracList} (h : Perm u v) : Perm v u := by
  induction h with
  | nil => exact .nil
  | cons s _ _ hx hu => exact .cons s hx hu
  | swap s t x y u => exact .swap t s y x u
  | trans _ _ h h' => exact h'.trans h

instance FracList.permSetoid : Setoid FracList := ⟨Perm, Perm.refl, Perm.symm, Perm.trans⟩

/-- Definition 34: the **tree fractions** `F*`. -/
def TreeFrac : Type := Quotient FracList.permSetoid

/-- The tree fraction represented by a list. -/
def FracList.toFrac (r : FracList) : TreeFrac := Quotient.mk _ r

namespace TreeFrac

/-- The tree fraction without numerators and denominators. -/
instance : One TreeFrac := ⟨Quotient.mk _ .nil⟩

/-- Add a numerator (`s = true`) or a denominator (`s = false`). -/
def cons (s : Bool) : TreeFrac → TreeFrac → TreeFrac :=
  Quotient.map₂ (FracList.cons s) fun _ _ h _ _ h' => .cons s h h'

theorem cons_comm (s t : Bool) (x y r : TreeFrac) :
    cons s x (cons t y r) = cons t y (cons s x r) := by
  obtain ⟨x⟩ := x; obtain ⟨y⟩ := y; obtain ⟨r⟩ := r
  exact Quotient.sound (.swap s t x y r)

instance (s : Bool) : LeftCommutative (cons s) := ⟨cons_comm s s⟩

theorem cons_induction {p : TreeFrac → Prop} (one : p 1)
    (cons : ∀ s x r, p x → p r → p (cons s x r)) (r : TreeFrac) : p r := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => exact one
  | cons s x w hx hw => exact cons s _ _ hx hw

/-- The entries with the sign `s` of a list. -/
def entriesW (s : Bool) (r : FracList) : Multiset TreeFrac := ((r.entries s).map FracList.toFrac : List _)

theorem entriesW_cons (s s' : Bool) (x r : FracList) : entriesW s (.cons s' x r) =
    if s' = s then x.toFrac ::ₘ entriesW s r else entriesW s r := by
  rw [entriesW, FracList.entries]
  split_ifs <;> rfl

/-- The numerators (`s = true`) or the denominators (`s = false`). -/
def entries (s : Bool) : TreeFrac → Multiset TreeFrac :=
  Quotient.lift (entriesW s) fun u v h => by
    induction h with
    | nil => rfl
    | @cons s' x y _ _ hx _ _ hu =>
      have : x.toFrac = y.toFrac := Quotient.sound hx
      rw [entriesW_cons, entriesW_cons, hu, this]
    | swap s' t x y u =>
      simp only [entriesW_cons]
      split_ifs
      · exact Multiset.cons_swap _ _ _
      all_goals rfl
    | trans _ _ h h' => exact h.trans h'

theorem entries_toFrac (s : Bool) (r : FracList) :
    entries s r.toFrac = ((r.entries s).map FracList.toFrac : List _) := rfl

/-- The multiset of the denominators. -/
def den : TreeFrac → Multiset TreeFrac := entries false
/-- The multiset of the numerators. -/
def num : TreeFrac → Multiset TreeFrac := entries true

theorem entries_one (s : Bool) : entries s 1 = 0 := rfl

theorem entries_cons (s s' : Bool) (x r : TreeFrac) :
    entries s (cons s' x r) = if s' = s then x ::ₘ entries s r else entries s r := by
  obtain ⟨x⟩ := x; obtain ⟨r⟩ := r; exact entriesW_cons s s' x r

/-- The tree fraction `[A]∼[B]`. -/
def mk (A B : Multiset TreeFrac) : TreeFrac := A.foldr (cons false) (B.foldr (cons true) 1)

theorem entries_foldr (s s' : Bool) (A : Multiset TreeFrac) (r : TreeFrac) :
    entries s (A.foldr (cons s') r) = if s' = s then A + entries s r else entries s r := by
  induction A using Multiset.induction with
  | empty => simp
  | cons a A ih =>
    rw [Multiset.foldr_cons, entries_cons, ih]
    split_ifs
    · rw [Multiset.cons_add]
    · rfl

@[simp] theorem den_mk (A B : Multiset TreeFrac) : (mk A B).den = A := by
  rw [den, mk, entries_foldr, entries_foldr, entries_one]; simp

@[simp] theorem num_mk (A B : Multiset TreeFrac) : (mk A B).num = B := by
  rw [num, mk, entries_foldr, entries_foldr, entries_one]; simp

theorem cons_mk (s : Bool) (x : TreeFrac) (A B : Multiset TreeFrac) :
    cons s x (mk A B) = if s = true then mk A (x ::ₘ B) else mk (x ::ₘ A) B := by
  cases s with
  | false => simp [mk]
  | true =>
    simp only [mk, ite_true, Multiset.foldr_cons]
    induction A using Multiset.induction with
    | empty => simp
    | cons a A ih => rw [Multiset.foldr_cons, Multiset.foldr_cons, cons_comm, ih]

/-- A tree fraction is determined by its denominators and numerators. -/
@[simp] theorem mk_den_num (r : TreeFrac) : mk r.den r.num = r := by
  induction r using cons_induction with
  | one => rfl
  | cons s x r _ ih =>
    have h1 := entries_cons false s x r
    have h2 := entries_cons true s x r
    rw [den, num, h1, h2]
    conv_rhs => rw [← ih, cons_mk]
    cases s <;> rfl

theorem ext {r s : TreeFrac} (hd : r.den = s.den) (hn : r.num = s.num) : r = s := by
  rw [← mk_den_num r, ← mk_den_num s, hd, hn]

/-! ### The size -/

/-- The number of all entries on all levels. -/
def size : TreeFrac → ℕ :=
  Quotient.lift FracList.size fun u v h => by
    induction h with
    | nil => rfl
    | cons s _ _ hx hu => simp only [FracList.size, hx, hu]
    | swap s t x y u => simp only [FracList.size]; omega
    | trans _ _ h h' => exact h.trans h'

theorem size_cons (s : Bool) (x r : TreeFrac) : size (cons s x r) = 1 + size x + size r := by
  obtain ⟨x⟩ := x; obtain ⟨r⟩ := r; rfl

theorem size_lt_of_mem_entries {s : Bool} {x r : TreeFrac} (h : x ∈ entries s r) :
    size x < size r := by
  induction r using cons_induction with
  | one => rw [entries_one] at h; simp at h
  | cons s' y r _ ih =>
    rw [size_cons]
    rw [entries_cons] at h
    split_ifs at h with hs
    · rcases Multiset.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega
    · have := ih h; omega

theorem size_lt_of_mem_den {x r : TreeFrac} (h : x ∈ r.den) : size x < size r :=
  size_lt_of_mem_entries h

theorem size_lt_of_mem_num {x r : TreeFrac} (h : x ∈ r.num) : size x < size r :=
  size_lt_of_mem_entries h

/-- Induction over the denominators and numerators. -/
theorem induction {p : TreeFrac → Prop}
    (h : ∀ r, (∀ x ∈ r.den, p x) → (∀ x ∈ r.num, p x) → p r) (r : TreeFrac) : p r := by
  induction hn : size r using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    subst hn
    exact h r (fun x hx => ih _ (size_lt_of_mem_den hx) x rfl)
      fun x hx => ih _ (size_lt_of_mem_num hx) x rfl

/-! ### Equality of tree fractions is decidable -/

end TreeFrac

section Strip

variable {α β : Type*}

/-- What `strip` does: it removes pairs with `r a b`, and there is no such pair in the remaining lists. -/
theorem strip_spec (r : α → β → Bool) (A : List α) (B : List β) :
    ∃ S T, A.Perm (S ++ (strip r A B).1) ∧ B.Perm (T ++ (strip r A B).2) ∧
      List.Forall₂ (fun a b => r a b = true) S T ∧
      ∀ a ∈ (strip r A B).1, ∀ b ∈ (strip r A B).2, r a b = false := by
  induction A generalizing B with
  | nil => exact ⟨[], [], .refl _, .refl _, .nil, by simp [strip]⟩
  | cons a A ih =>
    rw [strip]
    split
    · rename_i h
      obtain ⟨S, T, hA, hB, hST, hr⟩ := ih B
      refine ⟨S, T, (hA.cons a).trans List.perm_middle.symm, hB, hST, fun x hx y hy => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · have := List.find?_eq_none.mp h y (hB.symm.subset (List.mem_append_right _ hy))
        simpa using this
      · exact hr x hx y hy
    · rename_i b h
      obtain ⟨S, T, hA, hB, hST, hr⟩ := ih (B.eraseP (r a))
      obtain ⟨c, L, M, _, hc, h1, h2⟩ := List.exists_of_eraseP (List.mem_of_find?_eq_some h)
        (List.find?_some h)
      refine ⟨a :: S, c :: T, hA.cons a, ?_, .cons hc hST, hr⟩
      refine .trans (.of_eq h1) (List.perm_middle.trans (List.Perm.cons c ?_))
      rwa [← h2]

theorem strip_eq_nil_iff {γ : Type*} {r : α → β → Bool} {f : α → γ} {g : β → γ} {A : List α}
    {B : List β} (hr : ∀ a ∈ A, ∀ b ∈ B, (r a b = true ↔ f a = g b)) :
    ((strip r A B).1.isEmpty && (strip r A B).2.isEmpty) = true ↔
      ((A.map f : List γ) : Multiset γ) = (B.map g : List γ) := by
  obtain ⟨S, T, hA, hB, hST, hn⟩ := strip_spec r A B
  set A' := (strip r A B).1
  set B' := (strip r A B).2
  have h1 : S.map f = T.map g := by
    have h2 : ∀ a ∈ S, a ∈ A := fun a ha => hA.symm.subset (List.mem_append_left _ ha)
    have h3 : ∀ b ∈ T, b ∈ B := fun b hb => hB.symm.subset (List.mem_append_left _ hb)
    clear hA hB
    induction hST with
    | nil => rfl
    | @cons a b S T hab _ ih =>
      rw [List.map_cons, List.map_cons, (hr a (h2 a (by simp)) b (h3 b (by simp))).mp hab,
        ih (fun x hx => h2 x (by simp [hx])) fun x hx => h3 x (by simp [hx])]
  rw [Multiset.coe_eq_coe, Bool.and_eq_true, List.isEmpty_iff, List.isEmpty_iff]
  have h2 := hA.map f
  have h3 := hB.map g
  rw [List.map_append] at h2 h3
  rw [h1] at h2
  constructor
  · rintro ⟨h4, h5⟩
    rw [h4] at h2
    rw [h5] at h3
    exact h2.trans h3.symm
  · intro h
    have h4 := (List.perm_append_left_iff _).mp ((h2.symm.trans h).trans h3)
    have key : A' = [] := by
      by_contra hne
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨b, hb, hab⟩ := List.mem_map.mp (h4.subset (List.mem_map_of_mem ha))
      have := (hr a (hA.symm.subset (List.mem_append_right _ ha)) b
        (hB.symm.subset (List.mem_append_right _ hb))).mpr hab.symm
      rw [hn a ha b hb] at this
      exact Bool.false_ne_true this
    refine ⟨key, ?_⟩
    rw [key] at h4
    simpa using h4

end Strip

namespace FracList

theorem size_lt_of_mem_entries {s : Bool} {x r : FracList} (h : x ∈ entries s r) :
    x.size < r.size := by
  induction r with
  | nil => simp [entries] at h
  | cons s' y r _ ih =>
    rw [size]
    rw [entries] at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega
    · have := ih h; omega

theorem eqvAux_iff (n : ℕ) (r s : FracList) (hn : r.size + s.size ≤ n) :
    eqvAux n r s = true ↔ r.toFrac = s.toFrac := by
  induction n generalizing r s with
  | zero =>
    cases r with
    | cons => simp [size] at hn
    | nil =>
      cases s with
      | cons => simp [size] at hn
      | nil => simp [eqvAux]
  | succ n ih =>
    have key : ∀ e, ((strip (eqvAux n) (entries e r) (entries e s)).1.isEmpty &&
        (strip (eqvAux n) (entries e r) (entries e s)).2.isEmpty) = true ↔
        TreeFrac.entries e r.toFrac = TreeFrac.entries e s.toFrac := fun e => by
      refine strip_eq_nil_iff fun a ha b hb => ih a b ?_
      have := size_lt_of_mem_entries ha
      have := size_lt_of_mem_entries hb
      omega
    simp only [eqvAux, List.all_cons, List.all_nil, Bool.and_true]
    rw [Bool.and_eq_true, Bool.and_eq_true, key, key, beq_iff_eq]
    constructor
    · exact fun h => TreeFrac.ext h.2.1 h.2.2
    · exact fun h => ⟨congrArg TreeFrac.size h, congrArg TreeFrac.den h, congrArg TreeFrac.num h⟩

theorem eqv_iff (r s : FracList) :
    eqv r s = true ↔ r.toFrac = s.toFrac := eqvAux_iff _ r s le_rfl

end FracList

namespace TreeFrac

/-- Equality of tree fractions is decidable. -/
instance : DecidableEq TreeFrac := fun r s =>
  Quotient.recOnSubsingleton₂ (motive := fun r s : TreeFrac => Decidable (r = s)) r s fun u v =>
    decidable_of_iff (FracList.eqv u v = true) (FracList.eqv_iff u v)

/-! ### The value -/

/-- The brackets of the denominators and of the numerators of a list. -/
def brackets : FracList → FracTree × FracTree
  | .nil => (1, 1)
  | .cons s x w =>
    let v := (brackets x).1⁻¹ * (brackets x).2
    if s then ((brackets w).1, v + (brackets w).2) else (v + (brackets w).1, (brackets w).2)

/-- The **value** of a tree fraction in `F` (the function `ϕ` of Definition 34), see `val_mk`. -/
def val : TreeFrac → FracTree :=
  Quotient.lift (fun w => (brackets w).1⁻¹ * (brackets w).2) fun u v h => by
    have : brackets u = brackets v := by
      induction h with
      | nil => rfl
      | cons s _ _ hx hu => simp only [brackets, hx, hu]
      | swap s t x y u =>
        simp only [brackets]
        cases s <;> cases t <;> simp [LcCoppice.add_left_comm]
      | trans _ _ h h' => exact h.trans h'
    simp only [this]

/-- The bracket of the values. -/
def br (A : Multiset TreeFrac) : FracTree := bracket (A.map val)

theorem val_eq (r : TreeFrac) : val r = (br r.den)⁻¹ * br r.num := by
  obtain ⟨w⟩ := r
  have : brackets w = (br (entriesW false w), br (entriesW true w)) := by
    induction w with
    | nil => rfl
    | cons s x w _ ih =>
      rw [brackets, ih, entriesW_cons, entriesW_cons]
      cases s
      · simp only [br, bracket, Bool.false_eq_true, ↓reduceIte, Multiset.map_cons, shift_cons]; rfl
      · simp only [br, bracket, Bool.true_eq_false, ↓reduceIte, Multiset.map_cons, shift_cons]; rfl
  change (brackets w).1⁻¹ * (brackets w).2 = _
  rw [this]
  rfl

theorem val_mk (A B : Multiset TreeFrac) : val (mk A B) = (br A)⁻¹ * br B := by
  rw [val_eq, den_mk, num_mk]

theorem val_one : val 1 = 1 := by rw [val_eq]; exact inv_mul_cancel _

theorem br_den_mul_val (r : TreeFrac) : br r.den * val r = br r.num := by
  rw [val_eq, mul_inv_cancel_left]

/-- The tree fraction with numerators and denominators exchanged. -/
protected def inv (r : TreeFrac) : TreeFrac := mk r.num r.den

@[simp] theorem den_inv (r : TreeFrac) : r.inv.den = r.num := den_mk _ _
@[simp] theorem num_inv (r : TreeFrac) : r.inv.num = r.den := num_mk _ _

theorem val_inv (r : TreeFrac) : val r.inv = (val r)⁻¹ := by
  rw [val_eq, den_inv, num_inv, val_eq r, mul_inv_rev, inv_inv]

end TreeFrac

end Arborescent
