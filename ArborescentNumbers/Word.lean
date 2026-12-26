module

public import ArborescentNumbers.FractionalTree
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group

/-!
# Words and the bracket

* `shift m z` is `a₁ ⊕ (a₂ ⊕ (⋯ ⊕ (aₖ ⊕ z)))` for the multiset `m = [a₁, …, aₖ]`; it is well defined
  by left-commutativity.  `bracket m = shift m 1` is the thesis' `[a₁, …, aₖ]` (Section 5.3).
* `Word` are the words in the letters `[x]` and `[x]∼`, where `x` is again a word (Definitions
  25 and 27, without cancelling).  Every fractional tree is the value of a word.
-/

@[expose] public section

namespace Arborescent

section Shift

variable {X : Type*} [LcCoppice X]

instance : LeftCommutative (fun a b : X => a + b) := ⟨LcCoppice.add_left_comm⟩

/-- `a₁ ⊕ (⋯ ⊕ (aₖ ⊕ z))` for a multiset `[a₁, …, aₖ]`. -/
def shift (m : Multiset X) (z : X) : X := m.foldr (fun a b => a + b) z

/-- The bracket `[a₁, …, aₖ] = a₁ ⊕ (⋯ ⊕ (aₖ ⊕ 1))`. -/
def bracket (m : Multiset X) : X := shift m 1

@[simp] theorem shift_zero (z : X) : shift 0 z = z := rfl

@[simp] theorem shift_cons (a : X) (m : Multiset X) (z : X) :
    shift (a ::ₘ m) z = a + shift m z := Multiset.foldr_cons _ _ _ _

theorem shift_add (m n : Multiset X) (z : X) : shift (m + n) z = shift m (shift n z) :=
  Multiset.foldr_add (fun a b : X => a + b) z m n

theorem shift_cons' (a : X) (m : Multiset X) (z : X) : shift (a ::ₘ m) z = shift m (a + z) := by
  rw [← Multiset.singleton_add, add_comm, shift_add]; rfl

theorem shift_mul (m : Multiset X) (z w : X) :
    shift m z * w = shift (m.map (· * w)) (z * w) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih => simp [add_mul, ih]

theorem add_eq_mul (x y : X) : x + y = (x * y⁻¹ + 1) * y := by
  rw [add_mul, one_mul, inv_mul_cancel_right]

end Shift

theorem CoppiceHom.map_shift {X Y : Type*} [LcCoppice X] [LcCoppice Y] (f : X →ᶜ Y)
    (m : Multiset X) (z : X) : f (shift m z) = shift (m.map f) (f z) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih => simp [f.map_add, ih]

/-- Words in the letters `[x]` (sign `true`) and `[x]∼` (sign `false`), `x` again a word. -/
inductive Word : Type
  | nil : Word
  | cons (sign : Bool) (x : Word) (w : Word) : Word

namespace Word

/-- The total number of letters, including those inside letters. -/
def size : Word → ℕ
  | nil => 0
  | cons _ x w => 1 + size x + size w

/-- The number of outer letters. -/
def len : Word → ℕ
  | nil => 0
  | cons _ _ w => len w + 1

/-- Concatenation. -/
def append : Word → Word → Word
  | nil, v => v
  | cons s x w, v => cons s x (append w v)

instance : Append Word := ⟨append⟩

@[simp] theorem nil_append (v : Word) : nil ++ v = v := rfl
@[simp] theorem cons_append (s : Bool) (x w v : Word) : cons s x w ++ v = cons s x (w ++ v) := rfl

/-- The formal inverse of a word. -/
def inv : Word → Word
  | nil => nil
  | cons s x w => inv w ++ cons (!s) x nil

@[simp] theorem size_append (u v : Word) : size (u ++ v) = size u + size v := by
  induction u with
  | nil => simp [size]
  | cons s x w _ ih => simp [size, ih]; omega

@[simp] theorem size_inv (u : Word) : size (inv u) = size u := by
  induction u with
  | nil => rfl
  | cons s x w _ ih => simp [size, inv, ih]; omega

section Eval

variable {X Y : Type*} [LcCoppice X] [LcCoppice Y]

/-- The value of a word. -/
def ev (X : Type*) [LcCoppice X] : Word → X
  | nil => 1
  | cons true x w => (ev X x + 1) * ev X w
  | cons false x w => (ev X x + 1)⁻¹ * ev X w

@[simp] theorem ev_nil : ev X nil = 1 := rfl
theorem ev_cons_true (x w : Word) : ev X (cons true x w) = (ev X x + 1) * ev X w := rfl
theorem ev_cons_false (x w : Word) : ev X (cons false x w) = (ev X x + 1)⁻¹ * ev X w := rfl

@[simp] theorem ev_append (u v : Word) : ev X (u ++ v) = ev X u * ev X v := by
  induction u with
  | nil => simp
  | cons s x w _ ih => cases s <;> simp [ev, ih, mul_assoc]

@[simp] theorem ev_inv (u : Word) : ev X (inv u) = (ev X u)⁻¹ := by
  induction u with
  | nil => simp [inv]
  | cons s x w _ ih => cases s <;> simp [ev, inv, ih]

theorem map_ev (f : X →ᶜ Y) (w : Word) : f (ev X w) = ev Y w := by
  induction w with
  | nil => simp [f.map_one]
  | cons s x w ihx ihw => cases s <;> simp [ev, f.map_mul, f.map_inv, f.map_add, f.map_one, ihx, ihw]

/-- `[x] w = x w ⊕ w`. -/
theorem ev_cons_true' (x w : Word) :
    ev X (cons true x w) = ev X x * ev X w + ev X w := by
  rw [ev_cons_true, add_mul, one_mul]

/-- `w = x p ⊕ p` for `p = [x]∼ w`. -/
theorem ev_cons_false' (x w : Word) :
    ev X w = ev X x * ev X (cons false x w) + ev X (cons false x w) := by
  have : ev X w = (ev X x + 1) * ev X (cons false x w) := by
    rw [ev_cons_false, mul_inv_cancel_left]
  rw [add_mul, one_mul] at this
  exact this

/-- Every fractional tree is the value of a word (compare Section 5.2). -/
theorem exists_ev (r : FracTree) : ∃ w, ev FracTree w = r := by
  induction r using FracTree.induction with
  | one => exact ⟨nil, rfl⟩
  | add r s hr hs =>
    obtain ⟨u, rfl⟩ := hr
    obtain ⟨v, rfl⟩ := hs
    exact ⟨cons true (u ++ inv v) v, by
      rw [add_eq_mul (ev _ u) (ev _ v)]; simp [ev_cons_true]⟩
  | mul r s hr hs =>
    obtain ⟨u, rfl⟩ := hr
    obtain ⟨v, rfl⟩ := hs
    exact ⟨u ++ v, by simp⟩
  | inv r hr =>
    obtain ⟨u, rfl⟩ := hr
    exact ⟨inv u, by simp⟩

end Eval

end Word

end Arborescent
