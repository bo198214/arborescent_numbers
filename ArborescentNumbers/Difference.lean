module

public import ArborescentNumbers.Loop
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# The difference of a fractional tree, and cancellation

A fraction `u = [a₁, …, aₘ]∼[b₁, …, bₙ]` can have many representations.  What they have in common is the
formal difference `b₁ + ⋯ + bₙ - (a₁ u + ⋯ + aₘ u)`, an integer combination of elements of `F`.
It is the value `D u` of a function `D` with

* `D 1 = 0` and `D (x ⊕ y) = x + D y`,
* `D (u v) = (D u) v + D v`.

Such a function exists because the pairs `(u, m)` of an element of a left-commutative coppice `X` and an
integer valued function on `X` again form a left-commutative coppice, `Marked X`, and `F` is initial.  This
gives immediately that brackets in `F` determine the multiset (Proposition 67 of the thesis), and
`FracTree.bracket_mul_eq_iff`: two fractions `u = [α]∼[β] = [γ]∼[δ]` satisfy `β - α u = δ - γ u`.

`F` is also cancellative: `a ⊕ x = a ⊕ y` implies `x = y` (Proposition 75).  Let `F'` be the largest
quotient of `F` that is cancellative.  `Marked F'` is cancellative, too, so brackets in `F'` determine the
multiset.  By `FracTree.injective_of_bracket` this implies `F = F'`.

All this is algebra; Ax's theorem is not needed.
-/

@[expose] public section

namespace Arborescent

/-- The addition can be cancelled on the left (Definition 33 and Proposition 84). -/
def Cancellative (X : Type*) [LcCoppice X] : Prop := ∀ a x y : X, a + x = a + y → x = y

theorem Cancellative.shift {X : Type*} [LcCoppice X] (h : Cancellative X) (m : Multiset X) {x y : X}
    (hxy : shift m x = shift m y) : x = y := by
  induction m using Multiset.induction with
  | empty => exact hxy
  | cons a m ih => exact ih (h a _ _ (by rwa [shift_cons, shift_cons] at hxy))

/-! ### Pairs of an element and an integer valued function

The function `D` of the introduction is `fun u => (FracTree.lift (Marked FracTree) u).2`. -/

/-- An element of `X` together with a function `X → ℤ`, which is read as a formal sum. -/
@[ext] structure Marked (X : Type*) where
  fst : X
  snd : X → ℤ

namespace Marked

open Classical in
/-- The formal sum with the only summand `x`. -/
noncomputable def pt {X : Type*} (x y : X) : ℤ := if y = x then 1 else 0

variable {X : Type*} [LcCoppice X]

theorem pt_mul (x v y : X) : pt x (y * v⁻¹) = pt (x * v) y := by
  classical
  have h : y * v⁻¹ = x ↔ y = x * v := mul_inv_eq_iff_eq_mul
  by_cases h' : y = x * v
  · rw [pt, pt, ite_eq_left h', ite_eq_left (h.mpr h')]
  · rw [pt, pt, ite_eq_right h', ite_eq_right (mt h.mp h')]

instance : One (Marked X) := ⟨⟨1, fun _ => 0⟩⟩
instance : Mul (Marked X) := ⟨fun u v => ⟨u.1 * v.1, fun x => u.2 (x * v.1⁻¹) + v.2 x⟩⟩
instance : Inv (Marked X) := ⟨fun u => ⟨u.1⁻¹, fun x => -u.2 (x * u.1)⟩⟩
noncomputable instance : Add (Marked X) := ⟨fun u v => ⟨u.1 + v.1, fun x => pt u.1 x + v.2 x⟩⟩

theorem fst_add (u v : Marked X) : (u + v).1 = u.1 + v.1 := rfl
theorem snd_add (u v : Marked X) (x : X) : (u + v).2 x = pt u.1 x + v.2 x := rfl
theorem snd_mul (u v : Marked X) (x : X) : (u * v).2 x = u.2 (x * v.1⁻¹) + v.2 x := rfl

instance : Group (Marked X) :=
  Group.ofLeftAxioms
    (fun u v w => by
      ext x
      · exact mul_assoc _ _ _
      · change u.2 (x * w.1⁻¹ * v.1⁻¹) + v.2 (x * w.1⁻¹) + w.2 x =
          u.2 (x * (v.1 * w.1)⁻¹) + (v.2 (x * w.1⁻¹) + w.2 x)
        rw [mul_inv_rev, mul_assoc x, add_assoc])
    (fun u => by
      ext x
      · exact one_mul _
      · exact zero_add _)
    (fun u => by
      ext x
      · exact inv_mul_cancel _
      · change -u.2 (x * u.1⁻¹ * u.1) + u.2 x = 0
        rw [inv_mul_cancel_right, neg_add_cancel])

noncomputable instance : LcCoppice (Marked X) where
  right_distrib u v w := by
    ext x
    · exact Coppice.right_distrib _ _ _
    · change pt u.1 (x * w.1⁻¹) + v.2 (x * w.1⁻¹) + w.2 x =
        pt (u.1 * w.1) x + (v.2 (x * w.1⁻¹) + w.2 x)
      rw [pt_mul, add_assoc]
  add_left_comm u v w := by
    ext x
    · exact LcCoppice.add_left_comm _ _ _
    · exact _root_.add_left_comm (pt u.1 x) (pt v.1 x) (w.2 x)

theorem cancellative (h : Cancellative X) : Cancellative (Marked X) := fun a x y hxy => by
  ext z
  · exact h _ _ _ (congrArg fst hxy)
  · exact add_left_cancel (congrFun (congrArg snd hxy) z)

/-- The first component. -/
def fstHom (X : Type*) [LcCoppice X] : Marked X →ᶜ X where
  toFun := fst
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_inv' _ := rfl

theorem fst_lift (r : FracTree) : (FracTree.lift (Marked X) r).1 = FracTree.lift X r := by
  let g : FracTree →ᶜ X :=
    { toFun := fun r => (FracTree.lift (Marked X) r).1
      map_one' := rfl
      map_add' := fun a b => by rw [(FracTree.lift (Marked X)).map_add]; rfl
      map_mul' := fun a b => by rw [(FracTree.lift (Marked X)).map_mul]; rfl
      map_inv' := fun a => by rw [(FracTree.lift (Marked X)).map_inv]; rfl }
  exact congrArg (fun f : FracTree →ᶜ X => f r) (FracTree.hom_ext g (FracTree.lift X))

open Classical in
theorem snd_shift (m : Multiset (Marked X)) (z : Marked X) (x : X) :
    (shift m z).2 x = (m.map fst).count x + z.2 x := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    rw [shift_cons, snd_add, ih, Multiset.map_cons, Multiset.count_cons, pt]
    push_cast
    ring

open Classical in
/-- The second component of a bracket is the multiset of its elements. -/
theorem snd_lift_bracket (α : Multiset FracTree) (x : X) :
    (FracTree.lift (Marked X) (bracket α)).2 x = (α.map (FracTree.lift X)).count x := by
  rw [bracket, CoppiceHom.map_shift, snd_shift, Multiset.map_map, (FracTree.lift (Marked X)).map_one]
  simp only [Function.comp_def, fst_lift]
  exact add_zero _

/-- In `Marked X` brackets determine the multiset of the images in `X`. -/
theorem map_lift_eq (X : Type*) [LcCoppice X] {α β : Multiset FracTree}
    (h : FracTree.lift (Marked X) (bracket α) = FracTree.lift (Marked X) (bracket β)) :
    α.map (FracTree.lift X) = β.map (FracTree.lift X) := by
  classical
  ext x
  have h1 := congrFun (congrArg snd h) x
  rw [snd_lift_bracket, snd_lift_bracket] at h1
  exact_mod_cast h1

end Marked

/-! ### `F` is cancellative -/

namespace FracTree

/-- Two elements of `F` have the same image in every cancellative coppice. -/
def Indist (r s : FracTree) : Prop :=
  ∀ (X : Type) [LcCoppice X], Cancellative X → lift X r = lift X s

/-- The largest cancellative quotient of `F`. -/
def CancSetoid : Setoid FracTree :=
  ⟨Indist, fun _ _ _ _ => rfl, fun h X _ hX => (h X hX).symm,
    fun h h' X _ hX => (h X hX).trans (h' X hX)⟩

/-- The largest cancellative quotient of `F`. -/
def Canc : Type := Quotient CancSetoid

namespace Canc

instance : One Canc := ⟨Quotient.mk _ 1⟩
instance : Add Canc := ⟨Quotient.map₂ (· + ·) fun _ _ h _ _ h' X _ hX => by
  simp only [(lift X).map_add, h X hX, h' X hX]⟩
instance : Mul Canc := ⟨Quotient.map₂ (· * ·) fun _ _ h _ _ h' X _ hX => by
  simp only [(lift X).map_mul, h X hX, h' X hX]⟩
instance : Inv Canc := ⟨Quotient.map (·⁻¹) fun _ _ h X _ hX => by
  simp only [(lift X).map_inv, h X hX]⟩

instance : Group Canc :=
  Group.ofLeftAxioms
    (by rintro ⟨r⟩ ⟨s⟩ ⟨t⟩; exact congrArg (Quotient.mk _) (mul_assoc r s t))
    (by rintro ⟨r⟩; exact congrArg (Quotient.mk _) (one_mul r))
    (by rintro ⟨r⟩; exact congrArg (Quotient.mk _) (inv_mul_cancel r))

instance : LcCoppice Canc where
  right_distrib := by
    rintro ⟨r⟩ ⟨s⟩ ⟨t⟩; exact congrArg (Quotient.mk _) (Coppice.right_distrib r s t)
  add_left_comm := by
    rintro ⟨r⟩ ⟨s⟩ ⟨t⟩; exact congrArg (Quotient.mk _) (LcCoppice.add_left_comm r s t)

theorem cancellative : Cancellative Canc := by
  rintro ⟨a⟩ ⟨x⟩ ⟨y⟩ h
  refine Quotient.sound fun X _ hX => hX (lift X a) _ _ ?_
  rw [← (lift X).map_add, ← (lift X).map_add]
  exact Quotient.exact h X hX

theorem lift_eq (r : FracTree) : lift Canc r = Quotient.mk _ r := by
  let g : FracTree →ᶜ Canc := ⟨Quotient.mk _, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  exact congrArg (fun f : FracTree →ᶜ Canc => f r) (hom_ext (lift Canc) g)

theorem lift_injective : Function.Injective (lift Canc) := by
  refine injective_of_bracket _ fun α β h => ?_
  have h1 : lift Canc (bracket α) = lift Canc (bracket β) := by
    rw [bracket, bracket, CoppiceHom.map_shift, CoppiceHom.map_shift, (lift Canc).map_one]
    exact h
  rw [lift_eq, lift_eq] at h1
  exact Marked.map_lift_eq Canc
    (Quotient.exact h1 (Marked Canc) (Marked.cancellative cancellative))

end Canc

/-- **`F` is cancellative** (Proposition 75 of the thesis). -/
theorem cancellative : Cancellative FracTree := fun a x y h =>
  Canc.lift_injective (Canc.cancellative (lift Canc a) _ _ (by
    rw [← (lift Canc).map_add, ← (lift Canc).map_add, h]))

/-! ### Brackets and fractions -/

theorem lift_self (r : FracTree) : lift FracTree r = r :=
  congrArg (fun f : FracTree →ᶜ FracTree => f r)
    (hom_ext (lift FracTree) ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩)

/-- Brackets of fractional trees determine the multiset (Proposition 67). -/
theorem bracket_injective {α β : Multiset FracTree} (h : bracket α = bracket β) : α = β := by
  simpa [lift_self] using Marked.map_lift_eq FracTree (congrArg _ h)

/-- Common factors can be cancelled in a fraction (with Definition 33: `F` is cancellative). -/
theorem bracket_add_mul_eq_iff (γ α β : Multiset FracTree) (u : FracTree) :
    bracket (γ + α) * u = bracket (γ.map (· * u) + β) ↔ bracket α * u = bracket β := by
  simp only [bracket, shift_mul, shift_add]
  exact ⟨cancellative.shift _, fun h => by rw [h]⟩

/-- Two fractions `u = [γ]∼[δ]` and `[α]∼[β]` are equal if and only if the formal differences `β - α u` and
`δ - γ u` are equal. -/
theorem bracket_mul_eq_iff {γ δ : Multiset FracTree} {u : FracTree}
    (h : bracket γ * u = bracket δ) (α β : Multiset FracTree) :
    bracket α * u = bracket β ↔ α.map (· * u) + δ = β + γ.map (· * u) := by
  have h1 : bracket (α.map (· * u) + δ) = shift (γ.map (· * u)) (bracket α * u) := by
    rw [bracket, shift_add, ← bracket, ← h, bracket, bracket, shift_mul, shift_mul, ← shift_add,
      ← shift_add, add_comm]
  have h2 : bracket (β + γ.map (· * u)) = shift (γ.map (· * u)) (bracket β) := by
    rw [add_comm, bracket, shift_add, ← bracket]
  constructor
  · intro h'
    exact bracket_injective (by rw [h1, h2, h'])
  · intro h'
    exact cancellative.shift _ (by rw [← h1, ← h2, h'])

/-- The product of two fractions `u = [α]∼[β]` and `v = [γ]∼[δ]`. -/
theorem bracket_mul_mul {α β γ δ : Multiset FracTree} {u v : FracTree}
    (hu : bracket α * u = bracket β) (hv : bracket γ * v = bracket δ) :
    bracket (γ.map (· * u⁻¹) + α) * (u * v) = bracket (β.map (· * v) + δ) := by
  have h1 : (γ.map (· * u⁻¹)).map (· * (u * v)) = γ.map (· * v) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => by simp [mul_assoc]
  rw [bracket, shift_mul, one_mul, Multiset.map_add, h1, shift_add]
  have h2 : shift (α.map (· * (u * v))) (u * v) = shift (β.map (· * v)) v := by
    have := congrArg (· * v) hu
    simp only [bracket, shift_mul, one_mul, Multiset.map_map, Function.comp_def, mul_assoc] at this
    exact this
  rw [h2, bracket, shift_add, ← bracket, ← hv, bracket, shift_mul, one_mul, ← shift_add, ← shift_add,
    add_comm]

end FracTree

end Arborescent
