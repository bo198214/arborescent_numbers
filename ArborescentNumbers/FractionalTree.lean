module

public import ArborescentNumbers.Coppice

/-!
# The fractional trees `F`

Definition 28 of the thesis: `F` is the *initial* left-commutative coppice.  Following
Definition 1 it is constructed as the quotient of the term algebra (in no variables) of the
signature `(1, x ⊕ y, x y, x∼)` by the smallest congruence satisfying the defining equations.
`FracTree.existsUnique_hom` is the universal property.
-/

@[expose] public section

namespace Arborescent

/-- Closed terms in the signature `(1, x ⊕ y, x y, x∼)` of coppices. -/
inductive CTerm : Type
  | one : CTerm
  | add : CTerm → CTerm → CTerm
  | mul : CTerm → CTerm → CTerm
  | inv : CTerm → CTerm

namespace CTerm

/-- The smallest congruence on terms that satisfies the equations (1)–(4) of a coppice and
left-commutativity of the addition. -/
inductive Rel : CTerm → CTerm → Prop
  -- the equations
  | right_distrib (r s t) : Rel (mul (add r s) t) (add (mul r t) (mul s t))
  | mul_assoc (r s t) : Rel (mul (mul r s) t) (mul r (mul s t))
  | one_mul (r) : Rel (mul one r) r
  | inv_mul (r) : Rel (mul (inv r) r) one
  | add_left_comm (r s t) : Rel (add r (add s t)) (add s (add r t))
  -- equivalence relation
  | refl (r) : Rel r r
  | symm {r s} : Rel r s → Rel s r
  | trans {r s t} : Rel r s → Rel s t → Rel r t
  -- compatibility with the operations
  | add {r r' s s'} : Rel r r' → Rel s s' → Rel (add r s) (add r' s')
  | mul {r r' s s'} : Rel r r' → Rel s s' → Rel (mul r s) (mul r' s')
  | inv {r r'} : Rel r r' → Rel (inv r) (inv r')

instance setoid : Setoid CTerm := ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩

/-- Evaluation of a term in a coppice. -/
def eval (X : Type*) [Coppice X] : CTerm → X
  | one => 1
  | add r s => eval X r + eval X s
  | mul r s => eval X r * eval X s
  | inv r => (eval X r)⁻¹

theorem Rel.eval_eq (X : Type*) [LcCoppice X] {r s : CTerm} (h : Rel r s) :
    eval X r = eval X s := by
  induction h with
  | right_distrib r s t => exact Coppice.right_distrib _ _ _
  | mul_assoc r s t => exact _root_.mul_assoc _ _ _
  | one_mul r => exact _root_.one_mul _
  | inv_mul r => exact inv_mul_cancel _
  | add_left_comm r s t => exact LcCoppice.add_left_comm _ _ _
  | refl r => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ => simp only [eval, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [eval, ih₁, ih₂]
  | inv _ ih => simp only [eval, ih]

end CTerm

/-- Definition 28: the **fractional trees** `F`, the initial left-commutative coppice. -/
def FracTree : Type := Quotient CTerm.setoid

namespace FracTree

open CTerm

instance : One FracTree := ⟨Quotient.mk _ .one⟩
instance : Add FracTree := ⟨Quotient.map₂ .add fun _ _ h _ _ h' => Rel.add h h'⟩
instance : Mul FracTree := ⟨Quotient.map₂ .mul fun _ _ h _ _ h' => Rel.mul h h'⟩
instance : Inv FracTree := ⟨Quotient.map .inv fun _ _ h => Rel.inv h⟩

instance : Group FracTree :=
  Group.ofLeftAxioms
    (by rintro ⟨r⟩ ⟨s⟩ ⟨t⟩; exact Quotient.sound (Rel.mul_assoc r s t))
    (by rintro ⟨r⟩; exact Quotient.sound (Rel.one_mul r))
    (by rintro ⟨r⟩; exact Quotient.sound (Rel.inv_mul r))

instance : LcCoppice FracTree where
  right_distrib := by rintro ⟨r⟩ ⟨s⟩ ⟨t⟩; exact Quotient.sound (Rel.right_distrib r s t)
  add_left_comm := by rintro ⟨r⟩ ⟨s⟩ ⟨t⟩; exact Quotient.sound (Rel.add_left_comm r s t)

/-- `F` is generated from `1` by the operations `⊕`, `·`, `∼`. -/
@[elab_as_elim]
theorem induction {p : FracTree → Prop} (one : p 1) (add : ∀ r s, p r → p s → p (r + s))
    (mul : ∀ r s, p r → p s → p (r * s)) (inv : ∀ r, p r → p r⁻¹) (r : FracTree) : p r := by
  obtain ⟨t⟩ := r
  induction t with
  | one => exact one
  | add r s hr hs => exact add _ _ hr hs
  | mul r s hr hs => exact mul _ _ hr hs
  | inv r hr => exact inv _ hr

/-- The universal homomorphism from `F` to a left-commutative coppice. -/
def lift (X : Type*) [LcCoppice X] : FracTree →ᶜ X where
  toFun := Quotient.lift (eval X) fun _ _ h => Rel.eval_eq X h
  map_one' := rfl
  map_add' := by rintro ⟨r⟩ ⟨s⟩; rfl
  map_mul' := by rintro ⟨r⟩ ⟨s⟩; rfl
  map_inv' := by rintro ⟨r⟩; rfl

theorem hom_ext {X : Type*} [LcCoppice X] (f g : FracTree →ᶜ X) : f = g := by
  ext r
  induction r using FracTree.induction with
  | one => rw [f.map_one, g.map_one]
  | add r s hr hs => rw [f.map_add, g.map_add, hr, hs]
  | mul r s hr hs => rw [f.map_mul, g.map_mul, hr, hs]
  | inv r hr => rw [f.map_inv, g.map_inv, hr]

/-- `F` is the **initial** left-commutative coppice. -/
theorem existsUnique_hom (X : Type*) [LcCoppice X] : ∃! _f : FracTree →ᶜ X, True :=
  ⟨lift X, trivial, fun _ _ => hom_ext _ _⟩

end FracTree

end Arborescent
