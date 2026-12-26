module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Logic.Equiv.Defs

/-!
# Coppices

Section 5 of H. Trappmann, *Arborescent Numbers: Higher Arithmetic Operations and Division Trees*
(University of Potsdam, 2007).

The thesis writes the addition of a coppice as `x ⊕ y` and the inversion as `x∼`; here they are
`x + y` and `x⁻¹`.  Beware that `+` is in general neither associative nor commutative.
-/

@[expose] public section

namespace Arborescent

/-- Definition 20: a **coppice** is a group with an additional binary operation `+` over which the
multiplication is right-distributive: `(r + s) * t = r * t + s * t`. -/
class Coppice (X : Type*) extends Group X, Add X where
  protected right_distrib : ∀ r s t : X, (r + s) * t = r * t + s * t

/-- Definitions 10 and 20: a **left-commutative coppice** (lc-coppice). -/
class LcCoppice (X : Type*) extends Coppice X where
  protected add_left_comm : ∀ a b c : X, a + (b + c) = b + (a + c)

instance (X : Type*) [Coppice X] : RightDistribClass X := ⟨Coppice.right_distrib⟩

/-- Homomorphisms of coppices: they respect all four operations `1`, `+`, `*`, `⁻¹`. -/
structure CoppiceHom (X Y : Type*) [Coppice X] [Coppice Y] where
  toFun : X → Y
  map_one' : toFun 1 = 1
  map_add' : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul' : ∀ a b, toFun (a * b) = toFun a * toFun b
  map_inv' : ∀ a, toFun a⁻¹ = (toFun a)⁻¹

/-- Isomorphisms of coppices. -/
structure CoppiceEquiv (X Y : Type*) [Coppice X] [Coppice Y] extends
    X ≃ Y, CoppiceHom X Y

@[inherit_doc] infixr:25 " →ᶜ " => CoppiceHom
@[inherit_doc] infix:25 " ≃ᶜ " => CoppiceEquiv

namespace CoppiceHom

variable {X Y Z : Type*} [Coppice X] [Coppice Y] [Coppice Z]

instance : FunLike (X →ᶜ Y) X Y where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : X →ᶜ Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

theorem map_one (f : X →ᶜ Y) : f 1 = 1 := f.map_one'
theorem map_add (f : X →ᶜ Y) (a b : X) : f (a + b) = f a + f b := f.map_add' a b
theorem map_mul (f : X →ᶜ Y) (a b : X) : f (a * b) = f a * f b := f.map_mul' a b
theorem map_inv (f : X →ᶜ Y) (a : X) : f a⁻¹ = (f a)⁻¹ := f.map_inv' a

/-- A bijective homomorphism is an isomorphism. -/
noncomputable def toEquiv (f : X →ᶜ Y) (hf : Function.Bijective f) : X ≃ᶜ Y :=
  { Equiv.ofBijective f hf, f with }

end CoppiceHom

end Arborescent
