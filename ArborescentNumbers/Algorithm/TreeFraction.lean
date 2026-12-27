module

public import ArborescentNumbers.Algorithm.Word

/-!
# Reducing tree fractions: the program

A tree fraction `[a₁, …, aₘ]∼[b₁, …, bₙ]` has denominators `aᵢ` and numerators `bⱼ`, which are again tree
fractions.  This file contains the algorithm that reduces a tree fraction, i.e. that cancels as much as
possible.  It is a program without Mathlib.  Its correctness is proved in `Reduction.lean`.
-/

@[expose] public section

universe u v

namespace Arborescent

/-- A tree fraction as a list of numerators (sign `true`) and denominators (sign `false`). -/
inductive FracList : Type
  | nil : FracList
  | cons (sign : Bool) (x : FracList) (r : FracList) : FracList
deriving Repr

/-- Remove pairs `a`, `b` with `r a b` from the two lists, as long as there are any. -/
def strip {α : Type u} {β : Type v} (r : α → β → Bool) : List α → List β → List α × List β
  | [], bs => ([], bs)
  | a :: as, bs =>
    match bs.find? (r a) with
    | none => let t := strip r as bs; (a :: t.1, t.2)
    | some _ => strip r as (bs.eraseP (r a))

namespace FracList

/-- The number of all entries on all levels. -/
def size : FracList → Nat
  | nil => 0
  | cons _ x r => 1 + size x + size r

/-- The numerators (`s = true`) or the denominators (`s = false`). -/
def entries (s : Bool) : FracList → List FracList
  | nil => []
  | cons s' x r => if s' = s then x :: entries s r else entries s r

/-- The tree fraction with the denominators `A` and the numerators `B`. -/
def ofLists (A B : List FracList) : FracList := A.foldr (cons false) (B.foldr (cons true) nil)

/-- Exchange numerators and denominators. -/
def inv : FracList → FracList
  | nil => nil
  | cons s x r => cons (!s) x (inv r)

/-- Compare two tree fractions up to the order of the entries on each level.  The first argument bounds the
recursion. -/
def eqvAux : Nat → FracList → FracList → Bool
  | 0, _, _ => true
  | n + 1, r, s => size r == size s &&
      [false, true].all fun e =>
        let t := strip (eqvAux n) (entries e r) (entries e s)
        t.1.isEmpty && t.2.isEmpty

/-- Are two tree fractions equal up to the order of the entries on each level? -/
def eqv (r s : FracList) : Bool := eqvAux (size r + size s) r s

/-- The **reducing multiplication** of two reduced tree fractions `r = [A]∼[B]` and `s = [C]∼[D]`
(compare Definition 35 of the thesis).  The product is `[C r∼, A]∼[B s, D]`.

* A common element of `B` and `C` can be cancelled.
* Otherwise only an element `a` of `A` can be cancelled with an element `d` of `D`, and only if `a∼ d` is
  the value of the whole product.  In this case `a∼ d` is already the result.

The first argument bounds the recursion. -/
def mulAux : Nat → FracList → FracList → FracList
  | 0, _, _ => nil
  | n + 1, r, s =>
    let A := entries false r
    let D := entries true s
    let h := strip eqv (entries false s) (entries true r)
    let P := h.1.map fun y => mulAux n y r.inv
    let Q := h.2.map fun x => mulAux n x s
    let isValue := fun w =>
      let t := strip (fun a d => eqv (mulAux n a.inv d) w) A D
      eqv (ofLists (P ++ t.1) (Q ++ t.2)) w
    match (A.flatMap fun a => D.map fun d => mulAux n a.inv d).find? isValue with
    | some w => w
    | none => ofLists (P ++ A) (Q ++ D)

/-- The reducing multiplication. -/
def mul (r s : FracList) : FracList := mulAux (size r + size s) r s

/-- Reduce a tree fraction with reduced entries: the product of `[A]∼` and `[B]`. -/
def reduceTop (r : FracList) : FracList :=
  mul (ofLists (entries false r) []) (ofLists [] (entries true r))

/-- Reduce all entries. -/
def reduceEntries : FracList → FracList
  | nil => nil
  | cons s x r => cons s (reduceTop (reduceEntries x)) (reduceEntries r)

/-- **The cancellation algorithm**: reduce the entries, then the fraction itself. -/
def reduce (r : FracList) : FracList := reduceTop (reduceEntries r)

end FracList

/-- The reduced tree fraction of a term, with `x ⊕ y = [x y∼] y`. -/
def CTerm.toFracList : CTerm → FracList
  | one => .nil
  | add r s => .mul (.cons true (.mul r.toFracList s.toFracList.inv) .nil) s.toFracList
  | mul r s => .mul r.toFracList s.toFracList
  | inv r => r.toFracList.inv

end Arborescent
