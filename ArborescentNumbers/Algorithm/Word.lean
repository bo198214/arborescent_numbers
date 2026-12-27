module

/-!
# Words and the decision procedures: the programs

This file and the other files in `ArborescentNumbers/Algorithm` contain only programs and do not import
Mathlib, so that they can be compiled to the executable `arborder`.  Their correctness is proved in
`DecideEq.lean`, `DecideAtOne.lean`, `DecideAtInfinity.lean` and `CertAtInfinity.lean`.
-/

@[expose] public section

universe u v

namespace Arborescent

/-- Words in the letters `[x]` (sign `true`) and `[x]∼` (sign `false`), `x` again a word. -/
inductive Word : Type
  | nil : Word
  | cons (sign : Bool) (x : Word) (w : Word) : Word
deriving DecidableEq, Repr

namespace Word

/-- The total number of letters, including those inside letters. -/
def size : Word → Nat
  | nil => 0
  | cons _ x w => 1 + size x + size w

/-- The number of outer letters. -/
def len : Word → Nat
  | nil => 0
  | cons _ _ w => len w + 1

/-- Concatenation. -/
def append : Word → Word → Word
  | nil, v => v
  | cons s x w, v => cons s x (append w v)

instance : Append Word := ⟨append⟩

/-- The formal inverse of a word. -/
def inv : Word → Word
  | nil => nil
  | cons s x w => inv w ++ cons (!s) x nil

/-- `w` without its first letter if this cancels `[x]` or `[x]∼`, otherwise `w` with this letter. -/
def rcons (s : Bool) (x w : Word) : Word :=
  match w with
  | nil => cons s x nil
  | cons s' x' w' => if s' ≠ s ∧ x' = x then w' else cons s x (cons s' x' w')

/-- Concatenation with cancelling. -/
def rapp : Word → Word → Word
  | nil, v => v
  | cons s x w, v => rcons s x (rapp w v)

/-- Cancel all neighbouring inverse letters. -/
def red : Word → Word
  | nil => nil
  | cons s x w => rcons s (red x) (red w)

/-- The first `n` letters of a word. -/
def take : Nat → Word → Word
  | 0, _ => nil
  | _ + 1, nil => nil
  | n + 1, cons s x w => cons s x (take n w)

/-- The ways `(u', x, t)` to cut `u ++ w` at a letter with the sign `s` of `w`. -/
def cuts (s : Bool) : Word → Word → List (Word × Word × Word)
  | _, nil => []
  | u, cons s' x t =>
    if s' = s then (u, x, t) :: cuts s (u ++ cons s' x nil) t else cuts s (u ++ cons s' x nil) t

/-- The word of a pair of a negative letter `a` and a positive letter `b`. -/
def pairWord (a b : Word × Word × Word) : Word :=
  if len a.2.2 < len b.2.2 then
    inv a.2.1 ++ (b.2.1 ++ take (len b.2.2 - len a.2.2 - 1) b.2.2)
  else inv a.2.1 ++ (b.2.1 ++ (b.2.2 ++ a.1))

end Word

/-- Closed terms in the signature `(1, x ⊕ y, x y, x∼)` of coppices. -/
inductive CTerm : Type
  | one : CTerm
  | add : CTerm → CTerm → CTerm
  | mul : CTerm → CTerm → CTerm
  | inv : CTerm → CTerm
deriving DecidableEq, Repr

/-- The word of a term. -/
def CTerm.toWord : CTerm → Word
  | one => .nil
  | add r s => .cons true (toWord r ++ (toWord s).inv) (toWord s)
  | mul r s => toWord r ++ toWord s
  | inv r => (toWord r).inv

/-! ### Equality -/

/-- Remove the first element with the property `p` from a list. -/
def extractFirst {β : Type u} (p : β → Bool) : List β → Option (β × List β)
  | [] => none
  | b :: bs => if p b then some (b, bs) else (extractFirst p bs).map fun x => (x.1, b :: x.2)

/-- Greedy search for a matching of two lists by the relation `r`. -/
def matchLists {α : Type u} {β : Type v} (r : α → β → Bool) : List α → List β → Bool
  | [], bs => bs.isEmpty
  | a :: as, bs =>
    match extractFirst (r a) bs with
    | none => false
    | some x => matchLists r as x.2

/-- The first coefficients of a series `X + a X² + b/2 X³ + c/6 X⁴`; for fractional trees `a`, `b`, `c` are
integers. -/
@[ext] structure Jet where
  a : Int
  b : Int
  c : Int
deriving DecidableEq

namespace Jet

/-- Composition. -/
def mul (f g : Jet) : Jet :=
  ⟨f.a + g.a, f.b + g.b + 4 * f.a * g.a, f.c + g.c + 6 * f.a * (g.b + g.a * g.a) + 9 * f.b * g.a⟩

/-- The compositional inverse. -/
def inv (f : Jet) : Jet :=
  ⟨-f.a, 4 * f.a * f.a - f.b, 15 * f.a * f.b - 30 * f.a * f.a * f.a - f.c⟩

/-- `g · exp f` -/
def add (f g : Jet) : Jet :=
  ⟨g.a + 1, g.b + 2 * g.a + 2 * f.a + 1,
    g.c + 3 * g.b + 6 * g.a * f.a + 3 * g.a + 3 * f.b + 6 * f.a + 1⟩

/-- The series `X`. -/
def one : Jet := ⟨0, 0, 0⟩

end Jet

namespace Word

/-- The first coefficients of the expansion of a word at `1`. -/
def jet : Word → Jet
  | nil => .one
  | cons true x w => ((jet x).add .one).mul (jet w)
  | cons false x w => ((jet x).add .one).inv.mul (jet w)

/-- The algorithm: does `w` have the value `1` in `F`?  The first argument bounds the recursion. -/
def isOneAux : Nat → Word → Bool
  | 0, _ => true
  | n + 1, w => jet w = .one &&
      matchLists (fun a b => isOneAux n (red (pairWord a b))) (cuts false nil w) (cuts true nil w)

/-- Decides whether `w` has the value `1` in `F`. -/
def isOne (w : Word) : Bool := isOneAux (size w) (red w)

/-- Decides whether two words have the same value in `F`. -/
def eqW (a b : Word) : Bool := a == b || isOne (rapp (inv a) b)

end Word

/-! ### Truncated series with rational coefficients -/

/-- The coefficient of a truncated series. -/
def cf (a : Array Rat) (n : Nat) : Rat := a.getD n 0

/-- `f 0 + ⋯ + f (n - 1)`. -/
def sumTo : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

/-- The coefficient of a product. -/
def mulCoeff (a b : Array Rat) (n : Nat) : Rat := sumTo (n + 1) fun i => cf a i * cf b (n - i)

/-- The first `N` coefficients of a product. -/
def mulT (N : Nat) (a b : Array Rat) : Array Rat := Array.ofFn fun n : Fin N => mulCoeff a b n

/-- The first `N` coefficients of `exp a`, if `a` has no constant term. -/
def expT (a : Array Rat) : Nat → Array Rat
  | 0 => #[]
  | 1 => #[1]
  | n + 2 =>
    let e := expT a (n + 1)
    e.push (sumTo (n + 1) (fun k => cf e (n - k) * (cf a (k + 1) * ((k : Rat) + 1))) / ((n : Rat) + 1))

/-- `-a` -/
def negT (a : Array Rat) : Array Rat := a.map fun x => -x

/-- The first `N` coefficients of the solution `p` of `p · exp (f p) = q`. -/
def solveT (f : Nat → Array Rat → Array Rat) (q : Array Rat) : Nat → Array Rat
  | 0 => #[]
  | k + 1 =>
    let p := solveT f q k
    p.push (mulCoeff q (expT (negT (f k p)) k) k)

namespace Word

/-- The first `N` coefficients of `w ∘ p`. -/
def evalT : Word → Nat → Array Rat → Array Rat
  | nil, _, p => p
  | cons true x w, N, p =>
    let q := evalT w N p
    mulT N q (expT (evalT x N q) N)
  | cons false x w, N, p => solveT (evalT x) (evalT w N p) N

/-- The first `N` coefficients of the expansion of `w` at `1`, in logarithmic coordinates. -/
def series (w : Word) (N : Nat) : Array Rat := evalT w N #[0, 1]

/-- The first index below `N` with different coefficients. -/
def firstDiff (u v : Word) (N : Nat) : Option Nat :=
  let a := series u N
  let b := series v N
  (List.range N).find? fun n => cf a n != cf b n

/-- Compare two words at `1` by the first `N` coefficients.  The result `.eq` only means that these are
equal. -/
def cmpSeries (u v : Word) (N : Nat) : Ordering :=
  match firstDiff u v N with
  | none => .eq
  | some n => if cf (series u N) n < cf (series v N) n then .lt else .gt

/-- Compare two words at `1` with at most `2 ^ k` coefficients.  `Word.cmpAtOne` is the version without a
bound. -/
def compareAtOne? (k : Nat) (u v : Word) : Option Ordering :=
  if isOne (rapp (inv u) v) then some .eq
  else (List.range (k + 1)).findSome? fun j =>
    match cmpSeries u v (2 ^ j) with
    | .eq => none
    | r => some r

end Word

/-! ### Trees without inverses at infinity -/

/-- Terms in `1` and `x ⊕ y`. -/
inductive AddTree : Type
  | one : AddTree
  | add (r s : AddTree) : AddTree
deriving DecidableEq, Repr

namespace AddTree

/-- The number of nodes. -/
def size : AddTree → Nat
  | one => 1
  | add r s => size r + size s

/-- Multiplication, by the right distributive law. -/
def mul : AddTree → AddTree → AddTree
  | one, t => t
  | add r s, t => add (mul r t) (mul s t)

/-- The lexicographic comparison of terms, read as lists. -/
def cmp : AddTree → AddTree → Ordering
  | one, one => .eq
  | one, add _ _ => .lt
  | add _ _, one => .gt
  | add r s, add r' s' => (cmp r r').then (cmp s s')

/-- Insert an element into a descending list. -/
def insert (r : AddTree) : AddTree → AddTree
  | one => add r one
  | add r' s => if cmp r' r = .lt then add r (add r' s) else add r' (insert r s)

/-- Sort all multisets recursively. -/
def norm : AddTree → AddTree
  | one => one
  | add r s => insert (norm r) (norm s)

/-- The algorithm: compares the functions of two terms for large arguments. -/
def cmpAtInfty (a b : AddTree) : Ordering := cmp (norm a) (norm b)

end AddTree

/-- The term without inverses and products, if there are no inverses. -/
def CTerm.toAddTree? : CTerm → Option AddTree
  | one => some .one
  | add r s => return .add (← toAddTree? r) (← toAddTree? s)
  | mul r s => return .mul (← toAddTree? r) (← toAddTree? s)
  | inv _ => none

end Arborescent
