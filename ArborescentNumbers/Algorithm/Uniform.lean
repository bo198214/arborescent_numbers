module

public import ArborescentNumbers.Algorithm.TreeFraction

/-!
# The uniform order of two trees: the program

Let `g : ℝ → ℝ` be a strictly increasing continuous function with positive values.  It gives a coppice of
functions `ℝ → ℝ` with `(f ⊕ h)(x) = h(x) + g(f(x))`.  In the **uniform order** `r` is less than `s` if
`r(x) < s(x)` for all these `g` and all `x`; see `UniformOrder.lean`.

This file contains the algorithm that decides the uniform order.  It is a program without Mathlib.  Its
correctness is proved in `DecideUniform.lean`.

The algorithm computes the values of all subexpressions at the point `0`, for all functions `g` at once.  The
function `g` is only used at finitely many points.  So the values are finitely many real numbers, the
**coordinates**, which satisfy linear equations and strict inequalities.  All solutions of such a system form a
convex cone, which is given by finitely many generators, the **rays**.  If the order of two points is needed
and not yet determined, the algorithm splits the cone.
-/

@[expose] public section

namespace Arborescent

namespace Uniform

/-- A generator of a cone: the list of its coordinates. -/
abbrev Ray := Array Int

/-- The difference of the coordinates `e.1` and `e.2`. -/
def diff (c : Ray) (e : Nat × Nat) : Int := c.getD e.1 0 - c.getD e.2 0

/-- Divide the coordinates by their greatest common divisor. -/
def normalize (c : Ray) : Ray :=
  let g := c.foldl (fun g x => Nat.gcd g x.natAbs) 0
  if g ≤ 1 then c else c.map (· / (g : Int))

/-- A set of possible values of the coordinates `0, …, dim - 1`.  Coordinate `0` is always zero. -/
structure State where
  /-- the number of the coordinates -/
  dim : Nat
  /-- the generators of the cone -/
  rays : List Ray
  /-- the strict inequalities: coordinate `e.1` is greater than coordinate `e.2` -/
  gts : List (Nat × Nat)
  /-- the known values `(u, G)` of `g`: coordinate `G` is the value of `g` at coordinate `u`.  They are
  sorted. -/
  table : List (Nat × Nat)

/-- The set of the inequalities that are equations for the ray `c`, as a bit mask. -/
def zeros (c : Ray) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: A => 2 * zeros c A + (diff c e == 0).toNat

/-- Remove superfluous rays: `c` is superfluous if another ray satisfies all equations of `c` and some more,
but not all. -/
def prune (A : List (Nat × Nat)) (C : List Ray) : List Ray :=
  let L := C.map fun c => (zeros c A, c)
  let all := 2 ^ A.length - 1
  (L.filter fun x => L.all fun y => y.1 == all || x.1 == y.1 || (x.1 &&& y.1) != x.1).map (·.2)

/-- The rays between a ray with `diff c e > 0` and a ray with `diff c e < 0`. -/
def cut (C : List Ray) (e : Nat × Nat) : List Ray :=
  (C.filter fun a => 0 < diff a e).flatMap fun a => (C.filter fun b => diff b e < 0).map fun b =>
    normalize (Array.zipWith (fun x y => diff a e * y - diff b e * x) a b)

namespace State

/-- The part of `σ` where coordinate `i` is greater than coordinate `j`, if it is not empty. -/
def gt (σ : State) (i j : Nat) : List State :=
  if σ.rays.all fun c => diff c (i, j) ≤ 0 then []
  else if σ.rays.all fun c => 0 ≤ diff c (i, j) then [{ σ with gts := (i, j) :: σ.gts }]
  else [{ σ with
    gts := (i, j) :: σ.gts
    rays := prune ((i, j) :: σ.gts)
      ((σ.rays.filter fun c => 0 ≤ diff c (i, j)) ++ cut σ.rays (i, j)).eraseDups }]

/-- The part of `σ` where the coordinates `i` and `j` are equal, if it is not empty. -/
def eq (σ : State) (i j : Nat) : List State :=
  if σ.rays.all fun c => diff c (i, j) = 0 then [σ]
  else
    let C := prune σ.gts ((σ.rays.filter fun c => diff c (i, j) = 0) ++ cut σ.rays (i, j)).eraseDups
    if σ.gts.all fun e => C.any fun c => 0 < diff c e then [{ σ with rays := C }] else []

/-- A new coordinate: the sum of the coordinates `i` and `j`. -/
def add (σ : State) (i j : Nat) : State :=
  { σ with dim := σ.dim + 1, rays := σ.rays.map fun c => c.push (c.getD i 0 + c.getD j 0) }

/-- A new coordinate that is greater (`up = true`) or less (`up = false`) than coordinate `i`. -/
def fresh (σ : State) (i : Nat) (up : Bool) : State :=
  { σ with
    dim := σ.dim + 1
    rays := (Array.replicate σ.dim 0).push (if up then 1 else -1) :: σ.rays.map fun c => c.push (c.getD i 0)
    gts := (if up then (σ.dim, i) else (i, σ.dim)) :: σ.gts }

/-- The value of `g` at coordinate `u`.  The table of `σ` is `pre ++ t`, coordinate `u` is greater than the
points in `pre`, and coordinate `prev` is the last value in `pre`, or zero. -/
def look (u prev : Nat) (pre : List (Nat × Nat)) : List (Nat × Nat) → State → List (Nat × State)
  | [], σ => [(σ.dim, { σ.fresh prev true with table := pre ++ [(u, σ.dim)] })]
  | (u', G) :: t, σ =>
    ((σ.eq u u').map fun τ => (G, τ)) ++
    ((σ.gt u u').flatMap fun τ => look u G (pre ++ [(u', G)]) t τ) ++
    ((σ.gt u' u).flatMap fun τ => ((τ.fresh prev true).gt G τ.dim).map fun ρ =>
      (τ.dim, { ρ with table := pre ++ (u, τ.dim) :: (u', G) :: t }))

end State

/-- Does the tree fraction have denominators? -/
def hasDen : FracList → Bool
  | .nil => false
  | .cons s _ r => !s || hasDen r

/-- The value of `x = [A]∼[B]` at coordinate `p` is the number `q` with `q + ∑ g(a(q)) = p + ∑ g(b(p))`.
The two sides are computed by `B` and `A`. -/
def solve (den : Bool) (B A : Nat → Nat → State → List (Nat × State)) (p : Nat) (σ : State) :
    List (Nat × State) :=
  (B p p σ).flatMap fun y =>
    if den then
      (A y.2.dim y.2.dim (y.2.fresh y.1 false)).flatMap fun z =>
        (z.2.eq z.1 y.1).map fun τ => (y.2.dim, τ)
    else [y]

/-- Coordinate `acc` plus the sum of `g(x(p))` over all numerators (`e = true`) or denominators
(`e = false`) `x` of a tree fraction.  The result is a list of cases. -/
def sum : FracList → Bool → Nat → Nat → State → List (Nat × State)
  | .nil, _, _, acc, σ => [(acc, σ)]
  | .cons s x r, e, p, acc, σ =>
    if s = e then
      (solve (hasDen x) (sum x true) (sum x false) p σ).flatMap fun q =>
        (q.2.look q.1 0 [] q.2.table).flatMap fun G => sum r e p G.2.dim (G.2.add acc G.1)
    else sum r e p acc σ

/-- The value of a tree fraction at coordinate `p`. -/
def value (r : FracList) : Nat → State → List (Nat × State) := solve (hasDen r) (sum r true) (sum r false)

/-- Can coordinate `q` be the value of `s` at the point zero? -/
def check (s : FracList) (q : Nat) (σ : State) : Bool :=
  (sum s true 0 0 σ).any fun y => (sum s false q q y.2).any fun z => !(z.2.eq z.1 y.1).isEmpty

/-- Is there a function `g` such that the values of `r` and `s` at the point zero have the order `o`? -/
def possible (r s : FracList) (o : Ordering) : Bool :=
  (value r 0 ⟨1, [], [], []⟩).any fun a =>
    match o with
    | .lt => check s a.2.dim (a.2.fresh a.1 true)
    | .eq => check s a.1 a.2
    | .gt => check s a.2.dim (a.2.fresh a.1 false)

end Uniform

/-- **The uniform order** of two terms, or `none` if they are not comparable. -/
def CTerm.cmpUniform (r s : CTerm) : Option Ordering :=
  let f := Uniform.possible r.toFracList s.toFracList
  match f .lt, f .eq, f .gt with
  | true, false, false => some .lt
  | false, true, false => some .eq
  | false, false, true => some .gt
  | _, _, _ => none

end Arborescent
