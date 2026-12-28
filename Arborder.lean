module

import ArborescentNumbers.Algorithm.Word
import ArborescentNumbers.Algorithm.TreeFraction
import ArborescentNumbers.Algorithm.Uniform

/-!
# The program `arborder`

    lake exe arborder '1+2' '2+1'          compares two fractional trees at 1 and at infinity
    lake exe arborder '[1]~*(1+2)'         cancels: prints the reduced tree fraction
    lake exe arborder -u '1+2' '2+1'       compares two fractional trees in the uniform order
    lake exe arborder -d '1+(2+1)' '2+2'   are two division binary trees equal?
    lake exe arborder -d '(1+2)*2~'        prints the cancelled word of a division binary tree
    lake exe arborder < file.txt           the same for the lines `f ; g` and `f` of a file
    lake exe arborder -u < file.txt        (with `-u` for the uniform order, `-d` for division binary trees)

Syntax: `1`, `2` (which is `1 + 1`), `f + g`, `f * g`, the inverse `f~`, the bracket
`[f, g] = f + (g + 1)`, and parentheses.  `+` is not associative, so `f + g + h` is refused.

The order at infinity is only computed for trees without inverses; for other trees, unless they are
equal, the program says that it does not compare them.  The uniform order is a partial order; `<>` means
that the trees are not comparable.

With `-d` the terms are division binary trees, i.e. elements of the initial coppice, in which `+` is not
left-commutative.  Two of them are equal if and only if their cancelled words are equal.  A cancelled word is printed as
a product `[x]*[y]~*…` of the letters `[x] = x + 1` and `[x]~`, where `x` is again such a word.

The reduced tree fraction, the cancelled word and every answer for the equality, for the order at 1, for the order at infinity
and for the uniform order are proved to be correct (`CTerm.toFracList_spec`, `Word.isOne_iff`,
`Word.compareAtOne?_spec`, `AddTree.cmpAtInfty_spec`, `CTerm.cmpUniform_spec`, `CTerm.drel_iff`); this does not
cover the parser and the output in this file.  The order at 1 is decidable (`Word.cmpAtOne_spec`), but this program stops after
1024 coefficients.
-/

open Arborescent

/-- A parser for terms with explicit remaining input. -/
abbrev P := StateT (List Char) (Except String)

partial def P.skip : P Unit := do
  if let ' ' :: cs ← get then set cs; skip

def P.peek : P (Option Char) := do P.skip; return (← get).head?

def P.eat (c : Char) : P Unit := do
  if (← P.peek) == some c then modify List.tail else throw s!"expected '{c}' at '{String.ofList (← get)}'"

mutual
partial def P.sum : P CTerm := do
  let x ← P.prod
  if (← P.peek) == some '+' then
    P.eat '+'
    let y ← P.prod
    if (← P.peek) == some '+' then throw "+ is not associative, please use parentheses"
    return .add x y
  return x

partial def P.prod : P CTerm := do
  let mut x ← P.factor
  while (← P.peek) == some '*' do
    P.eat '*'
    x := .mul x (← P.factor)
  return x

partial def P.factor : P CTerm := do
  let mut x ← P.atom
  repeat
    match ← P.peek with
    | some '~' => P.eat '~'; x := .inv x
    | some '[' => x := .mul x (← P.atom)
    | _ => break
  return x

partial def P.atom : P CTerm := do
  match ← P.peek with
  | some '1' => P.eat '1'; return .one
  | some '2' => P.eat '2'; return .add .one .one
  | some '(' => P.eat '('; let x ← P.sum; P.eat ')'; return x
  | some '[' =>
    P.eat '['
    let mut xs := [← P.sum]
    while (← P.peek) == some ',' do
      P.eat ','
      xs := (← P.sum) :: xs
    P.eat ']'
    return xs.foldl (fun r x => .add x r) .one
  | _ => throw s!"unexpected input at '{String.ofList (← get)}'"
end

def parse (s : String) : Except String CTerm := do
  let (t, rest) ← P.sum.run s.toList
  let rest := rest.dropWhile (· == ' ')
  if rest.isEmpty then return t else throw s!"unexpected input at '{String.ofList rest}'"

/-- Print a tree fraction as `[a, …]~[b, …]`, with sorted entries. -/
def showFrac (r : FracList) : String := join (go r)
where
  join (t : List String × List String) : String :=
    if t.1.isEmpty && t.2.isEmpty then "1" else list "~" t.1 ++ list "" t.2
  list (e : String) (l : List String) : String :=
    if l.isEmpty then "" else "[" ++ ",".intercalate
      (l.mergeSort fun a b => a.length < b.length || (a.length == b.length && a ≤ b)) ++ "]" ++ e
  go : FracList → List String × List String
    | .nil => ([], [])
    | .cons s x r =>
      let u := go r
      if s then (u.1, join (go x) :: u.2) else (join (go x) :: u.1, u.2)

/-- Print a word as a product of letters `[x]` and `[x]~`. -/
def showWord (w : Word) : String := join (go w)
where
  join (l : List String) : String := if l.isEmpty then "1" else "*".intercalate l
  go : Word → List String
    | .nil => []
    | .cons s x w => ("[" ++ join (go x) ++ "]" ++ (if s then "" else "~")) :: go w

/-- Equality of division binary trees. -/
def showDivision (f g : CTerm) : String := if f.toWord.red = g.toWord.red then "=" else "!="

def showOrder : Option Ordering → String
  | some .lt => "<"
  | some .eq => "="
  | some .gt => ">"
  | none => "-"

/-- The order at 1, and the order at infinity if the trees are equal or have no inverses. -/
def orders (f g : CTerm) : Option Ordering × Option Ordering :=
  let one := f.toWord.red.compareAtOne? 10 g.toWord.red
  (one,
    if one == some .eq then some .eq
    else match f.toAddTree?, g.toAddTree? with
      | some a, some b => some (a.cmpAtInfty b)
      | _, _ => none)

/-- The uniform order. -/
def showUniform (f g : CTerm) : String :=
  match f.cmpUniform g with
  | none => "<>"
  | r => showOrder r

def report (place f g reason : String) : Option Ordering → IO Unit
  | none => IO.println s!"at {place} not compared: {reason}"
  | r => IO.println s!"at {place} {f} {showOrder r} {g}"

public def main (args : List String) : IO UInt32 := do
  let uniform := args.head? == some "-u"
  let division := args.head? == some "-d"
  let normal (x : CTerm) := if division then showWord x.toWord.red else showFrac x.toFracList
  match if uniform || division then args.tail else args with
  | [f, g] =>
    match parse f, parse g with
    | .ok x, .ok y =>
      if uniform then
        IO.println s!"{f} {showUniform x y} {g}"
        return 0
      if division then
        IO.println s!"{f} {showDivision x y} {g}"
        return 0
      let (a, b) := orders x y
      report "1:       " f g "the first 1024 coefficients are equal" a
      report "infinity:" f g "only trees without inverses are compared" b
      return 0
    | .error e, _ | _, .error e => IO.eprintln e; return 1
  | [f] =>
    match parse f with
    | .ok x => IO.println (normal x); return 0
    | .error e => IO.eprintln e; return 1
  | [] =>
    let stdin ← IO.getStdin
    let mut line ← stdin.getLine
    while line != "" do
      match (line.trimAscii.toString.splitOn ";") with
      | [f, g] =>
        match parse f, parse g with
        | .ok x, .ok y =>
          let t0 ← IO.monoMsNow
          let result := if uniform then showUniform x y else if division then showDivision x y else
            let (a, b) := orders x y
            s!"{showOrder a} ; {showOrder b}"
          IO.println s!"{f.trimAscii} ; {g.trimAscii} ; {result} ; {(← IO.monoMsNow) - t0} ms"
          (← IO.getStdout).flush
        | .error e, _ | _, .error e => IO.eprintln e; return 1
      | [f] =>
        unless f.isEmpty do
          match parse f with
          | .ok x => IO.println s!"{f} ; {normal x}"; (← IO.getStdout).flush
          | .error e => IO.eprintln e; return 1
      | _ => pure ()
      line ← stdin.getLine
    return 0
  | _ => IO.eprintln "usage: arborder [-u|-d] f g   or   arborder [-d] f   or   arborder [-u|-d] < file.txt"; return 1
