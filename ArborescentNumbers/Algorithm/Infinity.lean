module

public import ArborescentNumbers.Algorithm.Word
public import Std.Data.HashMap.Basic

/-!
# The program that compares fractional trees at infinity

`Cert.check` checks certificates of the proof system that is explained in `CertAtInfinity.lean`.
`Word.compareAtInfty? k a b` searches a certificate with a depth of at most `k` and returns its answer only
after `Cert.check` has accepted the certificate.  So every answer is correct
(`Word.compareAtInfty?_spec`).  The result `none` means that no certificate was found; it is not known
whether every pair has a certificate.

The search itself needs no proof.  It works with the reduced tree fractions `[A]∼[B]` of the thesis
(Section 5.3.1), which are stored in a table, so that equal trees have equal numbers.
-/

@[expose] public section

namespace Arborescent

namespace Word

/-- The elements of the positive letters, compare `Word.pos`. -/
def posW : Word → List Word
  | nil => []
  | cons true x w => rapp x w :: posW w
  | cons false _ w => posW w

/-- The elements of the negative letters, compare `Word.neg`. -/
def negW : Word → List Word
  | nil => []
  | cons true _ w => negW w
  | cons false x w => rapp x (cons false x w) :: negW w

end Word

open Word

/-- The difference whose value is `ln (lw b y / lw a y)`. -/
def quot (a b : Word) : List Word × List Word := (posW b ++ negW a, negW b ++ posW a)

/-- The kinds of statements about `u = ∑ P - ∑ N`. -/
inductive Mode : Type
  /-- `u` tends to `∞`. -/
  | inf : Mode
  /-- `u ≥ 0` for large `y`; with an additional element `p`: `u ≥ -δ p` for each `δ > 0`. -/
  | nonneg (d : Option Word) : Mode

/-- Substitution in the assumptions. -/
def substG (t : Word) (G : List (List Word × List Word)) : List (List Word × List Word) :=
  G.map fun g => (g.1.map (rapp · t), g.2.map (rapp · t))

/-- Certificates.  The numbers are positions in the lists. -/
inductive Cert : Type
  /-- The element `P[j]` dominates. -/
  | dom (j : Nat) (c : Cert) : Cert
  /-- Add the assumption with the number `i`. -/
  | ctx (i : Nat) (c : Cert) : Cert
  /-- Assume that the difference is bounded above. -/
  | assume (c : Cert) : Cert
  /-- A difference that tends to `∞` is not negative. -/
  | ofInf (c : Cert) : Cert
  /-- No element of `N` is left. -/
  | done : Cert
  /-- The first element of `N` is equal to `P[j]`. -/
  | same (j : Nat) (c : Cert) : Cert
  /-- The first element `n` of `N` is at most `p = P[j]`, because `a = l n t` is at most `b = l p t`. -/
  | le (j : Nat) (l t a b : Word) (c c' : Cert) : Cert
  /-- The first element `n` of `N` is negligible in comparison with the dominating element `p`, because
  the quotient of `b = p t` and `a = n t` tends to `∞`. -/
  | negl (t a b : Word) (c c' : Cert) : Cert
deriving Repr

/-- The checker. -/
def Cert.check : Cert → List (List Word × List Word) → Mode → List Word → List Word → Bool
  | .dom j c, G, .inf, P, N =>
    match P[j]? with
    | some p => c.check G (.nonneg (some p)) (P.eraseIdx j) N
    | none => false
  | .ctx i c, G, .inf, P, N =>
    match G[i]? with
    | some g => c.check G .inf (g.1 ++ P) (g.2 ++ N)
    | none => false
  | .assume c, G, .inf, P, N => c.check ((P, N) :: G) .inf P N
  | .ofInf c, G, .nonneg none, P, N => c.check G .inf P N
  | .done, _, .nonneg _, _, [] => true
  | .same j c, G, .nonneg d, P, n :: N =>
    match P[j]? with
    | some p => eqW p n && c.check G (.nonneg d) (P.eraseIdx j) N
    | none => false
  | .le j l t a b c c', G, .nonneg d, P, n :: N =>
    match P[j]? with
    | some p =>
      eqW a (rapp l (rapp n t)) && eqW b (rapp l (rapp p t)) &&
        c.check (substG t G) (.nonneg none) (quot a b).1 (quot a b).2 &&
        c'.check G (.nonneg d) (P.eraseIdx j) N
    | none => false
  | .negl t a b c c', G, .nonneg (some p), P, n :: N =>
    eqW a (rapp n t) && eqW b (rapp p t) &&
      c.check (substG t G) .inf (quot a b).1 (quot a b).2 && c'.check G (.nonneg (some p)) P N
  | _, _, _, _, _ => false

namespace Search

open Word

/-- The difference of multisets. -/
def minus (xs ys : List Nat) : List Nat := ys.foldl List.erase xs

/-- The intersection of multisets. -/
def common (xs ys : List Nat) : List Nat := minus xs (minus xs ys)

/-- A reduced fraction `[den]∼[num]`; the lists contain numbers of smaller trees. -/
structure Node where
  den : List Nat
  num : List Nat
  /-- The complexity. -/
  n : Nat
deriving Inhabited

/-- A goal: the kind, `P`, `N` and the assumptions. -/
abbrev Goal := Option Nat × List Nat × List Nat × List (List Nat × List Nat)

/-- The tables of the search. -/
structure St where
  nodes : Array Node := #[⟨[], [], 1⟩]
  pool : Std.HashMap (List Nat × List Nat) Nat := (∅ : Std.HashMap _ _).insert ([], []) 0
  products : Std.HashMap (Nat × Nat) Nat := ∅
  /-- The conjugates of quotients. -/
  quotients : Std.HashMap (Nat × Nat) (Nat × Nat) := ∅
  /-- The certificates or failures for goals, with the depth of the search. -/
  proofs : Std.HashMap Goal (Nat × Option Cert) := ∅
  /-- The same for `n ≤ p`; the data are `l`, `t`, `a`, `b` and the certificate, see `Cert.le`. -/
  proofsLe : Std.HashMap (Nat × Nat) (Nat × Option (Word × Word × Word × Word × Cert)) := ∅
  /-- The same for `n` negligible in comparison with `p`; the data are `t`, `a`, `b` and the certificate. -/
  proofsNegl : Std.HashMap (Nat × Nat × List (List Nat × List Nat))
    (Nat × Option (Word × Word × Word × Cert)) := ∅

abbrev M := StateM St

/-- The word of a bracket. -/
def bracketWord : List Word → Word
  | [] => .nil
  | a :: as => let w := bracketWord as; rcons true (rapp a (inv w)) w

def node (i : Nat) : M Node := return (← get).nodes[i]!

/-- The number of the fraction `[den]∼[num]`. -/
def mk (den num : List Nat) : M Nat := do
  let den := den.mergeSort
  let num := num.mergeSort
  let st ← get
  match st.pool[(den, num)]? with
  | some i => return i
  | none =>
    let i := st.nodes.size
    let n := 1 + ((den ++ num).map fun i => (st.nodes[i]!).n).sum
    set { st with nodes := st.nodes.push ⟨den, num, n⟩, pool := st.pool.insert (den, num) i }
    return i

/-- A word for the fraction with the number `i`; the first argument bounds the recursion. -/
def wordT : Nat → Nat → M Word
  | 0, _ => return .nil
  | k + 1, i => do
    let t ← node i
    return rapp (inv (bracketWord (← t.den.mapM (wordT k)))) (bracketWord (← t.num.mapM (wordT k)))

def word (i : Nat) : M Word := do wordT (← node i).n i

def invT (i : Nat) : M Nat := do
  let t ← node i
  mk t.num t.den

/-- The reducing multiplication (Definition 35 and Proposition 78 of the thesis). -/
def mulT : Nat → Nat → Nat → M Nat
  | 0, _, _ => return 0
  | k + 1, r, s => do
    if r == 0 then return s
    if s == 0 then return r
    if let some i := (← get).products[(r, s)]? then return i
    let a ← node r
    let b ← node s
    let h := common a.num b.den
    let ri ← invT r
    let num ← (minus a.num h).mapM fun x => mulT k x s
    let den ← (minus b.den h).mapM fun x => mulT k x ri
    let mut pairs : List (Nat × Nat × Nat) := []
    for x in a.den.eraseDups do
      let xi ← invT x
      for y in b.num.eraseDups do
        pairs := (← mulT k xi y, x, y) :: pairs
    let mut res := none
    for v in (pairs.map (·.1)).eraseDups do
      let ps := pairs.filter (·.1 == v)
      let dx := ps.flatMap fun (_, x, y) => List.replicate (min (a.den.count x) (b.num.count y)) x
      let dy := ps.flatMap fun (_, x, y) => List.replicate (min (a.den.count x) (b.num.count y)) y
      let t ← node v
      if t.den == (den ++ minus a.den dx).mergeSort && t.num == (num ++ minus b.num dy).mergeSort then
        res := some v
    let i ← match res with
      | some v => pure v
      | none => mk (den ++ a.den) (num ++ b.num)
    modify fun st => { st with products := st.products.insert (r, s) i }
    return i

/-- A bound for the depth of the multiplication. -/
def mulDepth : Nat := 10000

def mul (r s : Nat) : M Nat := mulT mulDepth r s

/-- The number of the value of a word. -/
def ofWord : Word → M Nat
  | .nil => return 0
  | .cons s x w => do
    let i ← ofWord x
    let j ← ofWord w
    let l ← if s then mk [] [i] else mk [i] []
    mul l j

/-- `(k∼ h k, k)` with small complexity. -/
def conjugate : Nat → Nat → Nat → M (Nat × Nat)
  | 0, h, k => return (h, k)
  | d + 1, h, k => do
    let t ← node h
    let mut cands := t.num ++ t.den
    cands := (← mk [] t.num) :: (← mk [] t.den) :: cands
    let mut best := (h, k)
    let mut n := t.n
    for c in cands.eraseDups do
      let ci ← invT c
      for (e, ei) in [(c, ci), (ci, c)] do
        let x ← mul (← mul ei h) e
        let m := (← node x).n
        if m < n then
          best := (x, ← mul k e)
          n := m
    if best.1 == h then return best else conjugate d best.1 best.2

/-- A conjugate `c∼ (n∼ p) c` of small complexity, and the element `c`. -/
def quotient (n p : Nat) : M (Nat × Nat) := do
  if let some r := (← get).quotients[(n, p)]? then return r
  let ni ← invT n
  let (h1, k1) ← conjugate 20 (← mul ni p) 0
  let (h2, k2) ← conjugate 20 (← mul p ni) ni
  let r := if (← node h1).n ≤ (← node h2).n then (h1, k1) else (h2, k2)
  modify fun st => { st with quotients := st.quotients.insert (n, p) r }
  return r

/-- The numbers of the elements of `quot a b`. -/
def quotT (a b : Word) : M (List Nat × List Nat) := do
  let q := quot a b
  return (← q.1.mapM ofWord, ← q.2.mapM ofWord)

/-- The first success in a list. -/
def firstM {α β : Type} (f : α → M (Option β)) : List α → M (Option β)
  | [] => return none
  | a :: as => do
    match ← f a with
    | some b => return some b
    | none => firstM f as

/-- One step of the search for a matching of numbers `a` with numbers `i`: find a place for `a` and move
other numbers if necessary.  The state consists of the visited places and the pairs `(i, a)`. -/
def augment (edges : Nat → List Nat) :
    Nat → Nat → List Nat × List (Nat × Nat) → Bool × List Nat × List (Nat × Nat)
  | 0, _, st => (false, st)
  | k + 1, a, st =>
    (edges a).foldl (fun (ok, vis, m) i =>
      if ok || vis.contains i then (ok, vis, m)
      else match m.find? (·.1 == i) with
        | none => (true, i :: vis, (i, a) :: m)
        | some (_, a') =>
          let (ok', vis', m') := augment edges k a' (i :: vis, m)
          if ok' then (true, vis', (i, a) :: m'.filter (·.1 != i)) else (false, vis', m)) (false, st)

/-- How an element of `N` is treated: the number of the element of `P`, if there is one, and the step of the
certificate. -/
abbrev Step := Option Nat × (Nat → Cert → Cert)

/-- The certificate for a list of steps; `cur` contains the numbers of the remaining elements of `P`. -/
def ofSteps : List Step → List Nat → Cert
  | [], _ => .done
  | (none, f) :: l, cur => f 0 (ofSteps l cur)
  | (some i, f) :: l, cur => f (cur.idxOf i) (ofSteps l (cur.erase i))

/-- Compare the elements of `N` with those of `P` and with the dominating element.  The functions `le` and
`negl` search for the comparisons. -/
def matchAll (le : Nat → Nat → M (Option (Nat → Cert → Cert))) (negl : Nat → M (Option (Cert → Cert)))
    (P N : List Nat) : M (Option Cert) := do
  let mut free := List.range P.length
  let mut steps : Array (Option Step) := #[]
  for n in N do
    match free.find? (fun i => P[i]! == n) with
    | some i =>
      steps := steps.push (some (some i, .same))
      free := free.erase i
    | none => steps := steps.push none
  let mut open_ : List Nat := []
  for a in List.range N.length do
    if (steps[a]!).isNone then
      match ← negl N[a]! with
      | some f => steps := steps.set! a (some (none, fun _ c => f c))
      | none => open_ := a :: open_
  if open_.length > free.length then return none
  let mut edges : List (Nat × List (Nat × (Nat → Cert → Cert))) := []
  for a in open_ do
    let mut es := []
    for i in free do
      if let some f := ← le N[a]! P[i]! then es := (i, f) :: es
    if es.isEmpty then return none
    edges := (a, es) :: edges
  let edge := fun a => ((edges.lookup a).getD []).map (·.1)
  let mut m : List (Nat × Nat) := []
  for a in open_ do
    let (ok, _, m') := augment edge (N.length + 1) a ([], m)
    if !ok then return none
    m := m'
  for (i, a) in m do
    if let some f := ((edges.lookup a).getD []).lookup i then
      steps := steps.set! a (some (some i, f))
  return some (ofSteps (steps.toList.filterMap id) (List.range P.length))

/-- Larger trees are not examined. -/
def maxSize : Nat := 60

/-- Search a certificate.  The kind `none` is `Mode.inf`, and `some 0` is `Mode.nonneg none`. -/
def prove : Nat → Goal → M (Option Cert)
  | 0, _ => return none
  | k + 1, (kind, P, N, G) => do
    let key : Goal := (kind, P, N, G)
    if let some (k', r) := (← get).proofs[key]? then
      if r.isSome || k + 1 ≤ k' then return r
    -- `n ≤ p`
    let le := fun (n p : Nat) => do
      let found := fun (l, t, a, b, c) => some fun j rest => Cert.le j l t a b c rest
      if let some (k', r) := (← get).proofsLe[(n, p)]? then
        if r.isSome || k ≤ k' then return r.bind found
      let (h, c) ← quotient n p
      let t ← node h
      if t.n + (← node c).n > maxSize then return none
      let a ← word (← mk [] t.den)
      let b ← word (← mk [] t.num)
      let q ← quotT a b
      let r ← match ← prove k (some 0, q.1, q.2, []) with
        | none => pure none
        | some r => do
          let cw ← word c
          pure (some (rapp a (rapp (inv cw) (inv (← word n))), cw, a, b, r))
      modify fun st => { st with proofsLe := st.proofsLe.insert (n, p) (k, r) }
      return r.bind found
    -- `n` is negligible in comparison with `p`
    let negl := fun (G : List (List Nat × List Nat)) (p n : Nat) => do
      match k with
      | 0 => return none
      | k + 1 =>
        let found := fun (t, a, b, c) => some fun rest => Cert.negl t a b c rest
        if let some (k', r) := (← get).proofsNegl[(n, p, G)]? then
          if r.isSome || k ≤ k' then return r.bind found
        let ni ← invT n
        let s ← mul p ni
        let t ← node s
        let x1 ← mk [] t.den
        let x2 ← mk [] t.num
        let r ← if t.n > 40 then pure none else firstM (fun x => do
          let y ← mul s x
          let c ← mul ni x
          if (← node y).n + (← node c).n > maxSize then return none
          let a ← word x
          let b ← word y
          let q ← quotT a b
          let G' ← G.mapM fun g => do
            return (← g.1.mapM (mul · c), ← g.2.mapM (mul · c))
          match ← prove k (none, q.1, q.2, G') with
          | none => return none
          | some r => return some (← word c, a, b, r)) [0, x1, ← invT s, ← invT x2, x2]
        modify fun st => { st with proofsNegl := st.proofsNegl.insert (n, p, G) (k, r) }
        return r.bind found
    -- `∑ P - ∑ N` tends to `∞`, because one element dominates
    let dom := fun (P N : List Nat) (G : List (List Nat × List Nat)) => do
      let P' := minus P N
      firstM (fun j => do
        let p := P[j]!
        if P.idxOf p != j || !P'.contains p then return none
        return (← matchAll le (negl G p) (P.eraseIdx j) N).map (.dom j)) (List.range P.length)
    let inf := do
      if let some c := ← dom P N G then return some c
      if let some c := ← firstM (fun i => do
        let g := G[i]!
        return (← dom (g.1 ++ P) (g.2 ++ N) G).map (.ctx i)) (List.range G.length) then return some c
      if G.isEmpty then
        return (← dom (P ++ P) (N ++ N) [(P, N)]).map fun c => .assume (.ctx 0 c)
      return none
    let r ← match kind with
      | none => inf
      | some _ => do
        match ← matchAll le (fun _ => return none) P N with
        | some c => pure (some c)
        | none => pure ((← inf).map .ofInf)
    modify fun st => { st with proofs := st.proofs.insert key (k + 1, r) }
    return r

/-- Search a certificate for `a ≤ b` or for `b ≤ a` with a depth of at most `k`. -/
def search (k : Nat) (a b : Word) : Option (Bool × Cert) :=
  let run : M (Option (Bool × Cert)) := do
    let i ← ofWord a
    let j ← ofWord b
    firstM (fun d => do
      if let some c := ← prove d (some 0, [j], [i], []) then return some (true, c)
      if let some c := ← prove d (some 0, [i], [j], []) then return some (false, c)
      return none) (List.range (k + 1))
  (run.run {}).1

end Search

/-- Compare two words at infinity.  The result `none` means that no certificate was found. -/
def Word.compareAtInfty? (k : Nat) (a b : Word) : Option Ordering :=
  if isOne (rapp (inv a) b) then some .eq
  else match Search.search k a b with
    | some (true, c) => if c.check [] (.nonneg none) [b] [a] then some .lt else none
    | some (false, c) => if c.check [] (.nonneg none) [a] [b] then some .gt else none
    | none => none

end Arborescent
