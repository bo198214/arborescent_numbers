module

public import ArborescentNumbers.Algorithm.Word
public import Mathlib.Computability.PartrecCode

/-!
# Computable functions on terms

`ComputablePred p` of Mathlib says that there is an algorithm that decides `p`.  In contrast to this,
`Decidable (p a)` can be proved for every `p` with the axiom of choice.  To speak of algorithms on terms, the terms are
numbered: `CTerm.equivNat` is a bijection between the terms and the natural numbers.

`computable₂_of_step` is the tool to prove that a function that is defined by recursion on terms is
computable, also if the other arguments change in the recursion.
-/

@[expose] public section

namespace Arborescent

open Nat.Partrec (Code)

/-- A function `h` on `ℕ × P` is computable if `h (m + 1) p` is computed from two values of `h` at places
`l m, r m ≤ m`.  The parameter `p` may change in the recursion. -/
theorem computable₂_of_step {P σ : Type*} [Primcodable P] [Primcodable σ] {h : ℕ → P → σ} {z : P → σ}
    {l r : ℕ → ℕ} {a b : ℕ × P → P} {c : (ℕ × P) × σ × σ → σ}
    (hz : Computable z) (hl : Computable l) (hr : Computable r) (ha : Computable a) (hb : Computable b)
    (hc : Computable c) (hlm : ∀ m, l m ≤ m) (hrm : ∀ m, r m ≤ m) (h0 : ∀ p, h 0 p = z p)
    (hs : ∀ m p, h (m + 1) p = c ((m, p), h (l m) (a (m, p)), h (r m) (b (m, p)))) :
    Computable₂ h := by
  -- one call of the program `e` with the arguments `n`, `p`
  let call : Code → ℕ × P → Part σ := fun e q =>
    (e.eval (Encodable.encode q)).bind fun y => (Encodable.decode (α := σ) y : Part σ)
  have hcall : Partrec₂ call :=
    Partrec.bind (Code.eval_part.comp Computable.fst (Computable.encode.comp Computable.snd))
      ((Computable.decode.comp Computable.snd).ofOption).to₂
  -- the body of the recursion
  let step : Code × (ℕ × P) → ℕ → Part σ := fun x m =>
    (call x.1 (l m, a (m, x.2.2))).bind fun u =>
      (call x.1 (r m, b (m, x.2.2))).bind fun v => Part.some (c ((m, x.2.2), u, v))
  have hmp : Computable fun y : (Code × (ℕ × P)) × ℕ => (y.2, y.1.2.2) :=
    Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hcode : Computable fun y : (Code × (ℕ × P)) × ℕ => y.1.1 := Computable.fst.comp Computable.fst
  have hstep : Partrec₂ step := by
    refine Partrec.bind (hcall.comp hcode ((hl.comp Computable.snd).pair (ha.comp hmp))) ?_
    refine Partrec.bind (hcall.comp (hcode.comp Computable.fst)
      (((hr.comp Computable.snd).pair (hb.comp hmp)).comp Computable.fst)) ?_
    exact (hc.comp ((hmp.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd))).partrec
  let body : Code → ℕ →. ℕ := fun e y =>
    (Encodable.decode (α := ℕ × P) y : Part (ℕ × P)).bind fun q =>
      (Nat.casesOn (motive := fun _ => Part σ) q.1 (Part.some (z q.2)) (step (e, q))).map
        Encodable.encode
  have hbody : Partrec₂ body := by
    refine Partrec.bind (Computable.decode.comp Computable.snd).ofOption ?_
    refine Partrec.map ?_ (Computable.encode.comp Computable.snd).to₂
    have h1 : Partrec fun x : Code × (ℕ × P) =>
        (Nat.casesOn (motive := fun _ => Part σ) x.2.1 (Part.some (z x.2.2)) (step x) : Part σ) :=
      Partrec.nat_casesOn_right (Computable.fst.comp Computable.snd)
        (hz.comp (Computable.snd.comp Computable.snd)) hstep
    exact h1.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
  obtain ⟨e, he⟩ := Code.fixed_point₂ hbody
  have key : ∀ n p, call e (n, p) = Part.some (h n p) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p
      cases n with
      | zero => simp [call, he, body, h0]
      | succ m =>
        have h1 := ih (l m) (Nat.lt_succ_of_le (hlm m)) (a (m, p))
        have h2 := ih (r m) (Nat.lt_succ_of_le (hrm m)) (b (m, p))
        have h3 : step (e, (m + 1, p)) m = Part.some (h (m + 1) p) := by
          simp only [step, h1, h2, Part.bind_some, hs]
        have h4 : call e (m + 1, p) = step (e, (m + 1, p)) m := by
          rw [h3]
          simp [call, he, body, h3]
        rw [h4, h3]
  exact (hcall.comp (Computable.const e) Computable.id).of_eq fun q => key q.1 q.2

namespace CTerm

/-- The number of a term. -/
def toNat : CTerm → ℕ
  | one => 0
  | add r s => 3 * Nat.pair (toNat r) (toNat s) + 1
  | mul r s => 3 * Nat.pair (toNat r) (toNat s) + 2
  | inv r => 3 * toNat r + 3

/-- The number of the left operand of the term with the number `m + 1`. -/
def left (m : ℕ) : ℕ := if m % 3 = 2 then m / 3 else (m / 3).unpair.1

/-- The number of the right operand of the term with the number `m + 1`. -/
def right (m : ℕ) : ℕ := if m % 3 = 2 then m / 3 else (m / 3).unpair.2

theorem left_le (m : ℕ) : left m ≤ m := by
  unfold left
  split_ifs
  · exact Nat.div_le_self _ _
  · exact (Nat.unpair_left_le _).trans (Nat.div_le_self _ _)

theorem right_le (m : ℕ) : right m ≤ m := by
  unfold right
  split_ifs
  · exact Nat.div_le_self _ _
  · exact (Nat.unpair_right_le _).trans (Nat.div_le_self _ _)

theorem computable_left : Computable left :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 3)) (.const 2))
    (Primrec.nat_div.comp .id (.const 3))
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div.comp .id (.const 3))))).to_comp

theorem computable_right : Computable right :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 3)) (.const 2))
    (Primrec.nat_div.comp .id (.const 3))
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div.comp .id (.const 3))))).to_comp

/-- The term with a given number. -/
def ofNat : ℕ → CTerm
  | 0 => one
  | m + 1 =>
    if m % 3 = 0 then add (ofNat (left m)) (ofNat (right m))
    else if m % 3 = 1 then mul (ofNat (left m)) (ofNat (right m))
    else inv (ofNat (left m))
termination_by n => n
decreasing_by
  all_goals first
    | exact Nat.lt_succ_of_le (left_le m)
    | exact Nat.lt_succ_of_le (right_le m)

theorem ofNat_toNat (t : CTerm) : ofNat (toNat t) = t := by
  induction t with
  | one => simp [toNat, ofNat]
  | add r s hr hs =>
    have h1 : 3 * Nat.pair (toNat r) (toNat s) / 3 = Nat.pair (toNat r) (toNat s) := by omega
    simp [toNat, ofNat, left, right, h1, hr, hs]
  | mul r s hr hs =>
    have h1 : (3 * Nat.pair (toNat r) (toNat s) + 1) / 3 = Nat.pair (toNat r) (toNat s) := by omega
    have h2 : (3 * Nat.pair (toNat r) (toNat s) + 1) % 3 = 1 := by omega
    simp [toNat, ofNat, left, right, h1, h2, hr, hs]
  | inv r hr =>
    have h1 : (3 * toNat r + 2) / 3 = toNat r := by omega
    have h2 : (3 * toNat r + 2) % 3 = 2 := by omega
    simp [toNat, ofNat, left, h1, h2, hr]

theorem toNat_ofNat (n : ℕ) : toNat (ofNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [toNat, ofNat]
    | succ m =>
      have h1 := ih _ (Nat.lt_succ_of_le (left_le m))
      have h2 := ih _ (Nat.lt_succ_of_le (right_le m))
      rw [ofNat]
      split_ifs with h h'
      · rw [toNat, h1, h2, left, right, ite_eq_right (by omega), ite_eq_right (by omega), Nat.pair_unpair]
        omega
      · rw [toNat, h1, h2, left, right, ite_eq_right (by omega), ite_eq_right (by omega), Nat.pair_unpair]
        omega
      · rw [toNat, h1, left, ite_eq_left (by omega)]
        omega

/-- The numbering of the terms is a bijection. -/
def equivNat : CTerm ≃ ℕ := ⟨toNat, ofNat, ofNat_toNat, toNat_ofNat⟩

/-- Computability of functions on terms refers to the numbering `equivNat`. -/
instance : Primcodable CTerm := Primcodable.ofEquiv ℕ equivNat

theorem computable_toNat : Computable toNat :=
  (Primrec.of_equiv (e := equivNat)).to_comp

end CTerm

end Arborescent
