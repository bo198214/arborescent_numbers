module

public import ArborescentNumbers.Difference
public import ArborescentNumbers.MainTheorem
public import ArborescentNumbers.OrderAtOne
public import ArborescentNumbers.SlopeSeries

/-!
# Division binary trees are functions

Definition 23 of the thesis: the **division binary trees** `B°` are the *initial* coppice, without
left-commutativity.  The fractional trees `F` are isomorphic to the functions on `ℝ_{>1}` that are generated from
`id` by the addition `y ^ x`, the composition and the inversion (`conjecture16`).  We show that `B°` belongs in the
same way to the addition

  `x ⊕ y = y ^ (y ^ x)` on `ℝ_{>1}`.

`DivTree.toFun` is the function of a division binary tree; it respects the operations.  Different trees have
different functions (`DivTree.toFun_injective`), and the functions are exactly those that are generated from `id`
(`DivTree.exists_toFun_iff`).

**Idea.**  In terms of the old addition `+` of functions, the new addition is `a ⊕ b = (a + b) + b`.  Let `F'` be `F`
with the same multiplication and this new addition (`Twice FracTree`).  By Conjecture 16 it is enough that the
homomorphism `B° → F'` is injective (`DivTree.lift_twice_injective`).  Note that the homomorphism from `B°` to `F`
with the *old* addition is not injective, because `F` is left-commutative.

**Proof.**  Write `[x] = x + 1`.  Then `x ⊕ 1 = [[x]]`.  Let `H` be the image of `B°` in `F'`.

1. In `ℚ₊` the operation `x ↦ x ⊕ 1` becomes `x ↦ x + 2`.  So the elements of `H` have sizes `odd / odd`, and the
   elements `[x] p` with `x, p ∈ H` have sizes `even / odd` and do not belong to `H`.
2. If `[x] = [y] c` with `x, y, c ∈ H`, then `c = 1` and `x = y` (`Word.eq_one_of_bracket`): brackets in `F` determine
   the multiset, by 1. the element `x` can only be equal to `y c`, and `F` is cancellative.
3. Let `w` be a word in the letters `[[x]]` and `[[x]]∼` with the value `1` in `F`.  As in `Loop.lean`, brackets give a
   matching of the negative with the positive letters.  By 2. two matched letters have the same content, and the part of
   the word between them has the value `1`.  By induction on the size these are identities in `B°`, so the
   two letters cancel (`Word.evc_eq_one`).

As a consequence, the linear coppice order of `F` can be pulled back to `B°`, which solves **Problem 12** of the thesis
(`problem12`).
-/

@[expose] public section

namespace Arborescent

/-! ### The initial coppice `B°` -/

/-- The smallest congruence with the equations of a coppice (no left-commutativity). -/
inductive CTerm.DRel : CTerm → CTerm → Prop
  | right_distrib (r s t) : DRel (mul (add r s) t) (add (mul r t) (mul s t))
  | mul_assoc (r s t) : DRel (mul (mul r s) t) (mul r (mul s t))
  | one_mul (r) : DRel (mul one r) r
  | inv_mul (r) : DRel (mul (inv r) r) one
  | refl (r) : DRel r r
  | symm {r s} : DRel r s → DRel s r
  | trans {r s t} : DRel r s → DRel s t → DRel r t
  | add {r r' s s'} : DRel r r' → DRel s s' → DRel (add r s) (add r' s')
  | mul {r r' s s'} : DRel r r' → DRel s s' → DRel (mul r s) (mul r' s')
  | inv {r r'} : DRel r r' → DRel (inv r) (inv r')

theorem CTerm.DRel.eval_eq (X : Type*) [Coppice X] {r s : CTerm} (h : DRel r s) :
    eval X r = eval X s := by
  induction h with
  | right_distrib r s t => exact Coppice.right_distrib _ _ _
  | mul_assoc r s t => exact _root_.mul_assoc _ _ _
  | one_mul r => exact _root_.one_mul _
  | inv_mul r => exact inv_mul_cancel _
  | refl r => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ => simp only [eval, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [eval, ih₁, ih₂]
  | inv _ ih => simp only [eval, ih]

/-- Equality in the initial coppice. -/
def CTerm.dsetoid : Setoid CTerm := ⟨DRel, DRel.refl, DRel.symm, DRel.trans⟩

/-- Definition 23: the division binary trees `B°`, the initial coppice. -/
def DivTree : Type := Quotient CTerm.dsetoid

namespace DivTree

open CTerm

instance : One DivTree := ⟨Quotient.mk _ .one⟩
instance : Add DivTree := ⟨Quotient.map₂ .add fun _ _ h _ _ h' => DRel.add h h'⟩
instance : Mul DivTree := ⟨Quotient.map₂ .mul fun _ _ h _ _ h' => DRel.mul h h'⟩
instance : Inv DivTree := ⟨Quotient.map .inv fun _ _ h => DRel.inv h⟩

instance : Group DivTree :=
  Group.ofLeftAxioms
    (by rintro ⟨r⟩ ⟨s⟩ ⟨t⟩; exact Quotient.sound (DRel.mul_assoc r s t))
    (by rintro ⟨r⟩; exact Quotient.sound (DRel.one_mul r))
    (by rintro ⟨r⟩; exact Quotient.sound (DRel.inv_mul r))

instance : Coppice DivTree where
  right_distrib := by rintro ⟨r⟩ ⟨s⟩ ⟨t⟩; exact Quotient.sound (DRel.right_distrib r s t)

theorem induction {p : DivTree → Prop} (one : p 1) (add : ∀ r s, p r → p s → p (r + s))
    (mul : ∀ r s, p r → p s → p (r * s)) (inv : ∀ r, p r → p r⁻¹) (r : DivTree) : p r := by
  obtain ⟨t⟩ := r
  induction t with
  | one => exact one
  | add r s hr hs => exact add _ _ hr hs
  | mul r s hr hs => exact mul _ _ hr hs
  | inv r hr => exact inv _ hr

/-- The universal homomorphism from `B°` to a coppice. -/
def lift (X : Type*) [Coppice X] : DivTree →ᶜ X where
  toFun := Quotient.lift (eval X) fun _ _ h => DRel.eval_eq X h
  map_one' := rfl
  map_add' := by rintro ⟨r⟩ ⟨s⟩; rfl
  map_mul' := by rintro ⟨r⟩ ⟨s⟩; rfl
  map_inv' := by rintro ⟨r⟩; rfl

theorem hom_ext {X : Type*} [Coppice X] (f g : DivTree →ᶜ X) : f = g := by
  ext r
  induction r using DivTree.induction with
  | one => rw [f.map_one, g.map_one]
  | add r s hr hs => rw [f.map_add, g.map_add, hr, hs]
  | mul r s hr hs => rw [f.map_mul, g.map_mul, hr, hs]
  | inv r hr => rw [f.map_inv, g.map_inv, hr]

/-- `B°` is the initial coppice. -/
theorem existsUnique_hom (X : Type*) [Coppice X] : ∃! _f : DivTree →ᶜ X, True :=
  ⟨lift X, trivial, fun _ _ => hom_ext _ _⟩

end DivTree

/-! ### The new addition `(a + b) + b` -/

/-- `X` with the same multiplication and the addition `(a + b) + b`. -/
def Twice (X : Type*) : Type _ := X

namespace Twice
variable {X : Type*} [Coppice X]
instance : Group (Twice X) := inferInstanceAs (Group X)
instance : Add (Twice X) := ⟨fun a b => ((show X from a) + (show X from b) + (show X from b) : X)⟩
instance : Coppice (Twice X) where
  right_distrib r s t := by
    change ((show X from r) + (show X from s) + (show X from s)) * (show X from t) = _
    rw [add_mul, add_mul]; rfl
end Twice

namespace Word

/-- The value of a word in a coppice. -/
def evc (X : Type*) [Coppice X] : Word → X
  | nil => 1
  | cons true x w => (evc X x + 1) * evc X w
  | cons false x w => (evc X x + 1)⁻¹ * evc X w

section
variable {X Y : Type*} [Coppice X] [Coppice Y]

@[simp] theorem evc_nil : evc X nil = 1 := rfl

@[simp] theorem evc_append (u v : Word) : evc X (u ++ v) = evc X u * evc X v := by
  induction u with
  | nil => simp
  | cons s x w _ ih => cases s <;> simp [evc, ih, mul_assoc]

@[simp] theorem evc_inv (u : Word) : evc X (inv u) = (evc X u)⁻¹ := by
  induction u with
  | nil => simp [inv]
  | cons s x w _ ih => cases s <;> simp [evc, inv, ih]

theorem map_evc (f : X →ᶜ Y) (w : Word) : f (evc X w) = evc Y w := by
  induction w with
  | nil => simp [f.map_one]
  | cons s x w ihx ihw =>
    cases s <;> simp [evc, f.map_mul, f.map_inv, f.map_add, f.map_one, ihx, ihw]

/-- Every division binary tree is the value of a word (Proposition 53). -/
theorem exists_evc (r : DivTree) : ∃ w, evc DivTree w = r := by
  induction r using DivTree.induction with
  | one => exact ⟨nil, rfl⟩
  | add r s hr hs =>
    obtain ⟨u, rfl⟩ := hr
    obtain ⟨v, rfl⟩ := hs
    exact ⟨cons true (u ++ inv v) v, by simp [evc, add_mul]⟩
  | mul r s hr hs =>
    obtain ⟨u, rfl⟩ := hr
    obtain ⟨v, rfl⟩ := hs
    exact ⟨u ++ v, by simp⟩
  | inv r hr =>
    obtain ⟨u, rfl⟩ := hr
    exact ⟨inv u, by simp⟩
end

/-- The value of a word in `F'`. -/
def evt (w : Word) : FracTree := evc (Twice FracTree) w

@[simp] theorem evt_nil : evt nil = 1 := rfl
theorem evt_true (x w : Word) : evt (cons true x w) = (evt x + 1 + 1) * evt w := rfl
theorem evt_false (x w : Word) : evt (cons false x w) = (evt x + 1 + 1)⁻¹ * evt w := rfl
@[simp] theorem evt_append (u v : Word) : evt (u ++ v) = evt u * evt v :=
  evc_append (X := Twice FracTree) u v
@[simp] theorem evt_inv (u : Word) : evt (inv u) = (evt u)⁻¹ := evc_inv (X := Twice FracTree) u

/-! ### Parity -/

/-- The size in `ℚ₊`, as a rational number. -/
def qv (r : FracTree) : ℚ := (FracTree.size r).1

theorem qv_one : qv 1 = 1 := rfl
theorem qv_add (r s : FracTree) : qv (r + s) = qv r + qv s := by
  rw [qv, CoppiceHom.map_add]; rfl
theorem qv_mul (r s : FracTree) : qv (r * s) = qv r * qv s := by
  rw [qv, CoppiceHom.map_mul]; rfl
theorem qv_inv (r : FracTree) : qv r⁻¹ = (qv r)⁻¹ := by
  rw [qv, CoppiceHom.map_inv]; rfl

/-- The size is a quotient of odd numbers. -/
def OddQ (r : FracTree) : Prop := ∃ a b : ℕ, Odd a ∧ Odd b ∧ qv r = a / b

theorem OddQ.mul {r s} (hr : OddQ r) (hs : OddQ s) : OddQ (r * s) := by
  obtain ⟨a, b, ha, hb, h⟩ := hr
  obtain ⟨c, d, hc, hd, h'⟩ := hs
  exact ⟨a * c, b * d, ha.mul hc, hb.mul hd, by rw [qv_mul, h, h']; push_cast; rw [div_mul_div_comm]⟩

theorem OddQ.inv {r} (hr : OddQ r) : OddQ r⁻¹ := by
  obtain ⟨a, b, ha, hb, h⟩ := hr
  exact ⟨b, a, hb, ha, by rw [qv_inv, h, inv_div]⟩

theorem OddQ.succ {r} (hr : OddQ r) : OddQ (r + 1 + 1) := by
  obtain ⟨a, b, ha, hb, h⟩ := hr
  refine ⟨a + 2 * b, b, ha.add_even (even_two_mul b), hb, ?_⟩
  have : (b : ℚ) ≠ 0 := by exact_mod_cast hb.pos.ne'
  rw [qv_add, qv_add, qv_one, h]; push_cast; field_simp; ring

theorem oddQ_evt (w : Word) : OddQ (evt w) := by
  induction w with
  | nil => exact ⟨1, 1, odd_one, odd_one, by rw [evt_nil, qv_one]; norm_num⟩
  | cons s x w hx hw =>
    cases s
    · exact hx.succ.inv.mul hw
    · exact hx.succ.mul hw

theorem not_oddQ {r s} (hr : OddQ r) (hs : OddQ s) : ¬ OddQ ((r + 1) * s) := by
  obtain ⟨a, b, ha, hb, h⟩ := hr
  obtain ⟨c, d, hc, hd, h'⟩ := hs
  rintro ⟨e, f, he, hf, h2⟩
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.pos.ne'
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.pos.ne'
  have hf0 : (f : ℚ) ≠ 0 := by exact_mod_cast hf.pos.ne'
  rw [qv_mul, qv_add, qv_one, h, h'] at h2
  field_simp at h2
  have h3 : (a + b) * (c * f) = e * (b * d) := by
    have : ((a : ℚ) + b) * (c * f) = e * (b * d) := by linarith
    exact_mod_cast this
  have h4 : Even ((a + b) * (c * f)) := (ha.add_odd hb).mul_right _
  rw [h3] at h4
  exact (Nat.not_even_iff_odd.mpr (he.mul (hb.mul hd))) h4

/-! ### The matching of the letters -/

/-- The elements `[x] pᵢ₋₁` of the negative letters. -/
def tneg : Word → Multiset FracTree
  | nil => 0
  | cons true _ w => tneg w
  | cons false x w => ((evt x + 1) * evt (cons false x w)) ::ₘ tneg w

/-- The elements `[x] pᵢ` of the positive letters. -/
def tpos : Word → Multiset FracTree
  | nil => 0
  | cons true x w => ((evt x + 1) * evt w) ::ₘ tpos w
  | cons false _ w => tpos w

theorem shift_tneg (w : Word) : shift (tneg w) (evt w) = bracket (tpos w) := by
  induction w with
  | nil => rfl
  | cons s x w _ ih =>
    unfold bracket at ih ⊢
    cases s with
    | true =>
      simp only [tneg, tpos, shift_cons]
      rw [← ih, ← shift_cons, shift_cons', evt_true, add_mul _ (1 : FracTree), one_mul]
    | false =>
      simp only [tneg, tpos]
      have : evt w = (evt x + 1) * evt (cons false x w) + evt (cons false x w) := by
        have : evt w = (evt x + 1 + 1) * evt (cons false x w) := by
          rw [evt_false, mul_inv_cancel_left]
        rwa [add_mul _ (1 : FracTree), one_mul] at this
      rw [← ih, shift_cons', ← this]

theorem mem_tneg {w : Word} {a : FracTree} (h : a ∈ tneg w) :
    ∃ u x t, w = u ++ cons false x t ∧ a = (evt x + 1) * evt (cons false x t) := by
  induction w with
  | nil => simp [tneg] at h
  | cons s y w _ ih =>
    cases s with
    | true =>
      obtain ⟨u, x, t, h2, h3⟩ := ih h
      exact ⟨cons true y u, x, t, by simp [h2], h3⟩
    | false =>
      rcases Multiset.mem_cons.mp h with rfl | h
      · exact ⟨nil, y, w, by simp, rfl⟩
      · obtain ⟨u, x, t, h2, h3⟩ := ih h
        exact ⟨cons false y u, x, t, by simp [h2], h3⟩

theorem mem_tpos {w : Word} {a : FracTree} (h : a ∈ tpos w) :
    ∃ u x t, w = u ++ cons true x t ∧ a = (evt x + 1) * evt t := by
  induction w with
  | nil => simp [tpos] at h
  | cons s y w _ ih =>
    cases s with
    | false =>
      obtain ⟨u, x, t, h2, h3⟩ := ih h
      exact ⟨cons false y u, x, t, by simp [h2], h3⟩
    | true =>
      rcases Multiset.mem_cons.mp h with rfl | h
      · exact ⟨nil, y, w, by simp, rfl⟩
      · obtain ⟨u, x, t, h2, h3⟩ := ih h
        exact ⟨cons true y u, x, t, by simp [h2], h3⟩

/-- Two letters with different signs: one of them is on the left. -/
theorem split_cases {u x t u' y t' : Word} (h : u ++ cons false x t = u' ++ cons true y t') :
    (∃ v, u = u' ++ cons true y v ∧ t' = v ++ cons false x t) ∨
    (∃ v, u' = u ++ cons false x v ∧ t = v ++ cons true y t') := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => simp at h
    | cons s z u' =>
      simp only [nil_append, cons_append, cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inr ⟨u', rfl, rfl⟩
  | cons s z u _ ih =>
    cases u' with
    | nil =>
      simp only [nil_append, cons_append, cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .inl ⟨u, rfl, rfl⟩
    | cons s' z' u' =>
      simp only [cons_append, cons.injEq] at h
      obtain ⟨rfl, rfl, h⟩ := h
      rcases ih h with ⟨v, rfl, h2⟩ | ⟨v, rfl, h2⟩
      · exact .inl ⟨v, rfl, h2⟩
      · exact .inr ⟨v, rfl, h2⟩

/-- If `[x] = [y] c` and `x`, `y`, `c` are values of words, then `x = y` and `c = 1`. -/
theorem eq_one_of_bracket (x y c : Word) (h : evt x + 1 = (evt y + 1) * evt c) : evt x = evt y ∧ evt c = 1 := by
  have h1 : bracket (evt x ::ₘ tneg c) = bracket ((evt y * evt c) ::ₘ tpos c) := by
    rw [bracket, shift_cons', h, add_mul, one_mul, ← shift_cons', shift_cons, shift_tneg, bracket, bracket,
      shift_cons]
  have h2 := FracTree.bracket_injective h1
  have h3 : evt x ∈ (evt y * evt c) ::ₘ tpos c := h2 ▸ Multiset.mem_cons_self _ _
  rcases Multiset.mem_cons.mp h3 with h4 | h4
  · rw [add_mul, one_mul, ← h4] at h
    have h5 := (FracTree.cancellative _ _ _ h).symm
    exact ⟨by rw [h4, h5, mul_one], h5⟩
  · obtain ⟨_, z, t, _, h5⟩ := mem_tpos h4
    exact absurd (h5 ▸ oddQ_evt x) (not_oddQ (oddQ_evt z) (oddQ_evt t))

/-- A word with the value `1` in `F'` has the value `1` in `B°`. -/
theorem evc_eq_one (n : ℕ) : ∀ w : Word, size w = n → evt w = 1 → evc DivTree w = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw
    have small : ∀ v : Word, size v < size w → evt v = 1 → evc DivTree v = 1 :=
      fun v hv => ih _ (hn ▸ hv) v rfl
    have hm : tneg w = tpos w := FracTree.bracket_injective (by rw [← shift_tneg, hw]; rfl)
    -- there is a matching pair of a negative and a positive letter
    have hpair : w = nil ∨ ∃ a, a ∈ tneg w ∧ a ∈ tpos w := by
      cases w with
      | nil => exact .inl rfl
      | cons s x w =>
        right
        cases s with
        | true =>
          have : (evt x + 1) * evt w ∈ tpos (cons true x w) := Multiset.mem_cons_self _ _
          exact ⟨_, hm ▸ this, this⟩
        | false =>
          have : (evt x + 1) * evt (cons false x w) ∈ tneg (cons false x w) :=
            Multiset.mem_cons_self _ _
          exact ⟨_, this, hm ▸ this⟩
    rcases hpair with rfl | ⟨a, ha, hb⟩
    · rfl
    obtain ⟨u, x, t, h1, h2⟩ := mem_tneg ha
    obtain ⟨u', y, t', h3, h4⟩ := mem_tpos hb
    have hk := eq_one_of_bracket x y (t' ++ inv (cons false x t)) (by
      rw [evt_append, evt_inv, ← mul_assoc, ← h4, h2, mul_inv_cancel_right])
    obtain ⟨hxy, hk2⟩ := hk
    rw [evt_append, evt_inv, mul_inv_eq_one] at hk2
    rcases split_cases (h1.symm.trans h3) with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
    · have hv : evt v = 1 := by rwa [evt_append, mul_eq_right] at hk2
      have e1 := small v (by rw [h1]; simp [size]; omega) hv
      have e2 := small (inv x ++ y) (by rw [h1]; simp [size]; omega) (by simp [hxy])
      have e3 := small (u' ++ t) (by rw [h1]; simp [size]; omega) (by
        rw [h1] at hw
        simpa [evt_true, evt_false, hv, hxy, mul_assoc] using hw)
      simp only [evc_append, evc_inv, inv_mul_eq_one] at e2 e3
      rw [h1]
      simpa [evc, e1, e2, mul_assoc] using e3
    · have e2 := small (inv x ++ y) (by rw [h1]; simp [size]; omega) (by simp [hxy])
      have hu : evt u * evt t' = 1 := by rw [hk2, ← evt_append, ← h1, hw]
      have e3 := small (u ++ t') (by rw [h1]; simp [size]; omega) (by simpa using hu)
      have hv : evt v = 1 := by
        rw [evt_false, evt_append, evt_true, hxy, ← mul_assoc, ← mul_assoc, eq_comm,
          mul_eq_right] at hk2
        have : (evt y + 1 + 1)⁻¹ * evt v = (evt y + 1 + 1)⁻¹ := eq_inv_of_mul_eq_one_left hk2
        exact mul_eq_left.mp this
      have e1 := small v (by rw [h1]; simp [size]; omega) hv
      simp only [evc_append, evc_inv, inv_mul_eq_one] at e2 e3
      rw [h1]
      simpa [evc, e1, e2, mul_assoc] using e3

end Word

/-- `B°` is embedded into `F'`, i.e. into `F` with the addition `(a + b) + b`. -/
theorem DivTree.lift_twice_injective : Function.Injective (lift (Twice FracTree)) := by
  intro r s hrs
  obtain ⟨w, hw⟩ := Word.exists_evc (r * s⁻¹)
  have h1 : w.evt = 1 := by
    change Word.evc (Twice FracTree) w = 1
    rw [← Word.map_evc (lift (Twice FracTree)), hw, CoppiceHom.map_mul, CoppiceHom.map_inv, hrs,
      mul_inv_cancel]
  exact mul_inv_eq_one.mp (hw ▸ Word.evc_eq_one _ w rfl h1)

/-- A linear coppice order is also compatible with the addition `(a + b) + b`. -/
theorem IsLinearCoppiceOrder.twice {X : Type*} [Coppice X] {r : X → X → Prop} (hr : IsLinearCoppiceOrder r) :
    IsLinearCoppiceOrder (X := Twice X) r where
  irrefl := hr.irrefl
  trans := hr.trans
  trichotomous := hr.trichotomous
  mul_left := hr.mul_left
  mul_right := hr.mul_right
  add_left c a _ hab := hr.trans _ _ _
    (hr.add_right a _ _ (hr.add_left c _ _ hab)) (hr.add_left _ _ _ hab)
  add_right c _ _ hab := hr.add_right c _ _ (hr.add_right c _ _ hab)

/-- **Problem 12** of *Arborescent Numbers*: `B°` allows a linear coppice order, even with `1 < 2`. -/
theorem problem12 : ∃ r : DivTree → DivTree → Prop, IsLinearCoppiceOrder r ∧ r 1 (1 + 1) := by
  have hr := FracTree.isLinearCoppiceOrder_ltAtOne
  refine ⟨_, hr.twice.comap _ DivTree.lift_twice_injective, ?_⟩
  change FracTree.LtAtOne 1 (1 + 1 + 1)
  exact hr.trans _ _ _ FracTree.one_ltAtOne_two (hr.add_right 1 _ _ FracTree.one_ltAtOne_two)

/-! ### The functions -/

/-- The operation `x ⊕ y = y ^ (y ^ x)` on `ℝ_{>1}`. -/
noncomputable def R1.op (x y : R1) : R1 := R1.pow y (R1.pow y x)

theorem R1.coe_op (x y : R1) : (R1.op x y : ℝ) = (y : ℝ) ^ ((y : ℝ) ^ (x : ℝ)) := rfl

/-- Definition 21: `U°(ℝ_{>1}, {⊕})`, the smallest set of functions that contains `id` and is closed under `⊕`,
composition and inversion. -/
inductive OpFun : (R1 → R1) → Prop
  | id : OpFun id
  | op {f g} : OpFun f → OpFun g → OpFun fun x => R1.op (f x) (g x)
  | comp {f g} : OpFun f → OpFun g → OpFun (f ∘ g)
  | inv {f g} : OpFun f → Function.LeftInverse g f → Function.RightInverse g f → OpFun g

/-- The function of a division binary tree. -/
noncomputable def DivTree.toFun (r : DivTree) : R1 → R1 :=
  let f : Ciu := lift (Twice Ciu) r
  f

namespace DivTree

theorem toFun_one : toFun 1 = id := rfl
theorem toFun_add (r s : DivTree) : toFun (r + s) = fun x => R1.op (toFun r x) (toFun s x) := by
  unfold toFun; rw [CoppiceHom.map_add]; rfl
theorem toFun_mul (r s : DivTree) : toFun (r * s) = toFun r ∘ toFun s := by
  unfold toFun; rw [CoppiceHom.map_mul]; rfl
theorem toFun_inv (r : DivTree) : Function.LeftInverse (toFun r⁻¹) (toFun r) ∧
    Function.RightInverse (toFun r⁻¹) (toFun r) := by
  constructor <;> intro x
  · change (toFun r⁻¹ ∘ toFun r) x = x
    rw [← toFun_mul, inv_mul_cancel]; rfl
  · change (toFun r ∘ toFun r⁻¹) x = x
    rw [← toFun_mul, mul_inv_cancel]; rfl

/-- The function of a division binary tree is the function of its image in `F'`. -/
theorem toFun_eq (r : DivTree) : toFun r = toPowInvFun (show FracTree from lift (Twice FracTree) r) := by
  let g : Twice FracTree →ᶜ Twice Ciu :=
    { toFun := fun r => (toPowInvFun (show FracTree from r)).1
      map_one' := rfl
      map_add' := fun a b => by
        change (toPowInvFun ((show FracTree from a) + (show FracTree from b)
          + (show FracTree from b))).1 = _
        rw [CoppiceHom.map_add, CoppiceHom.map_add]; rfl
      map_mul' := fun a b => congrArg Subtype.val (toPowInvFun.map_mul _ _)
      map_inv' := fun a => congrArg Subtype.val (toPowInvFun.map_inv _) }
  let k : DivTree →ᶜ Twice Ciu :=
    { toFun := fun r => g (lift (Twice FracTree) r)
      map_one' := rfl
      map_add' := fun a b => by rw [CoppiceHom.map_add, CoppiceHom.map_add]
      map_mul' := fun a b => by rw [CoppiceHom.map_mul, CoppiceHom.map_mul]
      map_inv' := fun a => by rw [CoppiceHom.map_inv, CoppiceHom.map_inv] }
  have h : lift (Twice Ciu) r = k r := congrArg (fun f : DivTree →ᶜ Twice Ciu => f r) (hom_ext _ k)
  unfold toFun
  rw [h]
  rfl

/-- Different division binary trees have different functions. -/
theorem toFun_injective : Function.Injective toFun := fun r s h => by
  rw [toFun_eq, toFun_eq] at h
  exact lift_twice_injective (toPowInvFun_injective (DFunLike.coe_injective h))

/-- The functions of the division binary trees are exactly the functions generated from `id`. -/
theorem exists_toFun_iff (f : R1 → R1) : (∃ r, toFun r = f) ↔ OpFun f := by
  constructor
  · rintro ⟨r, rfl⟩
    induction r using DivTree.induction with
    | one => exact .id
    | add r s hr hs => rw [toFun_add]; exact .op hr hs
    | mul r s hr hs => rw [toFun_mul]; exact .comp hr hs
    | inv r hr => exact .inv hr (toFun_inv r).1 (toFun_inv r).2
  · intro h
    induction h with
    | id => exact ⟨1, rfl⟩
    | op _ _ hf hg =>
      obtain ⟨r, rfl⟩ := hf
      obtain ⟨s, rfl⟩ := hg
      exact ⟨r + s, toFun_add r s⟩
    | comp _ _ hf hg =>
      obtain ⟨r, rfl⟩ := hf
      obtain ⟨s, rfl⟩ := hg
      exact ⟨r * s, toFun_mul r s⟩
    | @inv f g _ hl hr hf =>
      obtain ⟨r, rfl⟩ := hf
      refine ⟨r⁻¹, funext fun x => ?_⟩
      have := (toFun_inv r).1 (g x)
      rwa [hr x] at this

end DivTree

end Arborescent
