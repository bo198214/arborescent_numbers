module

public import ArborescentNumbers.FractionalTree

/-!
# Coppice orders, and the statements of Conjectures 4 and 13

Definition 40 of the thesis: a coppice order is a strict order on a coppice that is compatible with
all its operations except inversion.  In a coppice with a linear coppice order the powers
`x ↦ xⁿ`, `n ≥ 1`, are injective, so Conjecture 13 implies Conjecture 4.

This file only *states* the conjectures; the proofs are in `ArborescentNumbers/OrderAtOne.lean`.
-/

@[expose] public section

namespace Arborescent

/-- Definition 40: a **coppice order** is a strict (partial) order on a coppice that is compatible
with the addition and the multiplication on both sides. -/
structure IsCoppiceOrder {X : Type*} [Coppice X] (r : X → X → Prop) : Prop where
  irrefl : ∀ a, ¬ r a a
  trans : ∀ a b c, r a b → r b c → r a c
  add_left : ∀ c a b, r a b → r (c + a) (c + b)
  add_right : ∀ c a b, r a b → r (a + c) (b + c)
  mul_left : ∀ c a b, r a b → r (c * a) (c * b)
  mul_right : ∀ c a b, r a b → r (a * c) (b * c)

/-- A **linear coppice order**: any two different elements are comparable. -/
structure IsLinearCoppiceOrder {X : Type*} [Coppice X] (r : X → X → Prop) : Prop extends
    IsCoppiceOrder r where
  trichotomous : ∀ a b, r a b ∨ a = b ∨ r b a

/-- **Conjecture 13**: `F` allows a linear coppice order. -/
def Conjecture13 : Prop := ∃ r : FracTree → FracTree → Prop, IsLinearCoppiceOrder r

/-- **Conjecture 4**: the function `x ↦ xⁿ` on `F` is injective for each `n ∈ {1, 2, …}`. -/
def Conjecture4 : Prop := ∀ n : ℕ, 1 ≤ n → Function.Injective fun x : FracTree => x ^ n

section

variable {X Y : Type*} [Coppice X] [Coppice Y]

theorem IsCoppiceOrder.pow {r : X → X → Prop} (h : IsCoppiceOrder r) {a b : X} (hab : r a b)
    (n : ℕ) : r (a ^ (n + 1)) (b ^ (n + 1)) := by
  induction n with
  | zero => simpa using hab
  | succ n ih =>
    rw [pow_succ a, pow_succ b]
    exact h.trans _ _ _ (h.mul_right a _ _ ih) (h.mul_left _ _ _ hab)

/-- A restricted cancellation law.  From `w ⊕ a ≤ v ⊕ b` we get `a < b` if we already know the weaker inequality
`a (w∼ v) < b`.  (It is weaker if `v < w`; for `v = w` the law is trivial.) -/
theorem IsCoppiceOrder.lt_of_add_le_add {R : X → X → Prop} (hR : IsCoppiceOrder R) {v w a b : X}
    (h : w + a = v + b ∨ R (w + a) (v + b)) (h' : R (a * (w⁻¹ * v)) b) : R a b := by
  have h1 : R (v * b⁻¹) (w * a⁻¹) := by
    have := hR.mul_left (w * a⁻¹) _ _ (hR.mul_right b⁻¹ _ _ h')
    simpa [mul_assoc] using this
  have h2 : R ((v * b⁻¹ + 1) * a) (w + a) := by
    have := hR.mul_right a _ _ (hR.add_right 1 _ _ h1)
    rwa [add_mul (w * a⁻¹), inv_mul_cancel_right, one_mul] at this
  have h3 : v + b = (v * b⁻¹ + 1) * b := by rw [add_mul, inv_mul_cancel_right, one_mul]
  have h4 : R ((v * b⁻¹ + 1) * a) ((v * b⁻¹ + 1) * b) := by
    rw [← h3]
    exact h.elim (fun h => h ▸ h2) (hR.trans _ _ _ h2)
  simpa using hR.mul_left (v * b⁻¹ + 1)⁻¹ _ _ h4

/-- Summands can be cancelled if there is some slack: from `w ⊕ a ≤ v ⊕ b` with `v < w` we get `a < b`, if
`a (w∼ v) ^ n < b` for some `n`. -/
theorem IsCoppiceOrder.lt_of_add_le_add_of_lt {R : X → X → Prop} (hR : IsCoppiceOrder R) {v w a b : X}
    (h : w + a = v + b ∨ R (w + a) (v + b)) (hvw : R v w) (n : ℕ) (h' : R (a * (w⁻¹ * v) ^ n) b) : R a b := by
  have hu : R (w⁻¹ * v) 1 := by simpa using hR.mul_left w⁻¹ _ _ hvw
  have hpow : ∀ n, a * (w⁻¹ * v) ^ n = a ∨ R (a * (w⁻¹ * v) ^ n) a := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hR.mul_left (a * (w⁻¹ * v) ^ n) _ _ hu
      rw [mul_one, mul_assoc, ← pow_succ] at h1
      exact .inr (ih.elim (fun h => by rwa [h] at h1) (hR.trans _ _ _ h1))
  induction n with
  | zero => simpa using h'
  | succ n ih =>
    refine ih (hR.lt_of_add_le_add (v := v) (w := w) ?_ (by rwa [mul_assoc, ← pow_succ]))
    rcases hpow n with h1 | h1
    · rwa [h1]
    · exact .inr (h.elim (fun h => h ▸ hR.add_left w _ _ h1) (hR.trans _ _ _ (hR.add_left w _ _ h1)))

/-- With a linear coppice order, powers are injective. -/
theorem IsLinearCoppiceOrder.pow_injective {r : X → X → Prop} (h : IsLinearCoppiceOrder r)
    {n : ℕ} (hn : 1 ≤ n) : Function.Injective fun x : X => x ^ n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro a b hab
  have hab : a ^ (n + 1) = b ^ (n + 1) := hab
  rcases h.trichotomous a b with hlt | heq | hlt
  · have := h.pow hlt n
    rw [hab] at this
    exact absurd this (h.irrefl _)
  · exact heq
  · have := h.pow hlt n
    rw [hab] at this
    exact absurd this (h.irrefl _)

/-- Linear coppice orders can be pulled back along embeddings. -/
theorem IsLinearCoppiceOrder.comap {r : Y → Y → Prop} (h : IsLinearCoppiceOrder r) (f : X →ᶜ Y)
    (hf : Function.Injective f) : IsLinearCoppiceOrder fun a b => r (f a) (f b) where
  irrefl a := h.irrefl _
  trans a b c := h.trans _ _ _
  add_left c a b hab := by rw [f.map_add, f.map_add]; exact h.add_left _ _ _ hab
  add_right c a b hab := by rw [f.map_add, f.map_add]; exact h.add_right _ _ _ hab
  mul_left c a b hab := by rw [f.map_mul, f.map_mul]; exact h.mul_left _ _ _ hab
  mul_right c a b hab := by rw [f.map_mul, f.map_mul]; exact h.mul_right _ _ _ hab
  trichotomous a b := (h.trichotomous (f a) (f b)).imp_right (Or.imp_left fun e => hf e)

theorem conjecture4_of_conjecture13 (h : Conjecture13) : Conjecture4 := by
  obtain ⟨r, hr⟩ := h
  exact fun n hn => hr.pow_injective hn

end

section Cancel

/-! ### Cancellation of summands

It is not known whether `c ⊕ r < c ⊕ s` implies `r < s` in the smallest coppice order with `1 < 2`.  Here are some
results in this direction for an arbitrary coppice order. -/

variable {X : Type*} [LcCoppice X] {R : X → X → Prop}

local notation:50 a " ≤ᵣ " b => (a = b ∨ R a b)

theorem IsCoppiceOrder.le_trans' (hR : IsCoppiceOrder R) {a b c : X} (h : a ≤ᵣ b) (h' : b ≤ᵣ c) : a ≤ᵣ c := by
  rcases h with rfl | h
  · exact h'
  · rcases h' with rfl | h'
    · exact .inr h
    · exact .inr (hR.trans _ _ _ h h')

/-- The swap rule: if `a (d ⊕ q) ≤ j` and `d ≤ a (j ⊕ q)`, then `d ≤ j`.  In a linear order this is clear.  In general
it follows from `[a] (a∼ d) ≤ d ⊕ j ⊕ q ≤ [a] (a∼ j)`. -/
theorem IsCoppiceOrder.le_of_swap (hR : IsCoppiceOrder R) {a d j q : X} (h : a * (d + q) ≤ᵣ j)
    (h' : d ≤ᵣ a * (j + q)) : d ≤ᵣ j := by
  have h1 : a⁻¹ * d ≤ᵣ j + q := h'.imp (fun h => by rw [h, inv_mul_cancel_left]) fun h => by
    simpa using hR.mul_left a⁻¹ _ _ h
  have h2 : d + q ≤ᵣ a⁻¹ * j := h.imp (fun h => by rw [← h, inv_mul_cancel_left]) fun h => by
    simpa using hR.mul_left a⁻¹ _ _ h
  have e : ∀ x : X, (a + 1) * (a⁻¹ * x) = x + a⁻¹ * x := fun x => by rw [add_mul, one_mul, mul_inv_cancel_left]
  have h3 : (a + 1) * (a⁻¹ * d) ≤ᵣ (a + 1) * (a⁻¹ * j) := by
    rw [e, e]
    refine hR.le_trans' (b := d + (j + q)) (h1.imp (fun h => by rw [h]) (hR.add_left _ _ _)) ?_
    rw [LcCoppice.add_left_comm]
    exact h2.imp (fun h => by rw [h]) (hR.add_left _ _ _)
  refine h3.imp (fun h => ?_) fun h => ?_
  · simpa using h
  · simpa [mul_assoc] using hR.mul_left a _ _ (hR.mul_left (a + 1)⁻¹ _ _ h)

/-- The summand `c` can be cancelled in `c ⊕ r < c ⊕ s`, if there is an element `c a ⊕ c b ⊕ k` that is equal to both
`(c ⊕ r) a` and `(c ⊕ s) b`. -/
theorem IsCoppiceOrder.lt_of_add_lt_add_of_common (hR : IsCoppiceOrder R) {c r s a b k : X}
    (hr : r * a = c * b + k) (hs : s * b = c * a + k) (h : R (c + r) (c + s)) : R r s := by
  have h1 : (c + r) * a = (c + s) * b := by rw [add_mul, add_mul, hr, hs, LcCoppice.add_left_comm]
  have h2 : R b a := by
    have := hR.mul_right a _ _ h
    rw [h1] at this
    simpa using hR.mul_left (c + s)⁻¹ _ _ this
  have h3 : R (r * a) (s * b) := by
    rw [hr, hs]; exact hR.add_right _ _ _ (hR.mul_left _ _ _ h2)
  have h4 : R (s * b) (s * a) := hR.mul_left _ _ _ h2
  simpa using hR.mul_right a⁻¹ _ _ (hR.trans _ _ _ h3 h4)

/-- If `c ⊕ r < c ⊕ s` and `r < t`, then `r < [c t∼]∼ (c ⊕ s)`.  For `t = s` the right side is `s`, so a better bound
`t` gives a better new bound.  But for `s < t` it is still greater than `s`. -/
theorem IsCoppiceOrder.lt_of_add_lt_add_of_lt (hR : IsCoppiceOrder R) {c r s t : X} (h : R (c + r) (c + s))
    (ht : R r t) : R r ((c * t⁻¹ + 1)⁻¹ * (c + s)) := by
  have h1 : R t⁻¹ r⁻¹ := by simpa using hR.mul_right t⁻¹ _ _ (hR.mul_left r⁻¹ _ _ ht)
  have h2 := hR.mul_right r _ _ (hR.add_right 1 _ _ (hR.mul_left c _ _ h1))
  rw [add_mul (c * r⁻¹), inv_mul_cancel_right, one_mul] at h2
  simpa using hR.mul_left (c * t⁻¹ + 1)⁻¹ _ _ (hR.trans _ _ _ h2 h)

end Cancel

end Arborescent
