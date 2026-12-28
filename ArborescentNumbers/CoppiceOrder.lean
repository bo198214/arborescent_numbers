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

end Arborescent
