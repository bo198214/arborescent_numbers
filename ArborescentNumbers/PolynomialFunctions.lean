module

public import ArborescentNumbers.TameFunctions
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Algebra.Order.Positive.Ring
public import Mathlib.Analysis.Real.Sqrt

/-!
# Conjecture 2

Conjecture 2 is about the functions on `ℝ₊` generated from the identity by `x + y`, `x y`, composition and
inversion.  It has two parts.

* Every such function other than the identity has only finitely many fixed points.  This is true
  (`finite_fixed_points`).
* Every such function `f` has an integer polynomial `P` with `P (x, f x) = 0` such that `f` is the only
  function of this kind with this property.  This is false (`not_conjecture2`): the functions
  `x ↦ (2 + √2) x` and `x ↦ (2 - √2) x` are both generated in this way, and an integer polynomial that
  vanishes on one of the two graphs vanishes on the other one.
-/

@[expose] public section

namespace Arborescent

open Set

/-- The positive real numbers. -/
abbrev PosReal : Type := {x : ℝ // 0 < x}

/-- Definition 21 word for word for `I = ℝ₊` and `A = {x + y, x y}`: the smallest set of functions
`ℝ₊ → ℝ₊` that contains `id` and with `f` and `g` also `f + g`, `f g`, `f ∘ g` and the inverse function
of `f`. -/
inductive AddMul : (PosReal → PosReal) → Prop
  | id : AddMul id
  | add {f g} : AddMul f → AddMul g → AddMul fun x => f x + g x
  | mul {f g} : AddMul f → AddMul g → AddMul fun x => f x * g x
  | comp {f g} : AddMul f → AddMul g → AddMul (f ∘ g)
  | inv {f g} : AddMul f → Function.LeftInverse g f → Function.RightInverse g f → AddMul g

theorem AddMul.exists_tame {f : PosReal → PosReal} (h : AddMul f) :
    ∃ φ, Tame φ ∧ ∀ x : PosReal, (f x : ℝ) = φ x := by
  induction h with
  | id => exact ⟨_, .id, fun x => rfl⟩
  | add _ _ hf hg =>
    obtain ⟨φ, hφ, hf⟩ := hf
    obtain ⟨ψ, hψ, hg⟩ := hg
    exact ⟨_, hφ.add hψ, fun x => congrArg₂ (· + ·) (hf x) (hg x)⟩
  | mul _ _ hf hg =>
    obtain ⟨φ, hφ, hf⟩ := hf
    obtain ⟨ψ, hψ, hg⟩ := hg
    exact ⟨_, hφ.mul hψ, fun x => congrArg₂ (· * ·) (hf x) (hg x)⟩
  | @comp f g _ _ hf hg =>
    obtain ⟨φ, hφ, hf⟩ := hf
    obtain ⟨ψ, hψ, hg⟩ := hg
    exact ⟨_, hφ.comp hψ, fun x => (hf (g x)).trans (congrArg φ (hg x))⟩
  | @inv f g _ hl hr hf =>
    obtain ⟨φ, hφ, hf⟩ := hf
    let ψ : ℝ → ℝ := fun y => if hy : 0 < y then g ⟨y, hy⟩ else 0
    have hψ : ∀ y (hy : 0 < y), ψ y = g ⟨y, hy⟩ := fun y hy => dite_eq_left hy
    refine ⟨ψ, hφ.inv fun y hy => ?_, fun x => (hψ x x.2).symm⟩
    rw [hψ y hy, ← hf, hr]
    exact ⟨(g _).2, rfl⟩

/-- Two different functions agree at only finitely many points. -/
theorem AddMul.eq_or_finite {f g : PosReal → PosReal} (hf : AddMul f) (hg : AddMul g) :
    f = g ∨ {x | f x = g x}.Finite := by
  obtain ⟨φ, hφ, hf⟩ := hf.exists_tame
  obtain ⟨ψ, hψ, hg⟩ := hg.exists_tame
  rcases hφ.eq_or_finite hψ with h | h
  · left
    funext x
    exact Subtype.ext (by rw [hf, hg, h _ x.2])
  · right
    refine (h.preimage Subtype.val_injective.injOn).subset fun x hx => ⟨x.2, ?_⟩
    rw [← hf, ← hg]
    exact congrArg _ hx

/-- The second part of Conjecture 2 is true: only finitely many fixed points. -/
theorem AddMul.finite_fixed_points {f : PosReal → PosReal} (hf : AddMul f) (hne : f ≠ _root_.id) :
    {x | f x = x}.Finite :=
  (hf.eq_or_finite .id).resolve_left hne

/-- The first part of **Conjecture 2**: every function `f` has an integer polynomial `P` such that `f` is
the only function of the class whose graph is contained in the zero set of `P`. -/
def Conjecture2 : Prop := ∀ f, AddMul f → ∃ P : MvPolynomial (Fin 2) ℤ,
  (∀ x : PosReal, MvPolynomial.aeval ![(x : ℝ), (f x : ℝ)] P = 0) ∧
    ∀ g, AddMul g → (∀ x : PosReal, MvPolynomial.aeval ![(x : ℝ), (g x : ℝ)] P = 0) → g = f

/-- The linear function `x ↦ a x`. -/
def linear (a : ℝ) (ha : 0 < a) (x : PosReal) : PosReal := ⟨a * x, mul_pos ha x.2⟩

theorem AddMul.linear_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1)
    (h : AddMul (linear a ha)) : AddMul (linear b hb) := by
  refine h.inv (fun x => Subtype.ext ?_) fun x => Subtype.ext ?_
  · change b * (a * x) = x
    rw [← mul_assoc, mul_comm b, hab, one_mul]
  · change a * (b * x) = x
    rw [← mul_assoc, hab, one_mul]

theorem AddMul.linear_add {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b = c)
    (h : AddMul (linear a ha)) (h' : AddMul (linear b hb)) : AddMul (linear c hc) := by
  have h1 : linear c hc = fun x => linear a ha x + linear b hb x := funext fun x => Subtype.ext (by
    change c * x = a * x + b * x
    rw [← habc, add_mul])
  rw [h1]
  exact h.add h'

theorem AddMul.linear_one : AddMul (linear 1 one_pos) := by
  have h1 : linear 1 one_pos = _root_.id := funext fun x => Subtype.ext (one_mul _)
  rw [h1]
  exact .id

/-- The function `x ↦ √2 x` is the composition of the inverse of `2 x²` with `x²`, taken twice. -/
theorem AddMul.linear_sqrt_two : AddMul (linear √2 (by positivity)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have h1 : AddMul fun x => x * x := AddMul.id.mul .id
  have h2 : AddMul fun x => x * x + x * x := h1.add h1
  let g : PosReal → PosReal := fun x => ⟨√(x / 2), Real.sqrt_pos.mpr (half_pos x.2)⟩
  have h3 : AddMul g := by
    refine h2.inv (fun x => Subtype.ext ?_) fun x => Subtype.ext ?_
    · change √(((x : ℝ) * x + x * x) / 2) = x
      rw [add_self_div_two]
      exact Real.sqrt_mul_self x.2.le
    · change √((x : ℝ) / 2) * √((x : ℝ) / 2) + √((x : ℝ) / 2) * √((x : ℝ) / 2) = x
      rw [Real.mul_self_sqrt (half_pos x.2).le, add_halves]
  have h4 : AddMul (linear (√2 / 2) (by positivity)) := by
    have h5 : linear (√2 / 2) (by positivity) = g ∘ fun x => x * x := funext fun x => Subtype.ext (by
      change √2 / 2 * x = √((x : ℝ) * x / 2)
      have h6 : (x : ℝ) * x / 2 = (√2 / 2 * x) * (√2 / 2 * x) := by linear_combination -(x : ℝ) * x / 4 * hs
      rw [h6, Real.sqrt_mul_self (mul_pos (half_pos hs0) x.2).le])
    rw [h5]
    exact h3.comp h1
  exact h4.linear_add _ _ _ (add_halves _) h4

theorem AddMul.linear_two : AddMul (linear 2 two_pos) :=
  AddMul.linear_one.linear_add _ _ _ one_add_one_eq_two .linear_one

theorem two_sub_sqrt_two_pos : 0 < 2 - √2 := by
  have : √2 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
  linarith

theorem AddMul.linear_two_add : AddMul (linear (2 + √2) (by positivity)) :=
  AddMul.linear_two.linear_add _ _ _ rfl .linear_sqrt_two

theorem AddMul.linear_two_sub : AddMul (linear (2 - √2) two_sub_sqrt_two_pos) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 := AddMul.linear_two_add.linear_inv (b := (2 - √2) / 2) _
    (half_pos two_sub_sqrt_two_pos) (by linear_combination -hs / 2)
  exact h1.linear_add _ _ _ (add_halves _) h1

/-- An integer polynomial that vanishes on the graph of `(2 + √2) x` vanishes on the graph of
`(2 - √2) x`. -/
theorem vanish_conjugate (P : MvPolynomial (Fin 2) ℤ)
    (h : ∀ x : ℝ, 0 < x → MvPolynomial.aeval ![x, (2 + √2) * x] P = 0) (x : ℝ) :
    MvPolynomial.aeval ![x, (2 - √2) * x] P = 0 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  let s₁ : ℤ√2 →+* ℝ := Zsqrtd.lift ⟨√2, by exact_mod_cast hs⟩
  let s₂ : ℤ√2 →+* ℝ := Zsqrtd.lift ⟨-√2, by rw [neg_mul_neg]; exact_mod_cast hs⟩
  have hinj : Function.Injective s₁ := Zsqrtd.lift_injective _ fun n hn => by
    have h1 : n < 2 := by nlinarith
    have h2 : -2 < n := by nlinarith
    interval_cases n <;> omega
  -- the polynomial vanishes at the conjugate points with positive integer coordinates
  have key : ∀ n : ℕ, 0 < n → MvPolynomial.aeval ![(n : ℝ), (2 - √2) * n] P = 0 := by
    intro n hn
    let p : Fin 2 → ℤ√2 := ![⟨n, 0⟩, ⟨2 * n, n⟩]
    have e₁ : ∀ s : ℤ√2 →+* ℝ, s (MvPolynomial.aeval p P) =
        MvPolynomial.aeval (fun i => s (p i)) P := fun s => by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
      congr 1
      exact RingHom.ext_int _ _
    have e₂ : (fun i => s₁ (p i)) = ![(n : ℝ), (2 + √2) * n] := by
      ext i
      fin_cases i
      · simp [s₁, p, Zsqrtd.lift]
      · simp [s₁, p, Zsqrtd.lift]; ring
    have e₃ : (fun i => s₂ (p i)) = ![(n : ℝ), (2 - √2) * n] := by
      ext i
      fin_cases i
      · simp [s₂, p, Zsqrtd.lift]
      · simp [s₂, p, Zsqrtd.lift]; ring
    have h1 : MvPolynomial.aeval p P = 0 := by
      apply hinj
      rw [e₁, e₂, map_zero]
      exact h n (by exact_mod_cast hn)
    rw [← e₃, ← e₁, h1, map_zero]
  -- a polynomial in one variable with infinitely many zeros
  let R : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (2 - √2) * Polynomial.X] P
  have hR : ∀ x : ℝ, R.eval x = MvPolynomial.aeval ![x, (2 - √2) * x] P := fun x => by
    have e₁ : R.eval x = Polynomial.evalRingHom x R := rfl
    rw [e₁]
    change Polynomial.evalRingHom x (MvPolynomial.aeval _ P) = _
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext_int _ _
    · ext i
      fin_cases i <;> simp
  have hR0 : R = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot R (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ)) (fun a b hab => ?_) fun n => ?_)
    · simpa using hab
    · exact (hR _).trans (key (n + 1) n.succ_pos)
  rw [← hR, hR0, Polynomial.eval_zero]

/-- The first part of **Conjecture 2** of *Arborescent Numbers* is false. -/
theorem not_conjecture2 : ¬ Conjecture2 := by
  intro h
  obtain ⟨P, hP, huniq⟩ := h _ AddMul.linear_two_add
  have h1 := huniq _ AddMul.linear_two_sub fun x =>
    vanish_conjugate P (fun x hx => hP ⟨x, hx⟩) x
  have h2 : (2 - √2) * 1 = (2 + √2) * 1 := congrArg Subtype.val (congrFun h1 ⟨1, one_pos⟩)
  have h3 : 0 < √2 := by positivity
  linarith

end Arborescent
