module

public import ArborescentNumbers.Word
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The coppice of formal power series tangent to the identity

In logarithmic coordinates `F(y) = ln f(e^y)` the operations of `P°_I` become
`(f ∘ g)^(y) = F(G(y))` and `(f ⊕ g)^(y) = G(y) · e^{F(y)}`.  With these operations the formal
power series `X + a₂X² + ⋯` over `ℚ` form a left-commutative coppice `TSeries`.
-/

@[expose] public section

namespace Arborescent

open PowerSeries

section ExpS

variable {R : Type*} [Field R]

theorem hasSubst_of_zero {φ : R⟦X⟧} (h : constantCoeff φ = 0) : HasSubst φ :=
  .of_constantCoeff_zero' h

theorem constantCoeff_subst' {φ ψ : R⟦X⟧} (hψ : constantCoeff ψ = 0) :
    constantCoeff (φ.subst ψ) = constantCoeff φ :=
  constantCoeff_subst_of_constantCoeff_zero hψ φ

variable [Algebra ℚ R]

/-- `exp ∘ φ` for a power series `φ` without constant term. -/
noncomputable def expS (φ : R⟦X⟧) : R⟦X⟧ := (exp R).subst φ

theorem constantCoeff_expS {φ : R⟦X⟧} (h : constantCoeff φ = 0) :
    constantCoeff (expS φ) = 1 := by
  rw [expS, constantCoeff_subst' h, constantCoeff_exp]

theorem expS_ne_zero {φ : R⟦X⟧} (h : constantCoeff φ = 0) : expS φ ≠ 0 := by
  intro h0
  have := constantCoeff_expS h
  rw [h0, map_zero] at this
  exact zero_ne_one this

theorem derivative_expS {φ : R⟦X⟧} (h : constantCoeff φ = 0) :
    d⁄dX (expS φ) = expS φ * d⁄dX φ := by
  rw [expS, derivative_subst (hasSubst_of_zero h), derivative_exp]

variable [CharZero R]

/-- `exp ∘ φ` is determined by its logarithmic derivative. -/
theorem eq_expS {φ u : R⟦X⟧} (h : constantCoeff φ = 0) (hu : constantCoeff u = 1)
    (hd : d⁄dX u = u * d⁄dX φ) : u = expS φ := by
  have hne : constantCoeff (expS φ) ≠ 0 := by rw [constantCoeff_expS h]; exact one_ne_zero
  have h1 : u * (expS φ)⁻¹ = 1 := by
    refine derivative.ext ?_ ?_
    · rw [Derivation.leibniz, derivative_inv', derivative_expS h, hd]
      simp only [smul_eq_mul, Derivation.map_one_eq_zero]
      have h2 : expS φ * (expS φ)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hne
      linear_combination (-(u * d⁄dX φ * (expS φ)⁻¹)) * h2
    · rw [map_mul, hu, constantCoeff_inv, constantCoeff_expS h]
      simp
  calc u = u * (expS φ * (expS φ)⁻¹) := by rw [PowerSeries.mul_inv_cancel _ hne, mul_one]
    _ = expS φ * (u * (expS φ)⁻¹) := by ring
    _ = expS φ := by rw [h1, mul_one]

@[simp] theorem expS_zero : expS (0 : R⟦X⟧) = 1 := (eq_expS (by simp) (by simp) (by simp)).symm

theorem expS_add {φ ψ : R⟦X⟧} (hφ : constantCoeff φ = 0) (hψ : constantCoeff ψ = 0) :
    expS (φ + ψ) = expS φ * expS ψ := by
  refine (eq_expS (by rw [map_add, hφ, hψ, add_zero]) ?_ ?_).symm
  · rw [map_mul, constantCoeff_expS hφ, constantCoeff_expS hψ, one_mul]
  · rw [Derivation.leibniz, derivative_expS hφ, derivative_expS hψ, map_add]
    simp only [smul_eq_mul]
    ring

theorem expS_neg_mul {φ : R⟦X⟧} (hφ : constantCoeff φ = 0) : expS (-φ) * expS φ = 1 := by
  rw [← expS_add (by rw [map_neg, hφ, neg_zero]) hφ, neg_add_cancel, expS_zero]

theorem expS_injective {φ ψ : R⟦X⟧} (hφ : constantCoeff φ = 0) (hψ : constantCoeff ψ = 0)
    (h : expS φ = expS ψ) : φ = ψ := by
  refine derivative.ext ?_ (hφ.trans hψ.symm)
  have h1 := congrArg (d⁄dX) h
  rw [derivative_expS hφ, derivative_expS hψ, ← h] at h1
  exact mul_left_cancel₀ (expS_ne_zero hφ) h1

omit [CharZero R] in
theorem subst_expS {φ ψ : R⟦X⟧} (hφ : constantCoeff φ = 0) (hψ : constantCoeff ψ = 0) :
    (expS φ).subst ψ = expS (φ.subst ψ) :=
  subst_comp_subst_apply (hasSubst_of_zero hφ) (hasSubst_of_zero hψ) _

end ExpS

/-- Formal power series over `ℚ` that are tangent to the identity. -/
@[ext] structure TSeries where
  /-- The underlying power series. -/
  ser : ℚ⟦X⟧
  zero' : constantCoeff ser = 0
  one' : coeff 1 ser = 1

namespace TSeries

theorem hasSubst (φ : TSeries) : HasSubst φ.ser := hasSubst_of_zero φ.zero'

theorem coeff_one (φ : ℚ⟦X⟧) : coeff 1 φ = constantCoeff (d⁄dX φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
  simp

theorem isUnit (φ : TSeries) : IsUnit (coeff 1 φ.ser) := by rw [φ.one']; exact isUnit_one

/-- The product `φ ∘ ψ`. -/
noncomputable def comp (φ ψ : TSeries) : TSeries :=
  ⟨φ.ser.subst ψ.ser, by rw [constantCoeff_subst' ψ.zero', φ.zero'], by
    rw [coeff_one, derivative_subst ψ.hasSubst, map_mul, constantCoeff_subst' ψ.zero',
      ← coeff_one, ← coeff_one, φ.one', ψ.one', one_mul]⟩

/-- The sum `ψ · exp φ`. -/
noncomputable def mulExp (φ ψ : TSeries) : TSeries :=
  ⟨ψ.ser * expS φ.ser, by rw [map_mul, ψ.zero', zero_mul], by
    rw [coeff_one, Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul]
    rw [ψ.zero', constantCoeff_expS φ.zero', ← coeff_one, ← coeff_one, ψ.one']
    simp⟩

/-- The compositional inverse. -/
noncomputable def compInv (φ : TSeries) : TSeries :=
  ⟨φ.ser.substInvOfIsUnit φ.isUnit, constantCoeff_substInvOfIsUnit _ _, by
    rw [coeff_one_substInvOfIsUnit]
    simp [φ.one']⟩

noncomputable instance : Group TSeries :=
  @Group.ofLeftAxioms TSeries ⟨comp⟩ ⟨compInv⟩ ⟨⟨X, constantCoeff_X, coeff_one_X⟩⟩
    (fun _ ψ χ => TSeries.ext (subst_comp_subst_apply ψ.hasSubst χ.hasSubst _))
    (fun φ => TSeries.ext (subst_X φ.hasSubst))
    (fun φ => TSeries.ext (subst_substInvOfIsUnit_left φ.ser φ.zero' φ.isUnit))

theorem ser_one : (1 : TSeries).ser = X := rfl
theorem ser_mul (φ ψ : TSeries) : (φ * ψ).ser = φ.ser.subst ψ.ser := rfl

noncomputable instance : LcCoppice TSeries where
  add := mulExp
  right_distrib φ ψ χ := TSeries.ext <| by
    change (ψ.ser * expS φ.ser).subst χ.ser =
      ψ.ser.subst χ.ser * expS (φ.ser.subst χ.ser)
    rw [subst_mul χ.hasSubst, subst_expS φ.zero' χ.zero']
  add_left_comm φ ψ χ := TSeries.ext <| by
    change χ.ser * expS ψ.ser * expS φ.ser = χ.ser * expS φ.ser * expS ψ.ser
    ring

theorem ser_add (φ ψ : TSeries) : (φ + ψ).ser = ψ.ser * expS φ.ser := rfl

/-- The bracket `[α₁, …, αₖ]` is `X · exp (α₁ + ⋯ + αₖ)`. -/
theorem ser_bracket (m : Multiset TSeries) :
    constantCoeff (m.map ser).sum = 0 ∧ (bracket m).ser = X * expS (m.map ser).sum := by
  induction m using Multiset.induction with
  | empty => simp [bracket, ser_one]
  | cons a m ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨by rw [map_add, a.zero', h1, add_zero], ?_⟩
    rw [bracket, shift_cons, ser_add, ← bracket, h2, expS_add a.zero' h1]
    ring

theorem sum_eq_of_bracket_eq {α β : Multiset TSeries} (h : bracket α = bracket β) :
    (α.map ser).sum = (β.map ser).sum := by
  obtain ⟨h1, h2⟩ := ser_bracket α
  obtain ⟨h3, h4⟩ := ser_bracket β
  refine expS_injective h1 h3 (mul_left_cancel₀ X_ne_zero (a := (X : ℚ⟦X⟧)) ?_)
  rw [← h2, ← h4, h]

end TSeries

end Arborescent
