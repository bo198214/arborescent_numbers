module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Smooth.Field

/-!
# Extending derivations to fields of characteristic zero

Every derivation from a domain `A` of characteristic zero to a field `K ⊇ A` extends to `K`.  This
is a consequence of the formal smoothness of field extensions in characteristic zero.
-/

@[expose] public section

namespace Arborescent

/-- Field extensions in characteristic zero are formally smooth. -/
theorem formallySmooth_of_charZero (F K : Type*) [Field F] [Field K] [Algebra F K] [CharZero F] :
    Algebra.FormallySmooth F K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
  have := hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

/-- Field extensions of (the fraction field of) a domain of characteristic zero are formally
smooth. -/
theorem formallySmooth_of_domain (A K : Type*) [CommRing A] [Field K] [Algebra A K]
    [FaithfulSMul A K] [CharZero K] : Algebra.FormallySmooth A K := by
  have := IsDomain.of_faithfulSMul A K
  let := FractionRing.liftAlgebra A K
  have := FractionRing.isScalarTower_liftAlgebra A K
  have : CharZero (FractionRing A) := by
    refine ⟨fun m n h => ?_⟩
    have := congrArg (algebraMap (FractionRing A) K) h
    simpa using this
  have h1 : Algebra.FormallySmooth A (FractionRing A) :=
    .of_isLocalization (nonZeroDivisors A)
  have h2 := formallySmooth_of_charZero (FractionRing A) K
  exact .comp A (FractionRing A) K

/-- The dual numbers `K[ε]`, as a bare commutative ring. -/
def Dual (K : Type*) : Type _ := TrivSqZeroExt K K

namespace Dual

variable {K : Type*} [Field K]

instance : CommRing (Dual K) := inferInstanceAs (CommRing (TrivSqZeroExt K K))

/-- The dual number `a + b ε`. -/
def mk (a b : K) : Dual K := (a, b)

/-- The value part of a dual number. -/
def val : Dual K →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom

/-- The derivative part of a dual number. -/
def der (z : Dual K) : K := z.2

/-- The embedding `a ↦ a + 0 ε`. -/
def inl : K →+* Dual K := TrivSqZeroExt.inlHom K K

@[simp] theorem val_inl (a : K) : val (inl a) = a := rfl
@[simp] theorem der_inl (a : K) : der (inl a) = 0 := rfl
@[simp] theorem val_mk (a b : K) : val (mk a b) = a := rfl
omit [Field K] in
@[simp] theorem der_mk (a b : K) : der (mk a b) = b := rfl

@[ext] theorem ext {z w : Dual K} (h : val z = val w) (h' : der z = der w) : z = w :=
  Prod.ext h h'

theorem der_add (z w : Dual K) : der (z + w) = der z + der w := rfl
@[simp] theorem der_one : der (1 : Dual K) = 0 := rfl
@[simp] theorem der_zero : der (0 : Dual K) = 0 := rfl

theorem der_mul (z w : Dual K) : der (z * w) = val z * der w + val w * der z :=
  (TrivSqZeroExt.snd_mul z w).trans (congrArg₂ (· + ·) rfl (mul_comm _ _))

end Dual

/-- A homomorphism `A → K[ε]` over the inclusion `A → K` extends to a derivation of `K`. -/
theorem exists_derivation {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    [FaithfulSMul A K] [CharZero K] (ψ : A →+* Dual K)
    (hψ : ∀ a, Dual.val (ψ a) = algebraMap A K a) :
    ∃ D : Derivation ℚ K K, ∀ a, D (algebraMap A K a) = Dual.der (ψ a) := by
  have := formallySmooth_of_domain A K
  let : Algebra A (Dual K) := ψ.toAlgebra
  let g : Dual K →ₐ[A] K := { Dual.val with commutes' := hψ }
  have hg : Function.Surjective g := fun a => ⟨Dual.mk a 0, rfl⟩
  have hker : IsNilpotent (RingHom.ker (g : Dual K →+* K)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro z hz w hw
    have hz : Dual.val z = 0 := hz
    have hw : Dual.val w = 0 := hw
    rw [Ideal.mem_bot]
    ext
    · simp [hz]
    · simp [Dual.der_mul, hz, hw]
  let σ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A K) g hg hker
  have hσ : ∀ x, Dual.val (σ x) = x := fun x =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A K) g hg hker x
  let d : K →+ K :=
    { toFun := fun x => Dual.der (σ x)
      map_zero' := by simp
      map_add' := fun x y => by simp [Dual.der_add] }
  refine ⟨Derivation.mk' d.toRatLinearMap fun x y => ?_, fun a => ?_⟩
  · change Dual.der (σ (x * y)) = x * Dual.der (σ y) + y * Dual.der (σ x)
    rw [map_mul, Dual.der_mul, hσ, hσ]
  · change Dual.der (σ (algebraMap A K a)) = Dual.der (ψ a)
    rw [AlgHom.commutes]
    rfl

end Arborescent
