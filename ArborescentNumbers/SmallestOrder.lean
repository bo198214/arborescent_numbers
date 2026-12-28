module

public import ArborescentNumbers.UniformOrder

/-!
# The smallest order is not the uniform order

Let `h = 3∼ [2]` with `3 = [1, 1]`.  Then `[1, 2∼] < [h, h∼]` in the uniform order, because `1 ≤ h` or `1 ≤ h∼` at
each point.  We show that this is false in the smallest coppice order with `1 < 2`, in which `1` and `h` are not
comparable.  So the uniform order is not the smallest one (`FracTree.not_uniformIsSmallest`).

For the proof we construct a coppice order with `1 < 2` in which the inequality is false.  Let `gA` and `gB` be
continuous monotone functions `ℝ → ℝ` with nonnegative values, which need not be strictly monotone.  The trees
act on the points `(x, y, w)` of `ℝ³` such that

  `(r ⊕ s)(P) = s(P) + G(r(P))` with `G(x, y, w) = (gA x, gB y, gA x * gB y)`.

This action is monotone for the following order of the points: compare `x` and `y`, and if both are equal, compare
`w`.

We do not know whether `c ⊕ r < c ⊕ s` implies `r < s` in the smallest order.  The restricted
cancellation laws `IsCoppiceOrder.lt_of_add_le_add` and `IsCoppiceOrder.lt_of_add_le_add_of_lt` are true in each coppice
order, and `FracTree.smallestLt_bracket_four` is an application of the first one.
-/

@[expose] public section

open Filter

namespace Arborescent

/-- A continuous monotone function `ℝ → ℝ` with nonnegative values. -/
structure WeakModel where
  /-- the function -/
  g : ℝ → ℝ
  continuous : Continuous g
  monotone : Monotone g
  nonneg : ∀ x, 0 ≤ g x

namespace WeakModel

variable (m : WeakModel)

/-- The order automorphism `x ↦ h(x) + g(f(x))`. -/
noncomputable def add (f h : ℝ ≃o ℝ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun x => h x + m.g (f x))
    (fun _ _ hxy => add_lt_add_of_lt_of_le (h.strictMono hxy) (m.monotone (f.monotone hxy.le))) <| by
      refine (h.continuous.add (m.continuous.comp f.continuous)).surjective ?_ ?_
      · exact tendsto_atTop_mono (fun x => le_add_of_nonneg_right (m.nonneg _)) h.tendsto_atTop
      · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (m.g (f 0)) h.tendsto_atBot)
        filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
        exact add_le_add_right (m.monotone (f.monotone hx)) _

theorem add_apply (f h : ℝ ≃o ℝ) (x : ℝ) : m.add f h x = h x + m.g (f x) := rfl

end WeakModel

namespace Twist

/-- The points `(x, y, w)`. -/
abbrev Pt : Type := ℝ × ℝ × ℝ

/-- The bijections `(x, y, w) ↦ (a x, b y, w + c x y)`, where `a` and `b` are increasing. -/
def group : Subgroup (Equiv.Perm Pt) where
  carrier := {e | ∃ (a b : ℝ ≃o ℝ) (c : ℝ → ℝ → ℝ), ∀ x y w, e (x, y, w) = (a x, b y, w + c x y)}
  one_mem' := ⟨1, 1, fun _ _ => 0, fun x y w => by simp⟩
  mul_mem' := by
    rintro e f ⟨a, b, c, he⟩ ⟨a', b', c', hf⟩
    refine ⟨a * a', b * b', fun x y => c' x y + c (a' x) (b' y), fun x y w => ?_⟩
    rw [Equiv.Perm.mul_apply, hf, he, add_assoc]; rfl
  inv_mem' := by
    rintro e ⟨a, b, c, he⟩
    refine ⟨a⁻¹, b⁻¹, fun x y => -c (a⁻¹ x) (b⁻¹ y), fun x y w => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, he]
    simp

variable (A B : WeakModel)

/-- The increment `G(x, y, w) = (gA x, gB y, gA x * gB y)`. -/
def inc (P : Pt) : Pt := (A.g P.1, B.g P.2.1, A.g P.1 * B.g P.2.1)

/-- The group `Twist.group` with the addition that is given by `inc A B`. -/
def Fn (_ _ : WeakModel) : Type := group

instance : Group (Fn A B) := inferInstanceAs (Group group)

variable {A B}

/-- An element of the group as a function. -/
def app (f : Fn A B) (P : Pt) : Pt := f.1 P

theorem ext {f h : Fn A B} (H : ∀ P, app f P = app h P) : f = h := Subtype.ext (Equiv.ext H)

theorem bijective_add (f h : Fn A B) : Function.Bijective fun P => app h P + inc A B (app f P) := by
  obtain ⟨a, b, c, hf⟩ := f.2
  obtain ⟨a', b', c', hh⟩ := h.2
  have key : ∀ x y w, app h (x, y, w) + inc A B (app f (x, y, w)) =
      (A.add a a' x, B.add b b' y, w + (c' x y + A.g (a x) * B.g (b y))) := fun x y w => by
    rw [app, app, hf, hh, WeakModel.add_apply, WeakModel.add_apply, ← add_assoc]; rfl
  constructor
  · rintro ⟨x, y, w⟩ ⟨x', y', w'⟩ H
    simp only [key, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at H
    obtain ⟨rfl, rfl, H⟩ := H
    rw [add_right_cancel H]
  · rintro ⟨x, y, w⟩
    obtain ⟨x, rfl⟩ := (A.add a a').surjective x
    obtain ⟨y, rfl⟩ := (B.add b b').surjective y
    exact ⟨(x, y, w - (c' x y + A.g (a x) * B.g (b y))), by simp only [key, sub_add_cancel]⟩

noncomputable instance : Add (Fn A B) where
  add f h := ⟨Equiv.ofBijective _ (bijective_add f h), by
    obtain ⟨a, b, c, hf⟩ := f.2
    obtain ⟨a', b', c', hh⟩ := h.2
    refine ⟨A.add a a', B.add b b', fun x y => c' x y + A.g (a x) * B.g (b y), fun x y w => ?_⟩
    rw [Equiv.ofBijective_apply, app, app, hf, hh, WeakModel.add_apply, WeakModel.add_apply, ← add_assoc]; rfl⟩

theorem app_add (f h : Fn A B) (P : Pt) : app (f + h) P = app h P + inc A B (app f P) := rfl
theorem app_one (P : Pt) : app (1 : Fn A B) P = P := rfl
theorem app_mul (f h : Fn A B) (P : Pt) : app (f * h) P = app f (app h P) := rfl
theorem app_inv_self (f : Fn A B) (P : Pt) : app f⁻¹ (app f P) = P := Equiv.symm_apply_apply f.1 P
theorem app_self_inv (f : Fn A B) (P : Pt) : app f (app f⁻¹ P) = P := Equiv.apply_symm_apply f.1 P

noncomputable instance : LcCoppice (Fn A B) where
  right_distrib f h k := ext fun P => rfl
  add_left_comm f h k := ext fun P => by
    rw [app_add, app_add, app_add, app_add, add_right_comm]

/-- The order of the points: `x` and `y` decide, and if both are equal, then `w` decides. -/
def Le (P Q : Pt) : Prop := P.1 ≤ Q.1 ∧ P.2.1 ≤ Q.2.1 ∧ (P.1 = Q.1 → P.2.1 = Q.2.1 → P.2.2 ≤ Q.2.2)

theorem Le.trans {P Q R : Pt} (h : Le P Q) (h' : Le Q R) : Le P R := by
  refine ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun h1 h2 => ?_⟩
  have h3 : P.1 = Q.1 := le_antisymm h.1 (h1 ▸ h'.1)
  have h4 : P.2.1 = Q.2.1 := le_antisymm h.2.1 (h2 ▸ h'.2.1)
  exact (h.2.2 h3 h4).trans (h'.2.2 (h3 ▸ h1) (h4 ▸ h2))

theorem Le.add {P Q R S : Pt} (h : Le P Q) (h' : Le R S) : Le (P + R) (Q + S) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := h'
  refine ⟨add_le_add h1 h4, add_le_add h2 h5, fun h7 h8 => ?_⟩
  simp only [Prod.fst_add, Prod.snd_add] at h7 h8 ⊢
  exact add_le_add (h3 (by linarith) (by linarith)) (h6 (by linarith) (by linarith))

theorem Le.refl (P : Pt) : Le P P := ⟨le_rfl, le_rfl, fun _ _ => le_rfl⟩

theorem Le.inc {P Q : Pt} (h : Le P Q) : Le (inc A B P) (inc A B Q) :=
  ⟨A.monotone h.1, B.monotone h.2.1, fun h1 h2 => by
    simp only [Twist.inc] at h1 h2 ⊢
    rw [h1, h2]⟩

theorem zero_le_inc (P : Pt) : Le 0 (inc A B P) :=
  ⟨A.nonneg _, B.nonneg _, fun _ _ => mul_nonneg (A.nonneg _) (B.nonneg _)⟩

theorem Le.app {P Q : Pt} (h : Le P Q) (f : Fn A B) : Le (app f P) (app f Q) := by
  obtain ⟨a, b, c, hf⟩ := f.2
  obtain ⟨x, y, w⟩ := P
  obtain ⟨x', y', w'⟩ := Q
  rw [Twist.app, Twist.app, hf, hf]
  refine ⟨a.monotone h.1, b.monotone h.2.1, fun h1 h2 => ?_⟩
  simp only [EmbeddingLike.apply_eq_iff_eq] at h1 h2
  subst h1 h2
  exact add_le_add_left (h.2.2 rfl rfl) _

variable (A B)

/-- The function of a fractional tree. -/
noncomputable def fn (r : FracTree) (P : Pt) : Pt := app (FracTree.lift (Fn A B) r) P

theorem fn_one (P : Pt) : fn A B 1 P = P := by rw [fn, CoppiceHom.map_one, app_one]
theorem fn_add (r s : FracTree) (P : Pt) : fn A B (r + s) P = fn A B s P + inc A B (fn A B r P) := by
  rw [fn, CoppiceHom.map_add, app_add]; rfl
theorem fn_mul (r s : FracTree) (P : Pt) : fn A B (r * s) P = fn A B r (fn A B s P) := by
  rw [fn, CoppiceHom.map_mul, app_mul]; rfl
theorem fn_inv {r : FracTree} {P Q : Pt} (h : fn A B r Q = P) : fn A B r⁻¹ P = Q := by
  rw [← h, fn, fn, CoppiceHom.map_inv, app_inv_self]

/-- The order on `F` that is given by two monotone functions. -/
def Lt (r s : FracTree) : Prop := FracTree.UniformLt r s ∧ ∀ P, Le (fn A B r P) (fn A B s P)

theorem isCoppiceOrder_lt : IsCoppiceOrder (Lt A B) where
  irrefl a h := FracTree.isCoppiceOrder_uniformLt.irrefl a h.1
  trans a b c h h' := ⟨FracTree.isCoppiceOrder_uniformLt.trans a b c h.1 h'.1, fun P => (h.2 P).trans (h'.2 P)⟩
  add_left c a b h := ⟨FracTree.isCoppiceOrder_uniformLt.add_left c a b h.1, fun P => by
    rw [fn_add, fn_add]; exact (h.2 P).add (.refl _)⟩
  add_right c a b h := ⟨FracTree.isCoppiceOrder_uniformLt.add_right c a b h.1, fun P => by
    rw [fn_add, fn_add]; exact (Le.refl _).add (h.2 P).inc⟩
  mul_left c a b h := ⟨FracTree.isCoppiceOrder_uniformLt.mul_left c a b h.1, fun P => by
    rw [fn_mul, fn_mul]; exact (h.2 P).app _⟩
  mul_right c a b h := ⟨FracTree.isCoppiceOrder_uniformLt.mul_right c a b h.1, fun P => by
    rw [fn_mul, fn_mul]; exact h.2 _⟩

theorem one_lt_two : Lt A B 1 (1 + 1) :=
  ⟨FracTree.one_uniformLt_two, fun P => by
    rw [fn_add]; simpa using (Le.refl (fn A B 1 P)).add (zero_le_inc (A := A) (B := B) (fn A B 1 P))⟩

/-- The first function: `2` for `x ≤ -1`, `3` for `0 ≤ x ≤ 3`, and `g 4 = 5`. -/
noncomputable def gA : WeakModel where
  g x := 2 + max 0 (min 1 (x + 1)) + 2 * max 0 (x - 3)
  continuous := by fun_prop
  monotone x y h := by dsimp only; gcongr
  nonneg x := by positivity

/-- The second function: `3` for `x ≤ -1`, `4` for `0 ≤ x ≤ 1`, and `9` for `2 ≤ x`. -/
noncomputable def gB : WeakModel where
  g x := 3 + max 0 (min 1 (x + 1)) + 5 * max 0 (min 1 (x - 1))
  continuous := by fun_prop
  monotone x y h := by dsimp only; gcongr
  nonneg x := by positivity

end Twist

namespace FracTree

/-- The tree `h = 3∼ [2]`. -/
def crossTree : FracTree := (1 + (1 + 1))⁻¹ * ((1 + 1) + 1)

/-- `2∼ < h` and `2∼ < h∼` -/
theorem inv_two_smallestLt_crossTree :
    SmallestLt (1 + 1)⁻¹ crossTree ∧ SmallestLt (1 + 1)⁻¹ crossTree⁻¹ := by
  have hO := isCoppiceOrder_smallestLt
  have hinv : ∀ {a b : FracTree}, SmallestLt a b → SmallestLt b⁻¹ a⁻¹ := fun {a b} h => by
    simpa using hO.mul_right b⁻¹ _ _ (hO.mul_left a⁻¹ _ _ h)
  rw [crossTree]
  set t : FracTree := 1 + 1 with ht
  have h12 : SmallestLt 1 t := one_smallestLt_two
  constructor
  · -- `3 < [2] 2`, because `1 < 2 · 2`
    have h1 : SmallestLt (1 + t) ((t + 1) * t) := by
      rw [add_mul, one_mul]
      have := hO.mul_right t _ _ h12
      rw [one_mul] at this
      exact hO.add_right _ _ _ (hO.trans _ _ _ h12 this)
    have := hinv (hO.mul_left (t + 1)⁻¹ _ _ h1)
    rwa [inv_mul_cancel_left, mul_inv_rev, inv_inv] at this
  · -- `[2] < 3 · 2`, because `1 < 2 ⊕ 2`
    have h1 : SmallestLt (t + 1) ((1 + t) * t) := by
      rw [add_mul, one_mul]
      refine hO.add_left _ _ _ ?_
      have := hO.mul_right t _ _ h12
      rw [one_mul] at this
      exact hO.trans _ _ _ h12 this
    have := hinv (hO.mul_left (1 + t)⁻¹ _ _ h1)
    rwa [inv_mul_cancel_left] at this

/-- `[1, 2∼] < [h, h∼]` in the uniform order. -/
theorem uniformLt_crossTree :
    UniformLt (1 + ((1 + 1)⁻¹ + 1)) (crossTree + (crossTree⁻¹ + 1)) := fun m x => by
  obtain ⟨h1, h2⟩ := inv_two_smallestLt_crossTree
  have h1 := m.strictMono (h1.uniformLt m x)
  have h2 := m.strictMono (h2.uniformLt m x)
  simp only [Model.fn_add _ crossTree, Model.fn_add _ crossTree⁻¹, Model.fn_add _ 1 ((1 + 1)⁻¹ + 1),
    Model.fn_add _ (1 + 1)⁻¹, Model.fn_one]
  rcases le_total x (m.fn crossTree x) with h | h
  · have := m.strictMono.monotone h
    linarith
  · have h3 := (m.fn crossTree⁻¹).strictMono.monotone h
    rw [← Model.fn_mul, inv_mul_cancel, Model.fn_one] at h3
    have := m.strictMono.monotone h3
    linarith

/-- `[1, 2∼] < [h, h∼]` is false in the smallest order. -/
theorem not_smallestLt_crossTree :
    ¬ SmallestLt (1 + ((1 + 1)⁻¹ + 1)) (crossTree + (crossTree⁻¹ + 1)) := by
  intro H
  have H := (H _ (Twist.isCoppiceOrder_lt Twist.gA Twist.gB) (Twist.one_lt_two _ _)).2 0
  -- the values of the trees at the point `0`
  have h2 : Twist.fn Twist.gA Twist.gB (1 + 1)⁻¹ 0 = (-2, -3, -6) := by
    refine Twist.fn_inv _ _ ?_
    simp only [Twist.fn_add, Twist.fn_one, Twist.inc, Twist.gA, Twist.gB]
    norm_num
  have h3 : Twist.fn Twist.gA Twist.gB crossTree 0 = (-1, 1, 11) := by
    rw [crossTree, Twist.fn_mul]
    refine Twist.fn_inv _ _ ?_
    simp only [Twist.fn_add, Twist.fn_one, Twist.inc, Twist.gA, Twist.gB]
    norm_num
  have h4 : Twist.fn Twist.gA Twist.gB crossTree⁻¹ 0 = (1, -1, -21) := by
    rw [crossTree, mul_inv_rev, inv_inv, Twist.fn_mul]
    refine Twist.fn_inv _ _ ?_
    simp only [Twist.fn_add, Twist.fn_one, Twist.inc, Twist.gA, Twist.gB]
    norm_num
  simp only [Twist.fn_add _ _ crossTree, Twist.fn_add _ _ crossTree⁻¹, Twist.fn_add _ _ 1 ((1 + 1)⁻¹ + 1),
    Twist.fn_add _ _ (1 + 1)⁻¹, Twist.fn_one, h2, h3, h4] at H
  -- `(5, 7, 18) ≤ (5, 7, 17)` is false
  simp only [Twist.inc, Twist.gA, Twist.gB, Twist.Le] at H
  norm_num at H

/-- **The uniform order is not the smallest coppice order with `1 < 2`.** -/
theorem not_uniformIsSmallest : ¬ UniformIsSmallest :=
  fun h => not_smallestLt_crossTree (h _ _ uniformLt_crossTree)

/-- `[1, 2∼] < [h, h∼]` in each linear coppice order with `1 < 2`, because `1 ≤ h` or `h ≤ 1`.  So the smallest order is
not the intersection of the linear ones. -/
theorem crossTree_of_isLinearCoppiceOrder {R : FracTree → FracTree → Prop} (hR : IsLinearCoppiceOrder R)
    (h12 : R 1 (1 + 1)) : R (1 + ((1 + 1)⁻¹ + 1)) (crossTree + (crossTree⁻¹ + 1)) := by
  have hO := hR.toIsCoppiceOrder
  have h1 := inv_two_smallestLt_crossTree.1 R hO h12
  have h2 := inv_two_smallestLt_crossTree.2 R hO h12
  rcases hR.trichotomous 1 crossTree with h | h | h
  · exact hO.trans _ _ _ (hO.add_right _ _ _ h) (hO.add_left _ _ _ (hO.add_right _ _ _ h2))
  · rw [← h] at h2 ⊢
    exact hO.add_left _ _ _ (hO.add_right _ _ _ h2)
  · have h3 : R 1 crossTree⁻¹ := by simpa using hO.mul_left crossTree⁻¹ _ _ h
    rw [LcCoppice.add_left_comm]
    exact hO.trans _ _ _ (hO.add_right _ _ _ h1) (hO.add_left _ _ _ (hO.add_right _ _ _ h3))

/-- With `a = 2∼ [1, 4]` and `b = 2∼ (a ⊕ 2)` we have `[4] < [a, b]` in the smallest order.  Here `1 ⊕ [4] < 1 ⊕ [a, b]`
is easy, but this does not help, because it is not known whether summands can be cancelled in the smallest order.  The
proof uses `z = a ⊕ (2 p ⊕ p)` with `p = 4∼ a`.  Then `[4] < z < [2, a] < [a, b]`. -/
theorem smallestLt_bracket_four :
    let t : FracTree := 1 + 1
    let a := t⁻¹ * (1 + (t * t + 1))
    let b := t⁻¹ * (a + t)
    SmallestLt (t * t + 1) (a + (b + 1)) := by
  intro t a b
  have hO := isCoppiceOrder_smallestLt
  have h12 : SmallestLt 1 t := one_smallestLt_two
  have h24 : SmallestLt t (t * t) := by simpa using hO.mul_right t _ _ h12
  have htt : ∀ x : FracTree, t * x = x + x := fun x => by rw [add_mul, one_mul]
  have h2a : SmallestLt t a := by
    have : SmallestLt (t * t) (1 + (t * t + 1)) := by
      nth_rw 1 [htt t]
      change SmallestLt (t + (1 + 1)) _
      rw [LcCoppice.add_left_comm]
      exact hO.add_left _ _ _ (hO.add_right _ _ _ h24)
    simpa [a, mul_assoc] using hO.mul_left t⁻¹ _ _ this
  have h1t : SmallestLt 1 (t + 1) := hO.trans _ _ _ h12 (hO.add_right _ _ _ h12)
  have ha4 : SmallestLt a (t * t) := by
    have : SmallestLt (1 + (t * t + 1)) (t * (t * t)) := by
      rw [htt (t * t)]
      nth_rw 3 [htt t]
      change SmallestLt _ (t * t + (t + (1 + 1)))
      rw [LcCoppice.add_left_comm t, LcCoppice.add_left_comm (t * t) 1]
      exact hO.add_left _ _ _ (hO.add_left _ _ _ h1t)
    simpa [a, mul_assoc] using hO.mul_left t⁻¹ _ _ this
  have h2b : SmallestLt t b := by
    have : SmallestLt (t * t) (a + t) := by
      rw [htt t]; exact hO.add_right _ _ _ h2a
    simpa [b, mul_assoc] using hO.mul_left t⁻¹ _ _ this
  obtain ⟨p, hp⟩ : ∃ p, a = t * t * p := ⟨(t * t)⁻¹ * a, (mul_inv_cancel_left _ _).symm⟩
  have hp1 : SmallestLt p 1 := by
    have := hO.mul_left (t * t)⁻¹ _ _ ha4
    rwa [hp, inv_mul_cancel_left, inv_mul_cancel] at this
  -- `[4] < z`
  have h1 : SmallestLt (t * t + 1) (a + (t * p + p)) := by
    refine hO.lt_of_add_le_add (w := 1) (v := p) (.inl ?_) ?_
    · symm
      have h3 : t * a = 1 + (t * t + 1) := by simp [a]
      rw [← h3, htt a]
      nth_rw 3 [hp]
      rw [mul_assoc, htt (t * p)]
      nth_rw 3 [htt p]
      rw [LcCoppice.add_left_comm p a, LcCoppice.add_left_comm p (t * p)]
    · rw [inv_one, one_mul, add_mul, one_mul, ← hp]
      refine hO.add_left _ _ _ ?_
      have := hO.mul_right p _ _ h1t
      rwa [add_mul, one_mul] at this
  -- `z < [2, a]`
  have h2 : SmallestLt (a + (t * p + p)) (a + (t + 1)) := by
    refine hO.add_left _ _ _ (hO.trans _ _ _ (hO.add_left _ _ _ hp1) (hO.add_right _ _ _ ?_))
    simpa using hO.mul_left t _ _ hp1
  exact hO.trans _ _ _ h1 (hO.trans _ _ _ h2 (hO.add_left _ _ _ (hO.add_right _ _ _ h2b)))

end FracTree

end Arborescent
