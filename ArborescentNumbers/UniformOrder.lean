module

public import ArborescentNumbers.OrderAtInfinity

/-!
# The uniform order and the smallest order

Let `g : ℝ → ℝ` be a strictly increasing continuous function with positive values.  The order automorphisms
of `ℝ` form a left-commutative coppice with the addition `(f ⊕ h)(x) = h(x) + g(f(x))` and the composition as
multiplication.  So each fractional tree is a function `ℝ → ℝ`, for each choice of `g`.  For `g = exp` these
are the power-inverse-iterated functions in the coordinate `log (log x)`.

* `FracTree.UniformLt r s`: the function of `r` is less than the function of `s`, for all `g` and at all points.
  This is a coppice order with `1 < 2`.
* `FracTree.SmallestLt`: the smallest coppice order on `F` with `1 < 2`.  It is contained in the uniform order.
  `UniformIsSmallest` is the statement that the two orders are equal.  It is false; see `SmallestOrder.lean`.

The uniform order is decidable; see `DecideUniform.lean`.
-/

@[expose] public section

open Filter Real

namespace Arborescent

/-- A strictly increasing continuous function `ℝ → ℝ` with positive values. -/
structure Model where
  /-- the function -/
  g : ℝ → ℝ
  continuous : Continuous g
  strictMono : StrictMono g
  pos : ∀ x, 0 < g x

namespace Model

/-- The order automorphisms of `ℝ`, with the addition that is given by `g`. -/
def Fn (_ : Model) : Type := ℝ ≃o ℝ

variable (m : Model)

instance : Group m.Fn := inferInstanceAs (Group (ℝ ≃o ℝ))
instance : FunLike m.Fn ℝ ℝ := inferInstanceAs (FunLike (ℝ ≃o ℝ) ℝ ℝ)

variable {m}

theorem Fn.strictMono (f : m.Fn) : StrictMono f := OrderIso.strictMono (α := ℝ) (β := ℝ) f

theorem Fn.surjective_add (f h : m.Fn) : Function.Surjective fun x => h x + m.g (f x) := by
  have hf : Continuous f := OrderIso.continuous (α := ℝ) (β := ℝ) f
  have hh : Continuous h := OrderIso.continuous (α := ℝ) (β := ℝ) h
  refine (hh.add (m.continuous.comp hf)).surjective ?_ ?_
  · exact tendsto_atTop_mono (fun x => le_add_of_nonneg_right (m.pos _).le)
      (OrderIso.tendsto_atTop (α := ℝ) (β := ℝ) h)
  · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (m.g (f 0))
      (OrderIso.tendsto_atBot (α := ℝ) (β := ℝ) h))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact add_le_add_right (m.strictMono.monotone (f.strictMono.monotone hx)) _

noncomputable instance : Add m.Fn where
  add f h := StrictMono.orderIsoOfSurjective (fun x => h x + m.g (f x))
    (fun _ _ hxy => add_lt_add (h.strictMono hxy) (m.strictMono (f.strictMono hxy))) (f.surjective_add h)

theorem add_apply (f h : m.Fn) (x : ℝ) : (f + h) x = h x + m.g (f x) := rfl
theorem one_apply (x : ℝ) : (1 : m.Fn) x = x := rfl
theorem mul_apply (f h : m.Fn) (x : ℝ) : (f * h) x = f (h x) := rfl
theorem inv_apply_self (f : m.Fn) (x : ℝ) : f⁻¹ (f x) = x := OrderIso.symm_apply_apply (α := ℝ) (β := ℝ) f x
theorem apply_inv_self (f : m.Fn) (x : ℝ) : f (f⁻¹ x) = x := OrderIso.apply_symm_apply (α := ℝ) (β := ℝ) f x

noncomputable instance : LcCoppice m.Fn where
  right_distrib f h k := DFunLike.ext _ _ fun x => rfl
  add_left_comm f h k := DFunLike.ext _ _ fun x => by
    rw [add_apply, add_apply, add_apply, add_apply]; ring

variable (m)

/-- The function of a fractional tree. -/
noncomputable def fn (r : FracTree) : m.Fn := FracTree.lift m.Fn r

theorem fn_one (x : ℝ) : m.fn 1 x = x := by rw [fn, CoppiceHom.map_one, one_apply]
theorem fn_add (r s : FracTree) (x : ℝ) : m.fn (r + s) x = m.fn s x + m.g (m.fn r x) := by
  rw [fn, CoppiceHom.map_add, add_apply]; rfl
theorem fn_mul (r s : FracTree) (x : ℝ) : m.fn (r * s) x = m.fn r (m.fn s x) := by
  rw [fn, CoppiceHom.map_mul, mul_apply]; rfl
theorem fn_inv_eq_iff (r : FracTree) (x y : ℝ) : m.fn r⁻¹ x = y ↔ x = m.fn r y := by
  rw [fn, CoppiceHom.map_inv]
  constructor
  · rintro rfl; exact (apply_inv_self _ _).symm
  · rintro rfl; exact inv_apply_self _ _

/-- The function `g(x + c)`. -/
def shift (c : ℝ) : Model where
  g x := m.g (x + c)
  continuous := m.continuous.comp (continuous_id.add continuous_const)
  strictMono _ _ h := m.strictMono (add_lt_add_left h c)
  pos _ := m.pos _

/-- A shift of `g` shifts all functions.  So it is enough to know all functions at the point `0`. -/
theorem fn_shift (c : ℝ) (r : FracTree) (x : ℝ) : (m.shift c).fn r x = m.fn r (x + c) - c := by
  induction r using FracTree.induction generalizing x with
  | one => rw [fn_one, fn_one]; ring
  | add r s hr hs =>
    rw [fn_add, fn_add, hr, hs]
    change _ + m.g (_ - c + c) = _
    rw [sub_add_cancel]; ring
  | mul r s hr hs => rw [fn_mul, fn_mul, hs, hr, sub_add_cancel]
  | inv r hr =>
    rw [fn_inv_eq_iff, hr, sub_add_cancel]
    have := (m.fn_inv_eq_iff r (x + c) _).mp rfl
    linarith

/-- The exponential function. -/
noncomputable def exp : Model := ⟨Real.exp, continuous_exp, exp_strictMono, exp_pos⟩

/-- For `g = exp` the functions of `F` are the power-inverse-iterated functions, in another coordinate. -/
theorem fn_exp (r : FracTree) (x : R1) : exp.fn r (log (log x)) = log (log (toPowInvFun r x)) := by
  have key : ∀ y : R1, 0 < log (y : ℝ) := fun y => log_pos y.2
  induction r using FracTree.induction generalizing x with
  | one => rw [fn_one, CoppiceHom.map_one, PowInvFun.one_apply]
  | add r s hr hs =>
    rw [fn_add, hr, hs, CoppiceHom.map_add, PowInvFun.add_apply, log_rpow (one_pos.trans (toPowInvFun s x).2),
      log_mul (key _ |>.trans_le (log_le_self (one_pos.trans (toPowInvFun r x).2).le)).ne' (key _).ne']
    change _ + Real.exp _ = _
    rw [exp_log (key _), add_comm]
  | mul r s hr hs => rw [fn_mul, hs, hr, CoppiceHom.map_mul, PowInvFun.mul_apply]
  | inv r hr => rw [fn_inv_eq_iff, hr, CoppiceHom.map_inv, PowInvFun.apply_inv_self]

/-- Finitely many increasing positive values can be prescribed. -/
theorem exists_eq (l : List (ℝ × ℝ)) (hl : l.Pairwise fun a b => a.1 < b.1 ∧ a.2 < b.2)
    (hp : ∀ a ∈ l, 0 < a.2) : ∃ m : Model, ∀ a ∈ l, m.g a.1 = a.2 := by
  -- the exponential function through two points
  have key : ∀ a : ℝ × ℝ, 0 < a.2 → ∀ c : ℝ, 0 < c → StrictMono fun x => a.2 * Real.exp (c * (x - a.1)) := by
    intro a ha c hc x y hxy
    have : c * (x - a.1) < c * (y - a.1) := by nlinarith
    exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr this) ha
  induction l with
  | nil => exact ⟨exp, by simp⟩
  | cons a l ih =>
    have ha := hp a (by simp)
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hl
    obtain ⟨m, hm⟩ := ih h2 fun b hb => hp b (by simp [hb])
    cases l with
    | nil =>
      refine ⟨⟨fun x => a.2 * Real.exp (1 * (x - a.1)), by fun_prop, key a ha 1 one_pos,
        fun x => mul_pos ha (exp_pos _)⟩, fun b hb => ?_⟩
      rw [List.mem_singleton] at hb
      simp [hb]
    | cons b l =>
      obtain ⟨hb1, hb2⟩ := h1 b (by simp)
      set c := log (b.2 / a.2) / (b.1 - a.1)
      have hc : 0 < c := div_pos (log_pos ((one_lt_div ha).mpr hb2)) (sub_pos.mpr hb1)
      set f : ℝ → ℝ := fun x => a.2 * Real.exp (c * (x - a.1)) with hf
      have hfm : StrictMono f := key a ha c hc
      have hfb : f b.1 = m.g b.1 := by
        have : b.1 - a.1 ≠ 0 := (sub_pos.mpr hb1).ne'
        rw [hm b (by simp), hf]
        simp only [c]
        rw [div_mul_cancel₀ _ this, exp_log (div_pos (ha.trans hb2) ha)]
        field_simp
      refine ⟨⟨fun x => if x ≤ b.1 then f x else m.g x, ?_, ?_, ?_⟩, ?_⟩
      · exact Continuous.if_le (by fun_prop) m.continuous continuous_id continuous_const
          fun x hx => by rw [show x = b.1 from hx, hfb]
      · intro x y hxy
        dsimp only
        split_ifs with hx hy hy
        · exact hfm hxy
        · calc f x ≤ f b.1 := hfm.monotone hx
            _ = m.g b.1 := hfb
            _ < m.g y := m.strictMono (not_le.mp hy)
        · exact absurd (hxy.le.trans hy) hx
        · exact m.strictMono hxy
      · intro x
        split_ifs
        · exact mul_pos ha (exp_pos _)
        · exact m.pos x
      · intro d hd
        dsimp only
        rcases List.mem_cons.mp hd with rfl | hd
        · rw [ite_eq_left hb1.le, hf]; simp
        · rcases List.mem_cons.mp hd with rfl | hd'
          · rw [ite_eq_left le_rfl, hfb, hm d hd]
          · rw [ite_eq_right (not_le.mpr ((List.pairwise_cons.mp h2).1 d hd').1), hm d hd]

end Model

namespace FracTree

/-- The **uniform order** on `F`: the function of `r` is less than the function of `s` at all points, for all
strictly increasing continuous functions `g` with positive values. -/
def UniformLt (r s : FracTree) : Prop := ∀ (m : Model) (x : ℝ), m.fn r x < m.fn s x

theorem uniformLt_iff (r s : FracTree) : UniformLt r s ↔ ∀ m : Model, m.fn r 0 < m.fn s 0 := by
  refine ⟨fun h m => h m 0, fun h m x => ?_⟩
  have := h (m.shift x)
  rw [Model.fn_shift, Model.fn_shift, zero_add] at this
  linarith

/-- The uniform order is a coppice order. -/
theorem isCoppiceOrder_uniformLt : IsCoppiceOrder UniformLt where
  irrefl _ h := lt_irrefl _ (h .exp 0)
  trans _ _ _ h h' m x := (h m x).trans (h' m x)
  add_left c a b h m x := by
    rw [Model.fn_add, Model.fn_add]; exact add_lt_add_left (h m x) _
  add_right c a b h m x := by
    rw [Model.fn_add, Model.fn_add]; exact add_lt_add_right (m.strictMono (h m x)) _
  mul_left c a b h m x := by
    rw [Model.fn_mul, Model.fn_mul]; exact (m.fn c).strictMono (h m x)
  mul_right c a b h m x := by
    rw [Model.fn_mul, Model.fn_mul]; exact h m _

theorem one_uniformLt_two : UniformLt 1 (1 + 1) := fun m x => by
  rw [Model.fn_add]; exact lt_add_of_pos_right _ (m.pos _)

/-- If `r` is less than `s` in the uniform order, then this holds for the power-inverse-iterated functions at
all points. -/
theorem UniformLt.toPowInvFun_lt {r s : FracTree} (h : UniformLt r s) (x : R1) :
    toPowInvFun r x < toPowInvFun s x := by
  have := h .exp (log (log x))
  rw [Model.fn_exp, Model.fn_exp] at this
  have h1 : ∀ y : R1, 0 < log (y : ℝ) := fun y => log_pos y.2
  exact (log_lt_log_iff (one_pos.trans (toPowInvFun r x).2) (one_pos.trans (toPowInvFun s x).2)).mp
    ((log_lt_log_iff (h1 _) (h1 _)).mp this)

theorem UniformLt.ltAtOne {r s : FracTree} (h : UniformLt r s) : LtAtOne r s :=
  ⟨1, one_pos, fun x _ => h.toPowInvFun_lt x⟩

theorem UniformLt.ltAtInfty {r s : FracTree} (h : UniformLt r s) : LtAtInfty r s :=
  ⟨1, fun x _ => h.toPowInvFun_lt x⟩

/-- In the uniform order a summand can be cancelled. -/
theorem uniformLt_add_left_iff (c a b : FracTree) : UniformLt (c + a) (c + b) ↔ UniformLt a b := by
  refine ⟨fun h m x => ?_, isCoppiceOrder_uniformLt.add_left c a b⟩
  have := h m x
  rw [Model.fn_add, Model.fn_add] at this
  exact lt_of_add_lt_add_right this

theorem uniformLt_add_right_iff (c a b : FracTree) : UniformLt (a + c) (b + c) ↔ UniformLt a b := by
  refine ⟨fun h m x => ?_, isCoppiceOrder_uniformLt.add_right c a b⟩
  have := h m x
  rw [Model.fn_add, Model.fn_add] at this
  exact m.strictMono.lt_iff_lt.mp (lt_of_add_lt_add_left this)

/-- Fractional trees with the same functions are equal. -/
theorem eq_of_forall_fn_eq {r s : FracTree} (h : ∀ m : Model, m.fn r 0 = m.fn s 0) : r = s := by
  refine toPowInvFun_injective (DFunLike.ext _ _ fun x => ?_)
  have := h (Model.exp.shift (log (log x)))
  rw [Model.fn_shift, Model.fn_shift, zero_add, Model.fn_exp, Model.fn_exp, sub_left_inj] at this
  have h1 : ∀ y : R1, 0 < log (y : ℝ) := fun y => log_pos y.2
  exact Subtype.ext (log_injOn_pos (one_pos.trans (toPowInvFun r x).2) (one_pos.trans (toPowInvFun s x).2)
    (log_injOn_pos (h1 _) (h1 _) this))

/-- The **smallest coppice order** on `F` with `1 < 2`. -/
def SmallestLt (r s : FracTree) : Prop :=
  ∀ R : FracTree → FracTree → Prop, IsCoppiceOrder R → R 1 (1 + 1) → R r s

theorem isCoppiceOrder_smallestLt : IsCoppiceOrder SmallestLt where
  irrefl a h := isCoppiceOrder_uniformLt.irrefl a (h _ isCoppiceOrder_uniformLt one_uniformLt_two)
  trans _ _ _ h h' R hR h2 := hR.trans _ _ _ (h R hR h2) (h' R hR h2)
  add_left _ _ _ h R hR h2 := hR.add_left _ _ _ (h R hR h2)
  add_right _ _ _ h R hR h2 := hR.add_right _ _ _ (h R hR h2)
  mul_left _ _ _ h R hR h2 := hR.mul_left _ _ _ (h R hR h2)
  mul_right _ _ _ h R hR h2 := hR.mul_right _ _ _ (h R hR h2)

theorem one_smallestLt_two : SmallestLt 1 (1 + 1) := fun _ _ h => h

/-- The smallest order is contained in the uniform order. -/
theorem SmallestLt.uniformLt {r s : FracTree} (h : SmallestLt r s) : UniformLt r s :=
  h _ isCoppiceOrder_uniformLt one_uniformLt_two

/-- Adding a tree on the left makes a tree greater, in each coppice order with `1 < 2`. -/
theorem smallestLt_add (b y : FracTree) : SmallestLt y (b + y) := by
  have hO := isCoppiceOrder_smallestLt
  -- the powers of `2`
  set two : FracTree := 1 + 1 with htwo
  have hdbl : ∀ x : FracTree, two * x = x + x := fun x => by rw [htwo, add_mul, one_mul]
  have hpow : ∀ n : ℕ, SmallestLt (two ^ n) (two ^ (n + 1)) := fun n => by
    have := hO.mul_right (two ^ n) _ _ one_smallestLt_two
    rwa [one_mul, ← pow_succ'] at this
  have hinv : ∀ {a b : FracTree}, SmallestLt a b → SmallestLt b⁻¹ a⁻¹ := fun {a b} h => by
    simpa using hO.mul_right b⁻¹ _ _ (hO.mul_left a⁻¹ _ _ h)
  -- each tree lies between two powers of `2`
  have hbound : ∀ b : FracTree, ∃ n : ℕ, SmallestLt b (two ^ n) ∧ SmallestLt b⁻¹ (two ^ n) := by
    have up : ∀ (a : FracTree) (n k : ℕ), SmallestLt a (two ^ n) → SmallestLt a (two ^ (n + k)) := by
      intro a n k h
      induction k with
      | zero => exact h
      | succ k ih => exact hO.trans _ _ _ ih (hpow _)
    intro b
    induction b using FracTree.induction with
    | one => exact ⟨1, by simpa using one_smallestLt_two, by simpa using one_smallestLt_two⟩
    | add r s hr hs =>
      obtain ⟨n, h1, h2⟩ := hr
      obtain ⟨k, h3, h4⟩ := hs
      have h5 := up _ n k h1
      have h6 := up _ k n h3
      have h7 := up _ n k h2
      have h8 := up _ k n h4
      rw [add_comm k n] at h6 h8
      refine ⟨n + k + 1, ?_, ?_⟩
      · rw [pow_succ', hdbl]
        exact hO.trans _ _ _ (hO.add_right _ _ _ h5) (hO.add_left _ _ _ h6)
      · -- `2⁻ⁿ < 2⁻ⁿ + 2⁻ⁿ < r + s`
        have h9 := hinv h7
        have h10 := hinv h8
        rw [inv_inv] at h9 h10
        have h11 : SmallestLt (two ^ (n + k))⁻¹ (r + s) := by
          have h12 := hO.mul_right (two ^ (n + k))⁻¹ _ _ one_smallestLt_two
          rw [one_mul, ← htwo, hdbl] at h12
          exact hO.trans _ _ _ h12 (hO.trans _ _ _ (hO.add_right _ _ _ h9) (hO.add_left _ _ _ h10))
        have h13 := hinv h11
        rw [inv_inv] at h13
        exact hO.trans _ _ _ h13 (hpow _)
    | mul r s hr hs =>
      obtain ⟨n, h1, h2⟩ := hr
      obtain ⟨k, h3, h4⟩ := hs
      refine ⟨n + k, ?_, ?_⟩
      · rw [pow_add]
        exact hO.trans _ _ _ (hO.mul_right _ _ _ h1) (hO.mul_left _ _ _ h3)
      · rw [mul_inv_rev, add_comm, pow_add]
        exact hO.trans _ _ _ (hO.mul_right _ _ _ h4) (hO.mul_left _ _ _ h2)
    | inv r hr =>
      obtain ⟨n, h1, h2⟩ := hr
      exact ⟨n, h2, by rwa [inv_inv]⟩
  -- `2ⁿ < 1 + 2ⁿ`
  have h1 : ∀ n : ℕ, SmallestLt (two ^ n) (1 + two ^ n) := by
    intro n
    induction n with
    | zero => simpa using one_smallestLt_two
    | succ n ih =>
      rw [pow_succ', hdbl, LcCoppice.add_left_comm]
      exact hO.add_left _ _ _ ih
  -- the claim for `y = 1`
  have h2 : ∀ b : FracTree, SmallestLt 1 (b + 1) := by
    intro b
    obtain ⟨n, _, h3⟩ := hbound b
    have h4 := hinv h3
    rw [inv_inv] at h4
    have h5 := hO.mul_right (two ^ n)⁻¹ _ _ (h1 n)
    rw [mul_inv_cancel, add_mul, one_mul, mul_inv_cancel] at h5
    exact hO.trans _ _ _ h5 (hO.add_right _ _ _ h4)
  have := hO.mul_right y _ _ (h2 (b * y⁻¹))
  rwa [one_mul, add_mul, inv_mul_cancel_right, one_mul] at this

/-- An example where the uniform order and the smallest order agree, `[2∼]∼[2] < [2∼[2]]`.  In the uniform order
this is shown by a distinction of cases; here is a proof without it. -/
theorem smallestLt_example : SmallestLt (((1 + 1)⁻¹ + 1)⁻¹ * ((1 + 1) + 1)) ((1 + 1)⁻¹ * ((1 + 1) + 1) + 1) := by
  have hO := isCoppiceOrder_smallestLt
  set t : FracTree := 1 + 1 with ht
  set v : FracTree := t⁻¹ * (t + 1) with hv
  have dbl : ∀ x : FracTree, t * x = x + x := fun x => by rw [ht, add_mul, one_mul]
  have vv : v + v = t + 1 := by rw [← dbl, hv, mul_inv_cancel_left]
  have v1 : SmallestLt 1 v := by
    have := hO.mul_left t⁻¹ _ _ (hO.add_right 1 _ _ one_smallestLt_two)
    rwa [← ht, inv_mul_cancel] at this
  have vt : SmallestLt v t := by
    have := hO.mul_left t⁻¹ _ _ (hO.add_left t _ _ one_smallestLt_two)
    rwa [← ht, ← dbl, inv_mul_cancel_left] at this
  have q1 : SmallestLt 1 (t⁻¹ * (v + 1)) := by
    have := hO.mul_left t⁻¹ _ _ (hO.add_right 1 _ _ v1)
    rwa [← ht, inv_mul_cancel] at this
  have key : SmallestLt (t + 1) ((t⁻¹ + 1) * (v + 1)) := by
    have := hO.add_left v _ _ (hO.trans _ _ _ vt (hO.add_right 1 _ _ q1))
    rw [vv, LcCoppice.add_left_comm] at this
    rwa [add_mul, one_mul]
  have := hO.mul_left (t⁻¹ + 1)⁻¹ _ _ key
  rwa [inv_mul_cancel_left] at this

/-- The statement that the uniform order is the smallest coppice order with `1 < 2`.  It is false; see
`not_uniformIsSmallest` in `SmallestOrder.lean`. -/
def UniformIsSmallest : Prop := ∀ r s : FracTree, UniformLt r s → SmallestLt r s

end FracTree

end Arborescent
