module

public import ArborescentNumbers.DecideEq
public import ArborescentNumbers.OrderAtInfinity

/-!
# The order at infinity is decidable on the trees without inverses

`AddTree` are the terms in `1` and `⊕`.  They describe exactly the fractional trees that can be written
without inverses, because `·` can be eliminated by the right distributive law.  Up to
left-commutativity a term `r₁ ⊕ (r₂ ⊕ (⋯ ⊕ (rₖ ⊕ 1)))` is the multiset `[r₁, …, rₖ]`.

`AddTree.norm` sorts these multisets recursively in descending order, and `AddTree.cmp` compares the
sorted lists lexicographically.  This is the order `<_M` of the thesis (Definition 17): the greatest
element of the difference of the multisets decides.  It is the comparison of Cantor normal forms, if
`[r₁, …, rₖ]` is read as the ordinal number `ω ^ r₁ + ⋯ + ω ^ rₖ`.

The reason is that a smaller tree is negligible: if `a` is smaller than `b` then `K · ln a(x) ≤ ln b(x)`
for every `K` and all large `x` (compare Proposition 34).
-/

@[expose] public section

namespace Arborescent

open Filter

namespace AddTree

/-- The fractional tree of a term. -/
def val : AddTree → FracTree
  | one => 1
  | add r s => val r + val s

theorem val_mul (r s : AddTree) : val (mul r s) = val r * val s := by
  induction r with
  | one => simp [mul, val]
  | add r r' h h' => simp [mul, val, h, h', add_mul]

/-- The translation of terms is correct. -/
theorem val_of_toAddTree? {t : CTerm} {a : AddTree} (h : t.toAddTree? = some a) :
    val a = CTerm.eval FracTree t := by
  induction t generalizing a with
  | one => obtain rfl := Option.some.inj h; rfl
  | add r s hr hs =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val, CTerm.eval, hr hx, hs hy]
  | mul r s hr hs =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    rw [val_mul, CTerm.eval, hr hx, hs hy]
  | inv r _ => exact absurd h (by simp [CTerm.toAddTree?])

theorem cmp_swap (a b : AddTree) : (cmp a b).swap = cmp b a := by
  induction a generalizing b with
  | one => cases b <;> rfl
  | add r s hr hs =>
    cases b with
    | one => rfl
    | add r' s' => rw [cmp, cmp, Ordering.swap_then, hr, hs]

theorem eq_of_cmp {a b : AddTree} (h : cmp a b = .eq) : a = b := by
  induction a generalizing b with
  | one => cases b <;> simp_all [cmp]
  | add r s hr hs =>
    cases b with
    | one => simp [cmp] at h
    | add r' s' =>
      rw [cmp, Ordering.then_eq_eq] at h
      rw [hr h.1, hs h.2]

theorem val_insert (r s : AddTree) : val (insert r s) = val r + val s := by
  induction s with
  | one => rfl
  | add r' s _ hs =>
    rw [insert]
    split_ifs
    · rfl
    · rw [val, hs, val, LcCoppice.add_left_comm]

theorem val_norm (t : AddTree) : val (norm t) = val t := by
  induction t with
  | one => rfl
  | add r s hr hs => rw [norm, val_insert, hr, hs, val]

/-- The first element of the list, if there is one, is not greater than `r`. -/
def HeadLe : AddTree → AddTree → Prop
  | one, _ => True
  | add r' _, r => cmp r r' ≠ .lt

/-- All multisets are sorted in descending order. -/
inductive Normal : AddTree → Prop
  | one : Normal one
  | add {r s : AddTree} : Normal r → Normal s → HeadLe s r → Normal (add r s)

theorem headLe_insert {r s t : AddTree} (h : HeadLe s t) (hr : cmp t r ≠ .lt) :
    HeadLe (insert r s) t := by
  cases s with
  | one => exact hr
  | add r' s =>
    rw [insert]
    split_ifs
    · exact hr
    · exact h

theorem normal_insert {r s : AddTree} (hr : Normal r) (hs : Normal s) : Normal (insert r s) := by
  induction hs with
  | one => exact .add hr .one trivial
  | @add r' s hr' hs h _ ih =>
    rw [insert]
    split_ifs with hc
    · refine .add hr (.add hr' hs h) ?_
      change cmp r r' ≠ .lt
      rw [← cmp_swap, hc]
      decide
    · exact .add hr' ih (headLe_insert h hc)

theorem normal_norm (t : AddTree) : Normal (norm t) := by
  induction t with
  | one => exact .one
  | add r s hr hs => exact normal_insert hr hs

/-- The function of a term in logarithmic coordinates. -/
noncomputable def lg : AddTree → ℝ → ℝ
  | one, y => y
  | add r s, y => lg s y * Real.exp (lg r y)

theorem logCoord_val (t : AddTree) {y : ℝ} (hy : 0 < y) :
    logCoord (toPowInvFun (val t)) y = lg t y := by
  induction t with
  | one => exact logCoord_one hy
  | add r s hr hs =>
    rw [lg, ← hr, ← hs, val, toPowInvFun.map_add, logCoord_add _ _ hy]

theorem le_lg (t : AddTree) {y : ℝ} (hy : 0 < y) : y ≤ lg t y := by
  induction t with
  | one => exact le_rfl
  | add r s hr hs =>
    have h1 : (1 : ℝ) ≤ Real.exp (lg r y) := Real.one_le_exp (hy.le.trans hr)
    calc y ≤ lg s y := hs
      _ = lg s y * 1 := (mul_one _).symm
      _ ≤ lg s y * Real.exp (lg r y) := mul_le_mul_of_nonneg_left h1 (hy.le.trans hs)

/-- `a` is negligible in comparison with `b`. -/
def Negl (a b : AddTree) : Prop := ∀ K : ℝ, ∀ᶠ y in atTop, K * lg a y ≤ lg b y

/-- The elements of a sorted list do not grow faster than a multiple of the first one. -/
theorem exists_bound {r s : AddTree} (h : Normal (add r s))
    (ih : ∀ a b : AddTree, size a + size b ≤ size r + size s →
      Normal a → Normal b → cmp a b = .lt → Negl a b) :
    ∃ n : ℕ, ∀ᶠ y in atTop, lg s y ≤ y * Real.exp (n * lg r y) := by
  induction s generalizing r with
  | one => exact ⟨0, .of_forall fun y => by simp [lg]⟩
  | add r₁ s₁ _ hs₁ =>
    cases h with
    | add hr hs hle =>
      cases hs with
      | add hr₁ hs' hle' =>
        obtain ⟨n, hn⟩ := hs₁ (.add hr₁ hs' hle') fun a b hab => ih a b (by
          simp only [size] at hab ⊢; omega)
        have hle1 : ∀ᶠ y in atTop, lg r₁ y ≤ lg r y := by
          cases hc : cmp r₁ r with
          | lt =>
            refine (ih r₁ r (by simp only [size]; omega) hr₁ hr hc 1).mono fun y hy => ?_
            rwa [one_mul] at hy
          | eq => exact .of_forall fun y => by rw [eq_of_cmp hc]
          | gt =>
            refine absurd ?_ hle
            rw [← cmp_swap, hc]
            rfl
        refine ⟨n + 1, ?_⟩
        filter_upwards [hn, hle1, eventually_gt_atTop 0] with y h1 h2 hy
        calc lg s₁ y * Real.exp (lg r₁ y)
            ≤ y * Real.exp (n * lg r₁ y) * Real.exp (lg r₁ y) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = y * Real.exp ((n + 1) * lg r₁ y) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ y * Real.exp (((n + 1 : ℕ) : ℝ) * lg r y) := by
              push_cast
              gcongr

/-- A smaller tree is negligible (compare Proposition 34 of the thesis). -/
theorem negl_of_cmp : ∀ (n : ℕ) (a b : AddTree), size a + size b ≤ n → Normal a → Normal b →
    cmp a b = .lt → Negl a b := by
  have hexp : ∀ K : ℝ, ∀ᶠ y in atTop, K ≤ Real.exp y := fun K =>
    Real.tendsto_exp_atTop.eventually_ge_atTop K
  intro n
  induction n with
  | zero =>
    intro a b h
    have : 0 < size a := by
      clear h
      induction a with
      | one => simp [size]
      | add r s hr hs => simp only [size]; omega
    omega
  | succ n ih =>
    intro a b hn ha hb hc K
    cases ha with
    | one =>
      cases hb with
      | one => simp [cmp] at hc
      | @add r s _ _ _ =>
        filter_upwards [hexp K, eventually_gt_atTop 0] with y h1 hy
        calc K * y ≤ Real.exp y * y := by gcongr
          _ ≤ Real.exp (lg r y) * lg s y := by
            gcongr
            · exact le_lg r hy
            · exact le_lg s hy
          _ = lg (add r s) y := mul_comm _ _
    | @add r s hr hs hle =>
      cases hb with
      | one => simp [cmp] at hc
      | @add r' s' hr' hs' hle' =>
        have hpos : ∀ t : AddTree, 0 < size t := fun t => by
          induction t with
          | one => simp [size]
          | add r s hr hs => simp only [size]; omega
        have p1 := hpos r
        have p2 := hpos s
        have p3 := hpos r'
        have p4 := hpos s'
        simp only [size] at hn
        rw [cmp, Ordering.then_eq_lt] at hc
        rcases hc with hc | ⟨hc, hc'⟩
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ᶠ y in atTop, lg s y ≤ y * Real.exp (m * lg r y) := by
            refine exists_bound (.add hr hs hle) fun a b hab => ih a b (by omega)
          filter_upwards [hm, ih r r' (by omega) hr hr' hc (m + 2), hexp K,
            eventually_gt_atTop 0] with y h1 h2 h3 hy
          have hr0 : y ≤ lg r y := le_lg r hy
          have hs0 : y ≤ lg s' y := le_lg s' hy
          have hsp : 0 < lg s y := hy.trans_le (le_lg s hy)
          calc K * (lg s y * Real.exp (lg r y))
              ≤ Real.exp (lg r y) * (y * Real.exp (m * lg r y) * Real.exp (lg r y)) := by
                gcongr
                exact h3.trans (Real.exp_le_exp.mpr hr0)
            _ = y * Real.exp ((m + 2) * lg r y) := by
                rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]; ring_nf
            _ ≤ lg s' y * Real.exp (lg r' y) :=
                mul_le_mul hs0 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (hy.le.trans hs0)
        · obtain rfl := eq_of_cmp hc
          filter_upwards [ih s s' (by omega) hs hs' hc' K] with y h1
          calc K * (lg s y * Real.exp (lg r y)) = K * lg s y * Real.exp (lg r y) := by ring
            _ ≤ lg s' y * Real.exp (lg r y) := by gcongr

theorem ltAtInfty_of_negl {a b : AddTree} (h : Negl a b) :
    FracTree.LtAtInfty (val a) (val b) := by
  obtain ⟨y₀, h0⟩ := eventually_atTop.mp (h 2)
  refine ⟨Real.exp (max y₀ 0), fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := zero_lt_one.trans x.2
  have hy : max y₀ 0 < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hx
  have hy0 : 0 < Real.log x := (le_max_right _ _).trans_lt hy
  have h1 := h0 (Real.log x) ((le_max_left _ _).trans hy.le)
  have h2 : 0 < lg a (Real.log x) := hy0.trans_le (le_lg a hy0)
  have h3 : lg a (Real.log x) < lg b (Real.log x) := by linarith
  rw [← logCoord_val _ hy0, ← logCoord_val _ hy0] at h3
  have h4 := Real.exp_lt_exp.mpr h3
  have hx' : (⟨Real.exp (Real.log x), Real.one_lt_exp_iff.mpr hy0⟩ : R1) = x :=
    Subtype.ext (Real.exp_log hx0)
  rw [exp_logCoord _ hy0, exp_logCoord _ hy0, hx'] at h4
  exact h4

/-- **Correctness of the algorithm.** -/
theorem cmpAtInfty_spec (a b : AddTree) :
    match cmpAtInfty a b with
    | .lt => FracTree.LtAtInfty (val a) (val b)
    | .eq => val a = val b
    | .gt => FracTree.LtAtInfty (val b) (val a) := by
  have key : ∀ a b : AddTree, cmpAtInfty a b = .lt → FracTree.LtAtInfty (val a) (val b) :=
    fun a b h => by
      rw [← val_norm a, ← val_norm b]
      exact ltAtInfty_of_negl (negl_of_cmp _ _ _ le_rfl (normal_norm a) (normal_norm b) h)
  cases hc : cmpAtInfty a b with
  | lt => exact key a b hc
  | eq =>
    change val a = val b
    rw [← val_norm a, ← val_norm b, eq_of_cmp hc]
  | gt =>
    refine key b a ?_
    rw [cmpAtInfty, ← cmp_swap, ← cmpAtInfty, hc]
    rfl

theorem cmpAtInfty_eq_lt (a b : AddTree) :
    cmpAtInfty a b = .lt ↔ FracTree.LtAtInfty (val a) (val b) := by
  have h := cmpAtInfty_spec a b
  have hO := FracTree.isLinearCoppiceOrder_ltAtInfty
  cases hc : cmpAtInfty a b with
  | lt => rw [hc] at h; simpa using h
  | eq =>
    rw [hc] at h
    simp only [reduceCtorEq, false_iff]
    rw [show val a = val b from h]
    exact hO.irrefl _
  | gt =>
    rw [hc] at h
    simp only [reduceCtorEq, false_iff]
    exact fun h' => hO.irrefl _ (hO.trans _ _ _ h h')

/-- Two terms are equal in `F` if and only if their sorted forms are equal. -/
theorem val_eq_iff (a b : AddTree) : val a = val b ↔ norm a = norm b := by
  refine ⟨fun h => ?_, fun h => by rw [← val_norm a, ← val_norm b, h]⟩
  have h1 := cmpAtInfty_spec a b
  have hO := FracTree.isLinearCoppiceOrder_ltAtInfty
  cases hc : cmpAtInfty a b with
  | lt => rw [hc] at h1; dsimp only at h1; rw [h] at h1; exact absurd h1 (hO.irrefl _)
  | eq => exact eq_of_cmp hc
  | gt => rw [hc] at h1; dsimp only at h1; rw [h] at h1; exact absurd h1 (hO.irrefl _)

/-- **The order at infinity is decidable on the trees without inverses.** -/
instance (a b : AddTree) : Decidable (FracTree.LtAtInfty (val a) (val b)) :=
  decidable_of_iff _ (cmpAtInfty_eq_lt a b)

end AddTree

end Arborescent
