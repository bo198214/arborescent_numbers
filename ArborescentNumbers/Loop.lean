module

public import ArborescentNumbers.Word

/-!
# When does `F` embed into a left-commutative coppice?

`FracTree.injective_of_bracket`: a homomorphism `π : F → G` into a left-commutative coppice is
injective as soon as brackets of elements of its image determine the multiset, i.e. as soon as
`[a₁, …, aₘ] = [b₁, …, bₙ]` implies that the `aᵢ` and `bⱼ` agree up to order.  For `G = P°_I` this is
the interesting direction of Proposition 128.

The proof is an induction on the total size of a word `w` with `π(w) = 1`.  Write `w = l₁ ⋯ lₖ` and
`pᵢ = lᵢ₊₁ ⋯ lₖ`.  A letter `lᵢ = [x]` says `pᵢ₋₁ = x pᵢ ⊕ pᵢ`, a letter `lᵢ = [x]∼` says
`pᵢ = x pᵢ₋₁ ⊕ pᵢ₋₁`.  Hence `π(w) = 1` yields a matching between the elements `x pᵢ₋₁` (from the
negative letters, `Word.neg`) and the elements `x pᵢ` (from the positive letters, `Word.pos`) that
have equal images in `G`.  Each matched pair closes a strictly shorter word in the kernel, so by
induction it is an identity in `F`, up to a factor `w` if the negative letter is left of the
positive one.  Transporting these identities along the word gives `[Z] w = [Z]`, so `w = 1`.
-/

@[expose] public section

namespace Arborescent

namespace Word

variable {X Y : Type*} [LcCoppice X] [LcCoppice Y]

/-- The elements `x pᵢ₋₁` belonging to the negative letters `lᵢ = [x]∼`, together with the number
of letters to the right of `lᵢ`. -/
def neg (X : Type*) [LcCoppice X] : Word → Multiset (ℕ × X)
  | nil => 0
  | cons true _ w => neg X w
  | cons false x w => (len w, ev X x * ev X (cons false x w)) ::ₘ neg X w

/-- The elements `x pᵢ` belonging to the positive letters `lᵢ = [x]`, together with the number of
letters to the right of `lᵢ`. -/
def pos (X : Type*) [LcCoppice X] : Word → Multiset (ℕ × X)
  | nil => 0
  | cons true x w => (len w, ev X x * ev X w) ::ₘ pos X w
  | cons false _ w => pos X w

theorem shift_neg_ev (w : Word) :
    shift ((neg X w).map Prod.snd) (ev X w) = bracket ((pos X w).map Prod.snd) := by
  induction w with
  | nil => rfl
  | cons s x w _ ih =>
    unfold bracket at ih ⊢
    cases s with
    | true =>
      simp only [neg, pos, Multiset.map_cons, shift_cons]
      rw [ev_cons_true', ← ih, ← shift_cons, shift_cons']
    | false =>
      simp only [neg, pos, Multiset.map_cons]
      rw [← ih, ev_cons_false' (X := X) x w, shift_cons']

theorem map_neg (f : X →ᶜ Y) (w : Word) :
    ((neg X w).map Prod.snd).map f = (neg Y w).map Prod.snd := by
  induction w with
  | nil => rfl
  | cons s x w _ ih => cases s <;> simp_all [neg, f.map_mul, map_ev]

theorem map_pos (f : X →ᶜ Y) (w : Word) :
    ((pos X w).map Prod.snd).map f = (pos Y w).map Prod.snd := by
  induction w with
  | nil => rfl
  | cons s x w _ ih => cases s <;> simp_all [pos, f.map_mul, map_ev]

theorem mem_neg {w : Word} {a : ℕ × X} (h : a ∈ neg X w) :
    a.1 < len w ∧ ∃ u x t, w = u ++ cons false x t ∧ a.2 = ev X x * ev X (cons false x t) := by
  induction w with
  | nil => simp [neg] at h
  | cons s y w _ ih =>
    cases s with
    | true =>
      obtain ⟨h1, u, x, t, h2, h3⟩ := ih h
      exact ⟨by simp only [len]; omega, cons true y u, x, t, by simp [h2], h3⟩
    | false =>
      rcases Multiset.mem_cons.mp h with rfl | h
      · exact ⟨by simp [len], nil, y, w, by simp, rfl⟩
      · obtain ⟨h1, u, x, t, h2, h3⟩ := ih h
        exact ⟨by simp only [len]; omega, cons false y u, x, t, by simp [h2], h3⟩

theorem mem_pos {w : Word} {b : ℕ × X} (h : b ∈ pos X w) :
    b.1 < len w ∧ ∃ u y t, w = u ++ cons true y t ∧ b.2 = ev X y * ev X t := by
  induction w with
  | nil => simp [pos] at h
  | cons s x w _ ih =>
    cases s with
    | false =>
      obtain ⟨h1, u, y, t, h2, h3⟩ := ih h
      exact ⟨by simp only [len]; omega, cons false x u, y, t, by simp [h2], h3⟩
    | true =>
      rcases Multiset.mem_cons.mp h with rfl | h
      · exact ⟨by simp [len], nil, x, w, by simp, rfl⟩
      · obtain ⟨h1, u, y, t, h2, h3⟩ := ih h
        exact ⟨by simp only [len]; omega, cons true x u, y, t, by simp [h2], h3⟩

/-- A negative and a positive letter of `w` cut `w` into pieces. -/
theorem mem_neg_pos {w : Word} {a b : ℕ × X} (ha : a ∈ neg X w) (hb : b ∈ pos X w) :
    (a.1 < b.1 ∧ ∃ u y v x t, w = u ++ cons true y (v ++ cons false x t) ∧
      a.2 = ev X x * ev X (cons false x t) ∧
      b.2 = ev X y * ev X (v ++ cons false x t)) ∨
    (∃ u x v y t, w = u ++ cons false x (v ++ cons true y t) ∧
      a.2 = ev X x * ev X (cons false x (v ++ cons true y t)) ∧ b.2 = ev X y * ev X t) := by
  induction w with
  | nil => simp [neg] at ha
  | cons s z w _ ih =>
    cases s with
    | true =>
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · obtain ⟨h1, u, x, t, h2, h3⟩ := mem_neg (w := w) ha
        exact .inl ⟨h1, nil, z, u, x, t, by simp [h2], h3, by rw [← h2]⟩
      · rcases ih ha hb with ⟨h, u, y, v, x, t, h1, h2⟩ | ⟨u, x, v, y, t, h1, h2⟩
        · exact .inl ⟨h, cons true z u, y, v, x, t, by simp [h1], h2⟩
        · exact .inr ⟨cons true z u, x, v, y, t, by simp [h1], h2⟩
    | false =>
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · obtain ⟨h1, u, y, t, h2, h3⟩ := mem_pos (w := w) hb
        exact .inr ⟨nil, z, u, y, t, by simp [h2], by simp only [← h2], h3⟩
      · rcases ih ha hb with ⟨h, u, y, v, x, t, h1, h2⟩ | ⟨u, x, v, y, t, h1, h2⟩
        · exact .inl ⟨h, cons false z u, y, v, x, t, by simp [h1], h2⟩
        · exact .inr ⟨cons false z u, x, v, y, t, by simp [h1], h2⟩

omit [LcCoppice X] in
theorem map_filter_cons (p : ℕ × X → Prop) [DecidablePred p] (a : ℕ × X) (s : Multiset (ℕ × X)) :
    ((a ::ₘ s).filter p).map Prod.snd =
      if p a then a.2 ::ₘ (s.filter p).map Prod.snd else (s.filter p).map Prod.snd := by
  split_ifs with h
  · rw [Multiset.filter_cons_of_pos _ h, Multiset.map_cons]
  · rw [Multiset.filter_cons_of_neg _ h]

/-- Walking along a word, starting with the supply `μ`: a positive letter adds its element to the
supply, a negative letter consumes its element.  This is possible as long as each element is
available when it is needed. -/
theorem shift_ev_of_supply (w : Word) (μ : Multiset X)
    (h : ∀ m, ((neg X w).filter (m ≤ ·.1)).map Prod.snd ≤
      μ + ((pos X w).filter (m < ·.1)).map Prod.snd) :
    ∃ ν, ν + (neg X w).map Prod.snd = μ + (pos X w).map Prod.snd ∧
      shift μ (ev X w) = bracket ν := by
  induction w generalizing μ with
  | nil => exact ⟨μ, rfl, rfl⟩
  | cons s x w _ ih =>
    have hempty : ∀ m, len w ≤ m → ((neg X w).filter (m ≤ ·.1)).map Prod.snd = 0 := by
      intro m hm
      rw [Multiset.map_eq_zero, Multiset.filter_eq_nil]
      intro a ha
      have := (mem_neg ha).1
      omega
    cases s with
    | true =>
      obtain ⟨ν, h1, h2⟩ := ih ((ev X x * ev X w) ::ₘ μ) (by
        intro m
        by_cases hm : len w ≤ m
        · rw [hempty m hm]; exact Multiset.zero_le _
        · have := h m
          simp only [neg, pos] at this
          rw [map_filter_cons, ite_eq_left (by simpa using hm), Multiset.add_cons] at this
          rwa [Multiset.cons_add])
      refine ⟨ν, ?_, ?_⟩
      · simp only [neg, pos, h1, Multiset.map_cons, Multiset.add_cons, Multiset.cons_add]
      · rw [← h2, ev_cons_true', shift_cons']
    | false =>
      set a := ev X x * ev X (cons false x w) with ha
      have haμ : a ∈ μ := by
        have := h (len w)
        simp only [neg, pos] at this
        rw [map_filter_cons, ite_eq_left le_rfl, hempty _ le_rfl] at this
        have hp : (pos X w).filter (len w < ·.1) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro b hb
          have := (mem_pos hb).1
          omega
        rw [hp] at this
        simpa using this
      obtain ⟨μ', rfl⟩ := Multiset.exists_cons_of_mem haμ
      obtain ⟨ν, h1, h2⟩ := ih μ' (by
        intro m
        by_cases hm : len w ≤ m
        · rw [hempty m hm]; exact Multiset.zero_le _
        · have := h m
          simp only [neg, pos] at this
          rw [map_filter_cons, ite_eq_left (by change m ≤ len w; omega), Multiset.cons_add] at this
          exact (Multiset.cons_le_cons_iff _).mp this)
      refine ⟨ν, ?_, ?_⟩
      · simp only [neg, pos, h1, Multiset.map_cons, Multiset.add_cons, Multiset.cons_add, ← ha]
      · rw [← h2, ev_cons_false' x w, ← ha, shift_cons']

/-- The initial supply that makes `shift_ev_of_supply` applicable, given a matching of the negative
with the positive letters. -/
theorem exists_supply {s t : Multiset (ℕ × X)} (c : X)
    (h : Multiset.Rel (fun a b => (a.1 < b.1 ∧ a.2 = b.2) ∨ a.2 = b.2 * c) s t) :
    ∃ Z : Multiset X, s.map Prod.snd + Z = Z.map (· * c) + t.map Prod.snd ∧
      ∀ m, (s.filter (m ≤ ·.1)).map Prod.snd ≤
        Z.map (· * c) + (t.filter (m < ·.1)).map Prod.snd := by
  induction h with
  | zero => exact ⟨0, by simp, by simp⟩
  | @cons a b s t hab _ ih =>
    obtain ⟨Z, h1, h2⟩ := ih
    rcases hab with ⟨hlt, heq⟩ | heq
    · refine ⟨Z, ?_, ?_⟩
      · simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, h1, heq]
      · intro m
        by_cases hm : m ≤ a.1
        · rw [map_filter_cons, ite_eq_left hm, map_filter_cons, ite_eq_left (by omega), Multiset.add_cons, heq]
          exact Multiset.cons_le_cons _ (h2 m)
        · rw [map_filter_cons, ite_eq_right hm]
          refine (h2 m).trans ?_
          gcongr
          exact Multiset.le_cons_self _ _
    · refine ⟨b.2 ::ₘ Z, ?_, ?_⟩
      · simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, h1, heq]
      · intro m
        have hle : (t.filter (m < ·.1)).map Prod.snd ≤
            ((b ::ₘ t).filter (m < ·.1)).map Prod.snd := by
          gcongr
          exact Multiset.le_cons_self _ _
        refine le_trans ?_ (add_le_add_right hle _)
        rw [Multiset.map_cons, Multiset.cons_add, ← heq]
        by_cases hm : m ≤ a.1
        · rw [map_filter_cons, ite_eq_left hm]
          exact Multiset.cons_le_cons _ (h2 m)
        · rw [map_filter_cons, ite_eq_right hm]
          exact (h2 m).trans (Multiset.le_cons_self _ _)

/-- If the negative and the positive letters of `w` match, up to a factor `w` for the pairs whose
negative letter is on the left, then `w = 1`. -/
theorem ev_eq_one_of_rel (w : Word)
    (hrel' : Multiset.Rel (fun a b : ℕ × X => (a.1 < b.1 ∧ a.2 = b.2) ∨ a.2 = b.2 * ev X w)
      (neg X w) (pos X w)) : ev X w = 1 := by
  set c := ev X w with hc
  obtain ⟨Z, hZ1, hZ2⟩ := exists_supply c hrel'
  obtain ⟨ν, hν1, hν2⟩ := shift_ev_of_supply w _ hZ2
  have hνZ : ν = Z := by
    rw [← hZ1, add_comm] at hν1
    exact add_left_cancel hν1
  rw [hνZ, ← hc] at hν2
  have : bracket Z * c = shift (Z.map (· * c)) c := by
    rw [bracket, shift_mul, one_mul]
  rw [← this] at hν2
  exact mul_eq_left.mp hν2

/-- The induction step: a word in the kernel of `π` is trivial if all smaller ones are. -/
theorem ev_eq_one_of_smaller (π : FracTree →ᶜ Y)
    (hπ : ∀ α β : Multiset FracTree, bracket (α.map π) = bracket (β.map π) → α.map π = β.map π)
    (w : Word) (hw : ev Y w = 1)
    (ih : ∀ v : Word, size v < size w → ev Y v = 1 → ev FracTree v = 1) :
    ev FracTree w = 1 := by
  set c := ev FracTree w with hc
  -- the elements of the letters agree in `Y` as multisets
  have hmatch : ((neg FracTree w).map Prod.snd).map π = ((pos FracTree w).map Prod.snd).map π := by
    apply hπ
    rw [map_neg, map_pos, ← shift_neg_ev, hw]
    rfl
  have hrel : Multiset.Rel (fun a b : ℕ × FracTree => π a.2 = π b.2)
      (neg FracTree w) (pos FracTree w) := by
    rw [Multiset.map_map, Multiset.map_map, ← Multiset.rel_eq, Multiset.rel_map] at hmatch
    exact hmatch
  -- hence they agree in `F`, up to a factor `c`
  have hrel' : Multiset.Rel (fun a b : ℕ × FracTree =>
      (a.1 < b.1 ∧ a.2 = b.2) ∨ a.2 = b.2 * c) (neg FracTree w) (pos FracTree w) := by
    refine hrel.mono fun a ha b hb hab => ?_
    rcases mem_neg_pos ha hb with ⟨hlt, u, y, v, x, t, h1, h2, h3⟩ | ⟨u, x, v, y, t, h1, h2, h3⟩
    · left
      refine ⟨hlt, ?_⟩
      rw [h2, h3] at hab ⊢
      have key : ev FracTree (inv x ++ (y ++ v)) = 1 := by
        apply ih
        · rw [h1]; simp [size]; omega
        · simp only [π.map_mul, map_ev, ev_append, ← mul_assoc, mul_left_inj] at hab
          simp [hab]
      simp only [ev_append, ev_inv, inv_mul_eq_one] at key
      rw [key, ev_append, mul_assoc]
    · right
      rw [h2, h3] at hab ⊢
      have hY : ev Y (cons false x (v ++ cons true y t)) = (ev Y u)⁻¹ := by
        rw [h1, ev_append] at hw
        exact (inv_eq_of_mul_eq_one_right hw).symm
      have key : ev FracTree (inv x ++ (y ++ (t ++ u))) = 1 := by
        apply ih
        · rw [h1]; simp [size]; omega
        · simp only [π.map_mul, map_ev, hY] at hab
          simp only [ev_append, ev_inv]
          rw [← mul_assoc (ev Y y), ← hab]
          group
      simp only [ev_append, ev_inv, inv_mul_eq_one] at key
      rw [key, hc, h1, ev_append]
      group
  exact ev_eq_one_of_rel w hrel'

end Word

/-- A homomorphism `π` from the fractional trees to a left-commutative coppice is injective if
brackets of elements in its image determine the multiset of these elements. -/
theorem FracTree.injective_of_bracket {Y : Type*} [LcCoppice Y] (π : FracTree →ᶜ Y)
    (hπ : ∀ α β : Multiset FracTree, bracket (α.map π) = bracket (β.map π) →
      α.map π = β.map π) : Function.Injective π := by
  have key : ∀ n, ∀ w : Word, w.size = n → w.ev Y = 1 → w.ev FracTree = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hn hw
      exact w.ev_eq_one_of_smaller π hπ hw fun v hv => ih _ (hn ▸ hv) v rfl
  intro r s hrs
  obtain ⟨w, hw⟩ := Word.exists_ev (r * s⁻¹)
  have h1 : w.ev Y = 1 := by
    rw [← Word.map_ev π, hw, π.map_mul, π.map_inv, hrs, mul_inv_cancel]
  exact mul_inv_eq_one.mp (hw ▸ key _ w rfl h1)

end Arborescent
