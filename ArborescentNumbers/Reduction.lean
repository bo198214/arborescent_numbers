module

public import ArborescentNumbers.TreeFraction

/-!
# The cancellation algorithm

A tree fraction is **reduced** if no pair of a denominator and a numerator, on any level, can be removed
without changing the value (Definitions 32 and 34 of the thesis).

* `TreeFrac.IsReduced.eq_of_val_eq`: reduced tree fractions with the same value are equal
  (Proposition 76).
* `TreeFrac.reduce` is an algorithm that reduces a tree fraction.  It only compares tree fractions with
  each other, and does not use a decision procedure for the equality in `F`.
* `TreeFrac.val_eq_val_iff`: **two tree fractions have the same value in `F` if and only if their reduced
  tree fractions are equal.**

*Uniqueness.*  If `u = [A]∼[B]` then the formal difference `B - A u` only depends on `u`
(`FracTree.bracket_mul_eq_iff`).  A pair `a`, `b` can be removed if and only if `a u = b`.  So if the
fraction is reduced, then nothing cancels in `B - A u`, and `B` and `A u` are the positive and the negative
part of this difference.

*The algorithm.*  The fraction is the product of `[A]∼` and `[B]`, and `FracList.mul` multiplies two reduced
fractions `r = [A]∼[B]` and `s = [C]∼[D]`.  If the elements that `B` and `C` have in common are removed, then
in `[C r∼, A]∼[B s, D]` only pairs `a ∈ A`, `d ∈ D` can be removed, and these satisfy `a∼ d = r s`.  So either
there is no such pair and the fraction is reduced, or `r s` is one of the products `a∼ d`, which are known by
recursion.  For each of these the algorithm checks whether it is the value: it removes all pairs which
belong to this value, and compares the rest with it.
-/

@[expose] public section

namespace Arborescent

namespace TreeFrac

/-! ### Reduced tree fractions -/

/-- Definition 34: a tree fraction is (recursively) **reduced** if its entries are reduced and the value
changes if a denominator `a` and a numerator `b` are removed. -/
inductive IsReduced : TreeFrac → Prop
  | intro (r : TreeFrac) (den : ∀ a ∈ r.den, IsReduced a) (num : ∀ b ∈ r.num, IsReduced b)
      (top : ∀ a b A B, r = mk (a ::ₘ A) (b ::ₘ B) → val (mk A B) ≠ val r) : IsReduced r

theorem val_mk_eq_iff (A B : Multiset TreeFrac) (u : FracTree) :
    val (mk A B) = u ↔ br A * u = br B := by
  rw [val_mk, inv_mul_eq_iff_eq_mul, eq_comm]

/-- A pair `a`, `b` can be removed from `u = [a, A]∼[b, B]` if and only if `a u = b`
(Propositions 68, 69 and 75). -/
theorem val_mk_eq_val_mk_cons_iff (a b : TreeFrac) (A B : Multiset TreeFrac) :
    val (mk A B) = val (mk (a ::ₘ A) (b ::ₘ B)) ↔
      val a * val (mk (a ::ₘ A) (b ::ₘ B)) = val b := by
  set u := val (mk (a ::ₘ A) (b ::ₘ B)) with hu
  have h := (val_mk_eq_iff _ _ _).mp hu.symm
  rw [val_mk_eq_iff, br, br, FracTree.bracket_mul_eq_iff h, Multiset.map_cons, Multiset.map_cons,
    Multiset.map_cons, Multiset.add_cons, Multiset.add_cons, add_comm, Multiset.cons_inj_left, eq_comm]

theorem isReduced_iff (r : TreeFrac) : IsReduced r ↔ (∀ a ∈ r.den, IsReduced a) ∧
    (∀ b ∈ r.num, IsReduced b) ∧ ∀ a ∈ r.den, ∀ b ∈ r.num, val a * val r ≠ val b := by
  have key : ∀ a b A B, r = mk (a ::ₘ A) (b ::ₘ B) →
      (val (mk A B) = val r ↔ val a * val r = val b) := by
    rintro a b A B rfl
    exact val_mk_eq_val_mk_cons_iff a b A B
  constructor
  · rintro ⟨_, hd, hn, ht⟩
    refine ⟨hd, hn, fun a ha b hb h => ?_⟩
    obtain ⟨A, hA⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨B, hB⟩ := Multiset.exists_cons_of_mem hb
    have hr : r = mk (a ::ₘ A) (b ::ₘ B) := by rw [← hA, ← hB, mk_den_num]
    exact ht a b A B hr ((key a b A B hr).mpr h)
  · rintro ⟨hd, hn, ht⟩
    refine ⟨r, hd, hn, fun a b A B hr h => ht a ?_ b ?_ ((key a b A B hr).mp h)⟩ <;> rw [hr] <;> simp

theorem isReduced_one : IsReduced 1 := (isReduced_iff 1).mpr ⟨by simp [den, entries_one],
  by simp [num, entries_one], by simp [den, entries_one]⟩

theorem IsReduced.inv {r : TreeFrac} (h : IsReduced r) : IsReduced r.inv := by
  obtain ⟨hd, hn, ht⟩ := (isReduced_iff r).mp h
  refine (isReduced_iff _).mpr ⟨by simpa using hn, by simpa using hd, ?_⟩
  simp only [den_inv, num_inv, val_inv]
  exact fun b hb a ha h => ht a ha b hb (by rw [← h, inv_mul_cancel_right])

/-! ### Uniqueness -/

/-- If nothing cancels in `δ - γ` and `β - α`, and both are equal, then `α = γ` and `β = δ`. -/
theorem eq_of_add_eq_add {X : Type*} {α β γ δ : Multiset X} (h : α + δ = β + γ)
    (h1 : ∀ x ∈ α, x ∉ β) (h2 : ∀ x ∈ γ, x ∉ δ) : α = γ ∧ β = δ := by
  classical
  have key : ∀ x, α.count x = γ.count x ∧ β.count x = δ.count x := fun x => by
    have h3 := congrArg (Multiset.count x) h
    rw [Multiset.count_add, Multiset.count_add] at h3
    have h4 : α.count x = 0 ∨ β.count x = 0 := by
      by_contra! hx
      exact h1 x (Multiset.count_ne_zero.mp hx.1) (Multiset.count_ne_zero.mp hx.2)
    have h5 : γ.count x = 0 ∨ δ.count x = 0 := by
      by_contra! hx
      exact h2 x (Multiset.count_ne_zero.mp hx.1) (Multiset.count_ne_zero.mp hx.2)
    omega
  exact ⟨Multiset.ext.mpr fun x => (key x).1, Multiset.ext.mpr fun x => (key x).2⟩

/-- `val` is injective on multisets if it is injective on their elements. -/
theorem eq_of_map_val_eq {A B : Multiset TreeFrac}
    (h : ∀ a ∈ A, ∀ b ∈ B, val a = val b → a = b) (hAB : A.map val = B.map val) : A = B := by
  rw [← Multiset.rel_eq, Multiset.rel_map] at hAB
  exact Multiset.rel_eq.mp (hAB.mono h)

/-- **Reduced tree fractions with the same value are equal** (Proposition 76). -/
theorem IsReduced.eq_of_val_eq {r s : TreeFrac} (hr : IsReduced r) (hs : IsReduced s)
    (h : val r = val s) : r = s := by
  induction r using TreeFrac.induction generalizing s with
  | h r ihd ihn =>
    obtain ⟨rd, rn, rt⟩ := (isReduced_iff r).mp hr
    obtain ⟨sd, sn, st⟩ := (isReduced_iff s).mp hs
    have h1 := (FracTree.bracket_mul_eq_iff (br_den_mul_val s) (r.den.map val) (r.num.map val)).mp
      (h ▸ br_den_mul_val r)
    obtain ⟨h2, h3⟩ := eq_of_add_eq_add h1 (by
        intro x hx hx'
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
        obtain ⟨b, hb, hab⟩ := Multiset.mem_map.mp hx'
        exact rt a ha b hb (by rw [h, hab])) (by
        intro x hx hx'
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
        obtain ⟨b, hb, hab⟩ := Multiset.mem_map.mp hx'
        exact st a ha b hb hab.symm)
    refine ext (eq_of_map_val_eq (fun a ha b hb => ihd a ha (rd a ha) (sd b hb))
      (Multiset.map_injective (mul_left_injective (val s)) h2))
      (eq_of_map_val_eq (fun a ha b hb => ihn a ha (rn a ha) (sn b hb)) h3)

end TreeFrac

/-! ### Correctness of the reducing multiplication -/

namespace FracList

open TreeFrac

theorem toFrac_ofLists (A B : List FracList) :
    (ofLists A B).toFrac = mk (A.map toFrac : List _) (B.map toFrac : List _) := by
  have h : ∀ (s : Bool) (A : List FracList) (r : FracList),
      (A.foldr (cons s) r).toFrac = (A.map toFrac).foldr (TreeFrac.cons s) r.toFrac := fun s A r => by
    induction A with
    | nil => rfl
    | cons a A ih => rw [List.map_cons, List.foldr_cons, List.foldr_cons, ← ih]; rfl
  rw [ofLists, h, h, mk, Multiset.coe_foldr, Multiset.coe_foldr]
  rfl

theorem den_toFrac (r : FracList) : r.toFrac.den = ((r.entries false).map toFrac : List _) := rfl
theorem num_toFrac (r : FracList) : r.toFrac.num = ((r.entries true).map toFrac : List _) := rfl

theorem entries_inv (s : Bool) (r : FracList) : entries s r.inv = entries (!s) r := by
  induction r with
  | nil => rfl
  | cons s' x r _ ih => rw [inv, entries, entries, ih]; cases s <;> cases s' <;> rfl

theorem toFrac_inv (r : FracList) : r.inv.toFrac = r.toFrac.inv :=
  TreeFrac.ext (by rw [den_inv, den_toFrac, num_toFrac, entries_inv]; rfl)
    (by rw [num_inv, den_toFrac, num_toFrac, entries_inv]; rfl)

theorem size_inv (r : FracList) : size r.inv = size r := by
  induction r with
  | nil => rfl
  | cons s x r _ ih => rw [inv, size, size, ih]

/-- The values of the elements of a list. -/
def vals (A : List FracList) : Multiset FracTree := (A.map fun x => x.toFrac.val : List _)

theorem vals_append (A B : List FracList) : vals (A ++ B) = vals A + vals B := by
  simp [vals]

theorem vals_perm {A B : List FracList} (h : A.Perm B) : vals A = vals B :=
  Multiset.coe_eq_coe.mpr (h.map _)

theorem map_val_map_toFrac (A : List FracList) :
    Multiset.map val (A.map toFrac : List _) = vals A := by
  simp [vals, Function.comp_def]

theorem val_ofLists_eq_iff (A B : List FracList) (u : FracTree) :
    val (ofLists A B).toFrac = u ↔ bracket (vals A) * u = bracket (vals B) := by
  rw [toFrac_ofLists, val_mk_eq_iff, br, br, map_val_map_toFrac, map_val_map_toFrac]

theorem bracket_vals (r : FracList) :
    bracket (vals (entries false r)) * val r.toFrac = bracket (vals (entries true r)) := by
  have := br_den_mul_val r.toFrac
  rwa [br, br, den_toFrac, num_toFrac, map_val_map_toFrac, map_val_map_toFrac] at this

theorem isReduced_ofLists_iff (A B : List FracList) (u : FracTree)
    (hu : val (ofLists A B).toFrac = u) : IsReduced (ofLists A B).toFrac ↔
      (∀ a ∈ A, IsReduced a.toFrac) ∧ (∀ b ∈ B, IsReduced b.toFrac) ∧
      ∀ a ∈ A, ∀ b ∈ B, val a.toFrac * u ≠ val b.toFrac := by
  rw [TreeFrac.isReduced_iff, hu, toFrac_ofLists, den_mk, num_mk]
  simp

theorem isReduced_toFrac_iff (r : FracList) : IsReduced r.toFrac ↔
      (∀ a ∈ entries false r, IsReduced a.toFrac) ∧ (∀ b ∈ entries true r, IsReduced b.toFrac) ∧
      ∀ a ∈ entries false r, ∀ b ∈ entries true r, val a.toFrac * val r.toFrac ≠ val b.toFrac := by
  rw [TreeFrac.isReduced_iff, den_toFrac, num_toFrac]
  simp

/-- `strip` removes the values `γ` from the denominators and `γ u` from the numerators. -/
theorem vals_strip {p : FracList → FracList → Bool} {A B : List FracList} {u : FracTree}
    (hp : ∀ a ∈ A, ∀ b ∈ B, p a b = true → val a.toFrac * u = val b.toFrac) :
    ∃ γ : Multiset FracTree, vals A = γ + vals (strip p A B).1 ∧
      vals B = γ.map (· * u) + vals (strip p A B).2 := by
  obtain ⟨S, T, hA, hB, hST, -⟩ := strip_spec p A B
  refine ⟨vals S, by rw [vals_perm hA, vals_append], ?_⟩
  rw [vals_perm hB, vals_append]
  congr 1
  have h2 : ∀ a ∈ S, a ∈ A := fun a ha => hA.symm.subset (List.mem_append_left _ ha)
  have h3 : ∀ b ∈ T, b ∈ B := fun b hb => hB.symm.subset (List.mem_append_left _ hb)
  clear hA hB
  induction hST with
  | nil => rfl
  | @cons a b S T hab _ ih =>
    have h4 := ih (fun x hx => h2 x (by simp [hx])) fun x hx => h3 x (by simp [hx])
    have h5 := hp a (h2 a (by simp)) b (h3 b (by simp)) hab
    simp only [vals, List.map_cons, ← Multiset.cons_coe, Multiset.map_cons] at h4 ⊢
    rw [h4, h5]

/-- `strip` leaves a sublist of the entries. -/
theorem mem_of_mem_strip {p : FracList → FracList → Bool} {A B : List FracList} :
    (∀ a ∈ (strip p A B).1, a ∈ A) ∧ ∀ b ∈ (strip p A B).2, b ∈ B := by
  obtain ⟨S, T, hA, hB, -, -⟩ := strip_spec p A B
  exact ⟨fun a ha => hA.symm.subset (List.mem_append_right _ ha),
    fun b hb => hB.symm.subset (List.mem_append_right _ hb)⟩

theorem not_of_mem_strip {p : FracList → FracList → Bool} {A B : List FracList} :
    ∀ a ∈ (strip p A B).1, ∀ b ∈ (strip p A B).2, p a b = false := by
  obtain ⟨S, T, -, -, -, h⟩ := strip_spec p A B
  exact h

theorem vals_map {A : List FracList} {f : FracList → FracList} {u : FracTree}
    (h : ∀ a ∈ A, val (f a).toFrac = val a.toFrac * u) : vals (A.map f) = (vals A).map (· * u) := by
  rw [vals, vals, List.map_map, Multiset.map_coe, List.map_map]
  exact congrArg _ (List.map_congr_left h)

/-- **The reducing multiplication is correct** (Propositions 77 and 78). -/
theorem mulAux_spec (n : ℕ) (r s : FracList) (hn : size r + size s ≤ n)
    (hr : IsReduced r.toFrac) (hs : IsReduced s.toFrac) :
    IsReduced (mulAux n r s).toFrac ∧ val (mulAux n r s).toFrac = val r.toFrac * val s.toFrac := by
  induction n generalizing r s with
  | zero =>
    cases r with
    | cons => simp [size] at hn
    | nil =>
      cases s with
      | cons => simp [size] at hn
      | nil => exact ⟨isReduced_one, by rw [show nil.toFrac = 1 from rfl, val_one, mul_one]; exact val_one⟩
  | succ n ih =>
    set u := val r.toFrac with hu
    set v := val s.toFrac with hv
    obtain ⟨rd, rn, rt⟩ := (isReduced_toFrac_iff r).mp hr
    obtain ⟨sd, sn, st⟩ := (isReduced_toFrac_iff s).mp hs
    have hru := bracket_vals r
    have hsv := bracket_vals s
    rw [← hu] at hru rt
    rw [← hv] at hsv st
    rw [mulAux]
    set A := entries false r
    set B := entries true r
    set C := entries false s
    set D := entries true s
    -- the common elements `γ` of `B` and `C` are removed
    obtain ⟨γ, hC, hB⟩ := vals_strip (p := eqv) (A := C) (B := B) (u := 1)
      fun a _ b _ hab => by rw [mul_one, (eqv_iff a b).mp hab]
    obtain ⟨hC', hB'⟩ := mem_of_mem_strip (p := eqv) (A := C) (B := B)
    have hCB := not_of_mem_strip (p := eqv) (A := C) (B := B)
    set C' := (strip eqv C B).1
    set B' := (strip eqv C B).2
    set P := C'.map fun y => mulAux n y r.inv
    set Q := B'.map fun x => mulAux n x s
    -- the recursive calls
    have hP : ∀ y ∈ C', IsReduced (mulAux n y r.inv).toFrac ∧
        val (mulAux n y r.inv).toFrac = val y.toFrac * u⁻¹ := fun y hy => by
      have h1 := size_lt_of_mem_entries (hC' y hy)
      have h2 := ih y r.inv (by rw [size_inv]; omega) (sd y (hC' y hy)) (toFrac_inv r ▸ hr.inv)
      rwa [toFrac_inv, val_inv] at h2
    have hQ : ∀ x ∈ B', IsReduced (mulAux n x s).toFrac ∧
        val (mulAux n x s).toFrac = val x.toFrac * v := fun x hx => by
      have h1 := size_lt_of_mem_entries (hB' x hx)
      exact ih x s (by omega) (rn x (hB' x hx)) hs
    have hAD : ∀ a ∈ A, ∀ d ∈ D, IsReduced (mulAux n a.inv d).toFrac ∧
        val (mulAux n a.inv d).toFrac = (val a.toFrac)⁻¹ * val d.toFrac := fun a ha d hd => by
      have h1 := size_lt_of_mem_entries ha
      have h2 := size_lt_of_mem_entries hd
      have h3 := ih a.inv d (by rw [size_inv]; omega) (toFrac_inv a ▸ (rd a ha).inv) (sn d hd)
      rwa [toFrac_inv, val_inv] at h3
    -- the value of the product
    have hval : bracket (vals (P ++ A)) * (u * v) = bracket (vals (Q ++ D)) := by
      have h1 := FracTree.bracket_mul_mul hru hsv
      rw [hC, hB, Multiset.map_add, Multiset.map_add, add_assoc, add_assoc] at h1
      rw [vals_append, vals_append, vals_map fun y hy => (hP y hy).2,
        vals_map fun x hx => (hQ x hx).2]
      refine (FracTree.bracket_add_mul_eq_iff (γ.map (· * u⁻¹)) _ _ _).mp (h1.trans ?_)
      simp [Multiset.map_map, mul_assoc]
    -- only pairs from `A` and `D` can be removed
    have hred : ∀ A' D' : List FracList, (∀ a ∈ A', a ∈ A) → (∀ d ∈ D', d ∈ D) →
        val (ofLists (P ++ A') (Q ++ D')).toFrac = u * v →
        (∀ a ∈ A', ∀ d ∈ D', val a.toFrac * (u * v) ≠ val d.toFrac) →
        IsReduced (ofLists (P ++ A') (Q ++ D')).toFrac := fun A' D' hA hD h h' => by
      rw [isReduced_ofLists_iff _ _ _ h]
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
          exact (hP y hy).1
        · exact rd a (hA a ha)
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
          exact (hQ x hx).1
        · exact sn d (hD d hd)
      · intro a ha d hd
        rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
          rw [(hP y hy).2, (hQ x hx).2, mul_assoc, inv_mul_cancel_left]
          intro hyx
          have h1 := (sd y (hC' y hy)).eq_of_val_eq (rn x (hB' x hx)) (mul_right_cancel hyx)
          have h2 := (eqv_iff y x).mpr h1
          rw [hCB y hy x hx] at h2
          exact Bool.false_ne_true h2
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
          rw [(hP y hy).2, mul_assoc, inv_mul_cancel_left]
          exact st y (hC' y hy) d (hD d hd)
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
          rw [(hQ x hx).2, ← mul_assoc]
          exact fun h1 => rt a (hA a ha) x (hB' x hx) (mul_right_cancel h1)
        · exact h' a ha d hd
    -- removing the pairs that belong to `w`
    have hw : ∀ w : FracList, let t := strip (fun a d => eqv (mulAux n a.inv d) w) A D
        val (ofLists (P ++ t.1) (Q ++ t.2)).toFrac = val w.toFrac ↔ val w.toFrac = u * v := by
      intro w t
      obtain ⟨σ, h1, h2⟩ := vals_strip (p := fun a d => eqv (mulAux n a.inv d) w) (A := A) (B := D)
        (u := val w.toFrac) fun a ha d hd h => by
          rw [← (eqv_iff _ _).mp h, (hAD a ha d hd).2, mul_inv_cancel_left]
      have h3 : val (ofLists (P ++ t.1) (Q ++ t.2)).toFrac = val w.toFrac ↔
          bracket (vals (P ++ A)) * val w.toFrac = bracket (vals (Q ++ D)) := by
        rw [val_ofLists_eq_iff, vals_append, vals_append, vals_append, vals_append, h1, h2,
          add_left_comm (vals P), add_left_comm (vals Q)]
        exact (FracTree.bracket_add_mul_eq_iff _ _ _ _).symm
      rw [h3, ← hval, mul_right_inj]
    dsimp only
    split
    · rename_i w h
      have h0 := List.find?_some h
      have h1 := (eqv_iff _ _).mp h0
      obtain ⟨a, ha, h2⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h2
      exact ⟨(hAD a ha d hd).1, (hw _).mp (congrArg val h1)⟩
    · rename_i h
      have h1 := (val_ofLists_eq_iff _ _ _).mpr hval
      refine ⟨hred A D (fun _ => id) (fun _ => id) h1 fun a ha d hd h2 => ?_, h1⟩
      have h3 : val (mulAux n a.inv d).toFrac = u * v := by
        rw [(hAD a ha d hd).2, ← h2, inv_mul_cancel_left]
      refine List.find?_eq_none.mp h _
        (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨d, hd, rfl⟩⟩) ((eqv_iff _ _).mpr ?_)
      have h4 := (hw (mulAux n a.inv d)).mpr h3
      obtain ⟨h5, h6⟩ := mem_of_mem_strip
        (p := fun a' d' => eqv (mulAux n a'.inv d') (mulAux n a.inv d)) (A := A) (B := D)
      have h7 := not_of_mem_strip
        (p := fun a' d' => eqv (mulAux n a'.inv d') (mulAux n a.inv d)) (A := A) (B := D)
      refine (hred _ _ h5 h6 (h4.trans h3) fun a' ha' d' hd' h8 => ?_).eq_of_val_eq
        (hAD a ha d hd).1 h4
      have h9 := hAD a' (h5 a' ha') d' (h6 d' hd')
      have h10 := (eqv_iff _ _).mpr (h9.1.eq_of_val_eq (hAD a ha d hd).1
        (by rw [h9.2, h3, ← h8, inv_mul_cancel_left]))
      exact Bool.false_ne_true ((h7 a' ha' d' hd').symm.trans h10)

theorem mul_spec {r s : FracList} (hr : IsReduced r.toFrac) (hs : IsReduced s.toFrac) :
    IsReduced (mul r s).toFrac ∧ val (mul r s).toFrac = val r.toFrac * val s.toFrac :=
  mulAux_spec _ r s le_rfl hr hs

/-! ### Correctness of the cancellation algorithm -/

theorem reduceTop_spec {r : FracList} (hd : ∀ a ∈ entries false r, IsReduced a.toFrac)
    (hn : ∀ b ∈ entries true r, IsReduced b.toFrac) :
    IsReduced (reduceTop r).toFrac ∧ val (reduceTop r).toFrac = val r.toFrac := by
  have h1 := mul_spec (r := ofLists (entries false r) []) (s := ofLists [] (entries true r))
    ((isReduced_ofLists_iff _ _ _ rfl).mpr ⟨hd, by simp, by simp⟩)
    ((isReduced_ofLists_iff _ _ _ rfl).mpr ⟨by simp, hn, by simp⟩)
  refine ⟨h1.1, h1.2.trans ?_⟩
  rw [toFrac_ofLists, toFrac_ofLists, val_mk, val_mk, val_eq r.toFrac, den_toFrac, num_toFrac]
  simp [br, bracket]

theorem reduceEntries_spec (r : FracList) :
    (∀ s, ∀ a ∈ entries s (reduceEntries r), IsReduced a.toFrac) ∧
      ∀ s, vals (entries s (reduceEntries r)) = vals (entries s r) := by
  induction r with
  | nil => exact ⟨fun s a ha => by simp [reduceEntries, entries] at ha, fun s => rfl⟩
  | cons s' x r ihx ihr =>
    have h1 := reduceTop_spec (ihx.1 false) (ihx.1 true)
    have h2 : val (reduceEntries x).toFrac = val x.toFrac := by
      rw [val_eq, val_eq x.toFrac, br, br, br, br, den_toFrac, num_toFrac, den_toFrac, num_toFrac,
        map_val_map_toFrac, map_val_map_toFrac, map_val_map_toFrac, map_val_map_toFrac, ihx.2, ihx.2]
    constructor
    · intro s a ha
      rw [reduceEntries, entries] at ha
      split_ifs at ha
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact h1.1
        · exact ihr.1 s a ha
      · exact ihr.1 s a ha
    · intro s
      rw [reduceEntries, entries, entries]
      split_ifs
      · have := ihr.2 s
        simp only [vals, List.map_cons, ← Multiset.cons_coe] at this ⊢
        rw [this, h1.2, h2]
      · exact ihr.2 s

/-- The algorithm returns a reduced tree fraction with the same value. -/
theorem reduce_spec (r : FracList) :
    IsReduced (reduce r).toFrac ∧ val (reduce r).toFrac = val r.toFrac := by
  obtain ⟨h1, h2⟩ := reduceEntries_spec r
  have h3 := reduceTop_spec (h1 false) (h1 true)
  refine ⟨h3.1, h3.2.trans ?_⟩
  rw [val_eq, val_eq r.toFrac, br, br, br, br, den_toFrac, num_toFrac, den_toFrac, num_toFrac,
    map_val_map_toFrac, map_val_map_toFrac, map_val_map_toFrac, map_val_map_toFrac, h2, h2]

end FracList

namespace TreeFrac

/-- **The cancellation algorithm** on `F*`.  The result does not depend on the order of the entries, because
reduced tree fractions are unique. -/
def reduce : TreeFrac → TreeFrac :=
  Quotient.lift (fun r => (FracList.reduce r).toFrac) fun r s h => by
    obtain ⟨h1, h2⟩ := FracList.reduce_spec r
    obtain ⟨h3, h4⟩ := FracList.reduce_spec s
    exact h1.eq_of_val_eq h3 (h2.trans ((congrArg val (Quotient.sound h)).trans h4.symm))

theorem isReduced_reduce (r : TreeFrac) : IsReduced (reduce r) := by
  obtain ⟨r⟩ := r; exact (FracList.reduce_spec r).1

theorem val_reduce (r : TreeFrac) : val (reduce r) = val r := by
  obtain ⟨r⟩ := r; exact (FracList.reduce_spec r).2

/-- **Two tree fractions have the same value in `F` if and only if their reduced tree fractions are
equal.** -/
theorem val_eq_val_iff (r s : TreeFrac) : val r = val s ↔ reduce r = reduce s :=
  ⟨fun h => (isReduced_reduce r).eq_of_val_eq (isReduced_reduce s) (by rw [val_reduce, val_reduce, h]),
    fun h => by rw [← val_reduce r, h, val_reduce]⟩

theorem reduce_eq_self_iff (r : TreeFrac) : reduce r = r ↔ IsReduced r :=
  ⟨fun h => h ▸ isReduced_reduce r, fun h => (isReduced_reduce r).eq_of_val_eq h (val_reduce r)⟩

theorem reduce_reduce (r : TreeFrac) : reduce (reduce r) = reduce r :=
  (reduce_eq_self_iff _).mpr (isReduced_reduce r)

end TreeFrac

/-! ### `F` as the set of reduced tree fractions -/

open TreeFrac in
theorem CTerm.toFracList_spec (t : CTerm) :
    IsReduced t.toFracList.toFrac ∧ val t.toFracList.toFrac = Quotient.mk _ t := by
  induction t with
  | one => exact ⟨isReduced_one, val_one⟩
  | add r s hr hs =>
    have h1 := FracList.mul_spec hr.1 (s := s.toFracList.inv)
      (by rw [FracList.toFrac_inv]; exact hs.1.inv)
    rw [FracList.toFrac_inv, val_inv] at h1
    set x := FracList.mul r.toFracList s.toFracList.inv
    have h2 : (FracList.cons true x .nil) = .ofLists [] [x] := rfl
    have h3 : val (FracList.cons true x .nil).toFrac = val x.toFrac + 1 := by
      rw [h2, FracList.toFrac_ofLists, val_mk]
      simp only [br, bracket, List.map_nil, Multiset.coe_nil, Multiset.map_zero, shift_zero, inv_one,
        one_mul, List.map_cons, ← Multiset.cons_coe, Multiset.map_cons, shift_cons]
    have h4 := FracList.mul_spec (r := .cons true x .nil)
      (by rw [h2, FracList.isReduced_ofLists_iff _ _ _ rfl]; exact ⟨by simp, by simpa using h1.1, by simp⟩)
      hs.1
    refine ⟨h4.1, h4.2.trans ?_⟩
    rw [h3, h1.2, ← add_eq_mul, hr.2, hs.2]
    rfl
  | mul r s hr hs =>
    have h1 := FracList.mul_spec hr.1 hs.1
    exact ⟨h1.1, h1.2.trans (by rw [hr.2, hs.2]; rfl)⟩
  | inv r hr =>
    rw [toFracList, FracList.toFrac_inv]
    exact ⟨hr.1.inv, by rw [val_inv, hr.2]; rfl⟩

namespace FracTree

/-- The reduced tree fraction of an element of `F`. -/
def toTreeFrac : FracTree → TreeFrac :=
  Quotient.lift (fun t => t.toFracList.toFrac) fun r s h => by
    obtain ⟨h1, h2⟩ := r.toFracList_spec
    obtain ⟨h3, h4⟩ := s.toFracList_spec
    exact h1.eq_of_val_eq h3 (h2.trans ((Quotient.sound h).trans h4.symm))

theorem isReduced_toTreeFrac (x : FracTree) : x.toTreeFrac.IsReduced := by
  obtain ⟨t⟩ := x; exact t.toFracList_spec.1

@[simp] theorem val_toTreeFrac (x : FracTree) : x.toTreeFrac.val = x := by
  obtain ⟨t⟩ := x; exact t.toFracList_spec.2

/-- **`F` consists of the reduced tree fractions** (Proposition 79). -/
def equivReduced : FracTree ≃ {r : TreeFrac // r.IsReduced} where
  toFun x := ⟨x.toTreeFrac, x.isReduced_toTreeFrac⟩
  invFun r := r.1.val
  left_inv := val_toTreeFrac
  right_inv r := Subtype.ext ((isReduced_toTreeFrac _).eq_of_val_eq r.2 (val_toTreeFrac _))

theorem toTreeFrac_val (r : TreeFrac) : r.val.toTreeFrac = r.reduce :=
  (isReduced_toTreeFrac _).eq_of_val_eq r.isReduced_reduce (by rw [val_toTreeFrac, r.val_reduce])

end FracTree

/-- The value `F* → F` is surjective (Proposition 74). -/
theorem TreeFrac.val_surjective : Function.Surjective TreeFrac.val :=
  fun x => ⟨x.toTreeFrac, x.val_toTreeFrac⟩

end Arborescent
