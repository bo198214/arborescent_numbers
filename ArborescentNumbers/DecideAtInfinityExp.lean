module

public import ArborescentNumbers.ComputableRecursion
public import ArborescentNumbers.ModelTheory.Decidability
public import ArborescentNumbers.ModelTheory.Real
public import ArborescentNumbers.OrderAtInfinity
public import Mathlib.Computability.RE

/-!
# The order at infinity is decidable on `F` if the real exponential field is decidable

`computablePred_ltAtInfty`: if the theory of the real numbers with `+`, `·`, `-`, `0`, `1`, `≤` and `exp` is
decidable, then there is an algorithm that decides for two terms `r`, `s` whether `r <_∞ s` is true in `F`.

The decidability of the theory is a *hypothesis* of the theorem.  It is
`(Language.orderedExpField.completeTheory ℝ).IsDecidable` with the definitions of the project *Formal Conjectures*
(folder `ModelTheory`).  Macintyre and Wilkie have shown that it follows from Schanuel's conjecture for the real numbers.

The proof has two parts.

* `CTerm.graph t` is a formula that defines the graph of the function of `t` in logarithmic coordinates.  The
  intermediate values are bound by `∃`, and for the inverse function the two variables are exchanged.  So `r <_∞ s`
  is expressed by the sentence `CTerm.ltSentence r s` (`CTerm.realize_ltSentence`).
* The Gödel number of this sentence can be computed from `r` and `s` (`CTerm.computable_encode_ltSentence`).

The theorem speaks of `ComputablePred` and not of `Decidable`, because `Decidable` could be proved with the
axiom of choice for every statement and without any algorithm.
-/

@[expose] public section

namespace Arborescent

open FirstOrder Language Filter

namespace CTerm

/-! ### The formula -/

section Formula

/-- The language with the symbols `+`, `·`, `-`, `0`, `1`, `exp`, `≤`. -/
local notation "𝓛" => Language.orderedExpField

variable {n : ℕ}

/-- The variable with the number `i`. -/
def tVar (i : Fin n) : Term 𝓛 (Empty ⊕ Fin n) := .var (.inr i)

/-- The constant `0`. -/
def tZero : Term 𝓛 (Empty ⊕ Fin n) := .func (.inl Ring.zeroFunc) ![]

/-- The term `xᵢ · exp xⱼ`. -/
def tMulExp (i j : Fin n) : Term 𝓛 (Empty ⊕ Fin n) :=
  .func (.inl Ring.mulFunc) ![tVar i, .func (.inr (.inl .exp)) ![tVar j] ]

/-- The formula `s ≤ t`. -/
def fLe (s t : Term 𝓛 (Empty ⊕ Fin n)) : BoundedFormula 𝓛 Empty n := .rel (.inr (.inr .le)) ![s, t]

/-- `graph t i j` says: `xᵢ` is mapped to `xⱼ` by the function of `t` in logarithmic coordinates (for `xᵢ > 0`). -/
def graph : CTerm → ∀ {n : ℕ}, Fin n → Fin n → BoundedFormula 𝓛 Empty n
  | one, _, i, j => .equal (tVar j) (tVar i)
  | add r s, n, i, j =>
    .ex (.ex (graph r i.castSucc.castSucc (Fin.last n).castSucc ⊓
      (graph s i.castSucc.castSucc (Fin.last (n + 1)) ⊓
        .equal (tVar j.castSucc.castSucc) (tMulExp (Fin.last (n + 1)) (Fin.last n).castSucc))))
  | mul r s, n, i, j => .ex (graph s i.castSucc (Fin.last n) ⊓ graph r (Fin.last n) j.castSucc)
  | inv r, _, i, j => .not (fLe (tVar j) tZero) ⊓ graph r j i

/-- The sentence `∃ N, ∀ y, 0 < y ∧ N < y → ∃ u v, u = r(y) ∧ v = s(y) ∧ u < v`, where `r(y)` and `s(y)` are the
functions of `r` and `s` in logarithmic coordinates. -/
def ltSentence (r s : CTerm) : Sentence 𝓛 :=
  .ex (.all (.imp (.not (fLe (tVar (n := 2) 1) tZero) ⊓ .not (fLe (tVar (n := 2) 1) (tVar 0)))
    (.ex (.ex (graph r (n := 4) 1 2 ⊓ (graph s (n := 4) 1 3 ⊓ .not (fLe (tVar 3) (tVar 2))))))))

variable (e : Empty → ℝ) (x : Fin n → ℝ)

@[simp] theorem realize_tVar (i : Fin n) : (tVar i).realize (Sum.elim e x) = x i := rfl

@[simp] theorem realize_tZero : (tZero (n := n)).realize (Sum.elim e x) = 0 := rfl

@[simp] theorem realize_tMulExp (i j : Fin n) :
    (tMulExp i j).realize (Sum.elim e x) = x i * Real.exp (x j) := rfl

@[simp] theorem realize_fLe (s t : Term 𝓛 (Empty ⊕ Fin n)) :
    (fLe s t).Realize e x ↔ s.realize (Sum.elim e x) ≤ t.realize (Sum.elim e x) := Iff.rfl

@[simp] theorem realize_equal' (s t : Term 𝓛 (Empty ⊕ Fin n)) :
    (BoundedFormula.equal s t).Realize e x ↔ s.realize (Sum.elim e x) = t.realize (Sum.elim e x) := Iff.rfl

/-- The function of a term in logarithmic coordinates. -/
noncomputable def logVal (t : CTerm) : ℝ → ℝ := logCoord (toPowInvFun (eval FracTree t))

theorem logVal_pos (t : CTerm) {y : ℝ} (hy : 0 < y) : 0 < logVal t y := logCoord_pos _ hy

/-- The formula `graph t` defines the graph of the function of `t`. -/
theorem realize_graph (t : CTerm) {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) (hx : 0 < x i) :
    (graph t i j).Realize e x ↔ x j = logVal t (x i) := by
  induction t generalizing n with
  | one =>
    have h : logVal one (x i) = x i := by
      rw [logVal, eval, toPowInvFun.map_one, logCoord_one hx]
    simp [graph, h]
  | add r s hr hs =>
    have h : logVal (add r s) (x i) = logVal s (x i) * Real.exp (logVal r (x i)) := by
      rw [logVal, eval, toPowInvFun.map_add, logCoord_add _ _ hx, logVal, logVal]
    have hu : ∀ u v : ℝ, (Fin.snoc (Fin.snoc x u : Fin (n + 1) → ℝ) v : Fin (n + 2) → ℝ) i.castSucc.castSucc = x i :=
      fun u v => by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    simp only [graph, BoundedFormula.realize_ex, BoundedFormula.realize_inf]
    constructor
    · rintro ⟨u, v, h1, h2, h3⟩
      rw [hr _ _ _ (by rwa [hu]), hu] at h1
      rw [hs _ _ _ (by rwa [hu]), hu] at h2
      simp only [realize_equal', realize_tVar, realize_tMulExp, Fin.snoc_castSucc, Fin.snoc_last] at h1 h2 h3
      rw [h3, h, h1, h2]
    · intro h'
      refine ⟨logVal r (x i), logVal s (x i), ?_, ?_, ?_⟩
      · rw [hr _ _ _ (by rwa [hu]), hu]
        simp
      · rw [hs _ _ _ (by rwa [hu]), hu]
        simp
      · simp [h', h]
  | mul r s hr hs =>
    have h : logVal (mul r s) (x i) = logVal r (logVal s (x i)) := by
      rw [logVal, eval, toPowInvFun.map_mul, logCoord_mul _ _ hx, logVal, logVal]
    have hu : ∀ u : ℝ, (Fin.snoc x u : Fin (n + 1) → ℝ) i.castSucc = x i := fun u => Fin.snoc_castSucc ..
    simp only [graph, BoundedFormula.realize_ex, BoundedFormula.realize_inf]
    constructor
    · rintro ⟨u, h1, h2⟩
      rw [hs _ _ _ (by rwa [hu]), hu, Fin.snoc_last] at h1
      rw [hr _ _ _ (by rw [Fin.snoc_last, h1]; exact logVal_pos s hx), Fin.snoc_last, Fin.snoc_castSucc] at h2
      rw [h2, h1, h]
    · intro h'
      refine ⟨logVal s (x i), ?_, ?_⟩
      · rw [hs _ _ _ (by rwa [hu]), hu, Fin.snoc_last]
      · rw [hr _ _ _ (by rw [Fin.snoc_last]; exact logVal_pos s hx), Fin.snoc_last, Fin.snoc_castSucc, h', h]
  | inv r hr =>
    have h1 : ∀ {y : ℝ}, 0 < y → logVal r (logVal (inv r) y) = y := fun hy => by
      rw [logVal, logVal, eval, toPowInvFun.map_inv, logCoord_apply_inv _ hy]
    have h2 : ∀ {y : ℝ}, 0 < y → logVal (inv r) (logVal r y) = y := fun hy => by
      rw [logVal, logVal, eval, toPowInvFun.map_inv, ← logCoord_mul _ _ hy, inv_mul_cancel, logCoord_one hy]
    simp only [graph, BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_fLe, realize_tVar,
      realize_tZero, not_le]
    constructor
    · rintro ⟨hj, h⟩
      rw [hr _ _ _ hj] at h
      rw [h, h2 hj]
    · intro h
      have hj : 0 < x j := h ▸ logVal_pos (inv r) hx
      exact ⟨hj, by rw [hr _ _ _ hj, h, h1 hx]⟩

/-- The order at infinity in logarithmic coordinates. -/
theorem ltAtInfty_iff (r s : CTerm) : FracTree.LtAtInfty (eval FracTree r) (eval FracTree s) ↔
    ∃ N : ℝ, ∀ y : ℝ, 0 < y ∧ N < y → logVal r y < logVal s y := by
  have key : ∀ {y : ℝ} (hy : 0 < y), logVal r y < logVal s y ↔
      toPowInvFun (eval FracTree r) ⟨Real.exp y, Real.one_lt_exp_iff.mpr hy⟩ <
        toPowInvFun (eval FracTree s) ⟨Real.exp y, Real.one_lt_exp_iff.mpr hy⟩ := fun hy => by
    rw [← Real.exp_lt_exp, logVal, logVal, exp_logCoord _ hy, exp_logCoord _ hy]
    rfl
  constructor
  · rintro ⟨x₀, h⟩
    refine ⟨x₀, fun y hy => (key hy.1).mpr (h _ ?_)⟩
    change x₀ < Real.exp y
    linarith [Real.add_one_le_exp y]
  · rintro ⟨N, h⟩
    refine ⟨Real.exp N, fun x hx => ?_⟩
    have hx0 : (0 : ℝ) < x := zero_lt_one.trans x.2
    have hy : 0 < Real.log x := Real.log_pos x.2
    have h1 := (key hy).mp (h _ ⟨hy, (Real.lt_log_iff_exp_lt hx0).mpr hx⟩)
    have h2 : (⟨Real.exp (Real.log x), Real.one_lt_exp_iff.mpr hy⟩ : R1) = x := Subtype.ext (Real.exp_log hx0)
    rwa [h2] at h1

/-- **The translation is correct**: the sentence `ltSentence r s` is true if and only if `r <_∞ s`. -/
theorem realize_ltSentence (r s : CTerm) :
    ℝ ⊨ ltSentence r s ↔ FracTree.LtAtInfty (eval FracTree r) (eval FracTree s) := by
  rw [ltAtInfty_iff]
  unfold Sentence.Realize Formula.Realize ltSentence
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_fLe, realize_tVar, realize_tZero, not_le]
  refine exists_congr fun N => forall_congr' fun y => imp_congr_right fun hy => ?_
  replace hy : 0 < y := hy.1
  constructor
  · rintro ⟨u, v, h1, h2, h3⟩
    rw [realize_graph _ _ _ _ _ hy] at h1 h2
    change u = logVal r y at h1
    change v = logVal s y at h2
    rw [← h1, ← h2]
    exact h3
  · intro h
    exact ⟨logVal r y, logVal s y, (realize_graph _ _ _ _ _ hy).mpr rfl, (realize_graph _ _ _ _ _ hy).mpr rfl, h⟩

end Formula

/-! ### The Gödel number of the formula

The Gödel number of a formula is the number of a list of symbols.  The following functions compute the list of the
numbers of these symbols. -/

section Code

local notation "𝓛" => Language.orderedExpField

variable {n : ℕ}

/-- The list of the numbers of the symbols of a formula. -/
def code (φ : BoundedFormula 𝓛 Empty n) : List ℕ := φ.listEncode.map Encodable.encode

theorem encode_map_encode {α : Type*} [Encodable α] (l : List α) :
    Encodable.encode (l.map Encodable.encode) = Encodable.encode l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Encodable.encode_list_cons, Encodable.encode_list_cons, ih]; rfl

theorem encode_sentence (φ : Sentence 𝓛) : Encodable.encode φ = Encodable.encode (code φ) :=
  (encode_map_encode (BoundedFormula.listEncode φ)).symm

/-- The number of the variable `xᵢ`. -/
def nVar (i : ℕ) : ℕ := Encodable.encode [2 * (2 * i + 1)]

/-- The number of the constant `0`. -/
def nZero : ℕ := Encodable.encode [13]

/-- The number of the term `xᵢ · exp xⱼ`. -/
def nMulExp (i j : ℕ) : ℕ := Encodable.encode [5, 2 * (2 * i + 1), 3, 2 * (2 * j + 1)]

/-- The code of `s = t` with `n` variables. -/
def cEq (n s t : ℕ) : List ℕ := [2 * Nat.pair n s, 2 * Nat.pair n t]

/-- The code of `s ≤ t` with `n` variables. -/
def cLe (n s t : ℕ) : List ℕ := [13, 4 * n + 3, 2 * Nat.pair n s, 2 * Nat.pair n t]

/-- The code of `φ → ψ`. -/
def cImp (k l : List ℕ) : List ℕ := 3 :: (k ++ l)

/-- The code of the negation of a formula with `n` variables. -/
def cNot (n : ℕ) (l : List ℕ) : List ℕ := cImp l [4 * n + 11]

/-- The code of `φ ∧ ψ` with `n` variables. -/
def cAnd (n : ℕ) (k l : List ℕ) : List ℕ := cNot n (cImp k (cNot n l))

/-- The code of `∀ xₙ, φ`. -/
def cAll (l : List ℕ) : List ℕ := 7 :: l

/-- The code of `∃ xₙ, φ`. -/
def cEx (n : ℕ) (l : List ℕ) : List ℕ := cNot n (cAll (cNot (n + 1) l))

theorem encode_tVar (i : Fin n) : Encodable.encode (tVar i) = nVar i := by
  rfl

theorem encode_tZero : Encodable.encode (tZero (n := n)) = nZero := by
  rfl

theorem encode_tMulExp (i j : Fin n) : Encodable.encode (tMulExp i j) = nMulExp i j := by
  rfl

theorem code_equal (s t : Term 𝓛 (Empty ⊕ Fin n)) :
    code (.equal s t) = cEq n (Encodable.encode s) (Encodable.encode t) := by
  rfl

theorem code_fLe (s t : Term 𝓛 (Empty ⊕ Fin n)) :
    code (fLe s t) = cLe n (Encodable.encode s) (Encodable.encode t) := by
  have h : 4 * n + 3 = 2 * (2 * n + 1) + 1 := by ring
  rw [cLe, h]
  rfl

theorem code_imp (φ ψ : BoundedFormula 𝓛 Empty n) : code (.imp φ ψ) = cImp (code φ) (code ψ) := by
  simp only [code, BoundedFormula.listEncode, List.map_append, List.map_cons, cImp, List.cons_append]
  rfl

theorem code_not (φ : BoundedFormula 𝓛 Empty n) : code (.not φ) = cNot n (code φ) := by
  have h : 4 * n + 11 = 2 * (2 * (n + 2) + 1) + 1 := by ring
  rw [cNot, h]
  exact code_imp φ .falsum

theorem code_inf (φ ψ : BoundedFormula 𝓛 Empty n) : code (φ ⊓ ψ) = cAnd n (code φ) (code ψ) := by
  rw [cAnd, ← code_not, ← code_imp, ← code_not]
  rfl

theorem code_all (φ : BoundedFormula 𝓛 Empty (n + 1)) : code (.all φ) = cAll (code φ) := rfl

theorem code_ex (φ : BoundedFormula 𝓛 Empty (n + 1)) : code (.ex φ) = cEx n (code φ) := by
  rw [cEx, ← code_not, ← code_all, ← code_not]
  rfl

/-- The code of `graph t i j`, where `p = (n, i, j)` and `n` is the number of variables. -/
def cGraph : CTerm → ℕ × ℕ × ℕ → List ℕ
  | one, p => cEq p.1 (nVar p.2.2) (nVar p.2.1)
  | add r s, p =>
    cEx p.1 (cEx (p.1 + 1) (cAnd (p.1 + 2) (cGraph r (p.1 + 2, p.2.1, p.1))
      (cAnd (p.1 + 2) (cGraph s (p.1 + 2, p.2.1, p.1 + 1))
        (cEq (p.1 + 2) (nVar p.2.2) (nMulExp (p.1 + 1) p.1)))))
  | mul r s, p => cEx p.1 (cAnd (p.1 + 1) (cGraph s (p.1 + 1, p.2.1, p.1)) (cGraph r (p.1 + 1, p.1, p.2.2)))
  | inv r, p => cAnd p.1 (cNot p.1 (cLe p.1 (nVar p.2.2) nZero)) (cGraph r (p.1, p.2.2, p.2.1))

theorem code_graph (t : CTerm) {n : ℕ} (i j : Fin n) : code (graph t i j) = cGraph t (n, i, j) := by
  induction t generalizing n with
  | one => rfl
  | add r s hr hs =>
    simp only [graph, code_ex, code_inf, code_equal, hr, hs, cGraph, encode_tVar, encode_tMulExp, Fin.val_castSucc,
      Fin.val_last]
  | mul r s hr hs =>
    simp only [graph, code_ex, code_inf, hr, hs, cGraph, Fin.val_castSucc, Fin.val_last]
  | inv r hr =>
    simp only [graph, code_inf, code_not, code_fLe, hr, cGraph, encode_tVar, encode_tZero]

/-- The code of the sentence `ltSentence r s`. -/
def cLt (r s : CTerm) : List ℕ :=
  cEx 0 (cAll (cImp (cAnd 2 (cNot 2 (cLe 2 (nVar 1) nZero)) (cNot 2 (cLe 2 (nVar 1) (nVar 0))))
    (cEx 2 (cEx 3 (cAnd 4 (cGraph r (4, 1, 2))
      (cAnd 4 (cGraph s (4, 1, 3)) (cNot 4 (cLe 4 (nVar 3) (nVar 2)))))))))

theorem code_ltSentence (r s : CTerm) : code (ltSentence r s) = cLt r s := by
  simp only [ltSentence, code_ex, code_all, code_imp, code_inf, code_not, code_fLe, code_graph, encode_tVar,
    encode_tZero]
  rfl

end Code

/-! ### The Gödel number can be computed -/

section Computable

open Computable

variable {α : Type*} [Primcodable α] {f g h : α → ℕ} {k l : α → List ℕ}

theorem comp_add (hf : Computable f) (c : ℕ) : Computable fun a => f a + c :=
  (Primrec.nat_add.comp .id (.const c)).to_comp.comp hf

theorem comp_mul (hf : Computable f) (c : ℕ) : Computable fun a => c * f a :=
  (Primrec.nat_mul.comp (.const c) .id).to_comp.comp hf

theorem comp_nVar (hf : Computable f) : Computable fun a => nVar (f a) :=
  Computable.encode.comp (list_cons.comp (comp_mul (comp_add (comp_mul hf 2) 1) 2) (const []))

theorem comp_nMulExp (hf : Computable f) (hg : Computable g) : Computable fun a => nMulExp (f a) (g a) :=
  Computable.encode.comp (list_cons.comp (const 5) (list_cons.comp (comp_mul (comp_add (comp_mul hf 2) 1) 2)
    (list_cons.comp (const 3) (list_cons.comp (comp_mul (comp_add (comp_mul hg 2) 1) 2) (const [])))))

theorem comp_pair (hf : Computable f) (hg : Computable g) : Computable fun a => 2 * Nat.pair (f a) (g a) :=
  comp_mul (Primrec₂.natPair.to_comp.comp hf hg) 2

theorem comp_cEq (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable fun a => cEq (f a) (g a) (h a) :=
  list_cons.comp (comp_pair hf hg) (list_cons.comp (comp_pair hf hh) (const []))

theorem comp_cLe (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable fun a => cLe (f a) (g a) (h a) :=
  list_cons.comp (const 13) (list_cons.comp (comp_add (comp_mul hf 4) 3) (comp_cEq hf hg hh))

theorem comp_cImp (hk : Computable k) (hl : Computable l) : Computable fun a => cImp (k a) (l a) :=
  list_cons.comp (const 3) (list_append.comp hk hl)

theorem comp_cNot (hf : Computable f) (hl : Computable l) : Computable fun a => cNot (f a) (l a) :=
  comp_cImp hl (list_cons.comp (comp_add (comp_mul hf 4) 11) (const []))

theorem comp_cAnd (hf : Computable f) (hk : Computable k) (hl : Computable l) :
    Computable fun a => cAnd (f a) (k a) (l a) :=
  comp_cNot hf (comp_cImp hk (comp_cNot hf hl))

theorem comp_cAll (hl : Computable l) : Computable fun a => cAll (l a) := list_cons.comp (const 7) hl

theorem comp_cEx (hf : Computable f) (hl : Computable l) : Computable fun a => cEx (f a) (l a) :=
  comp_cNot hf (comp_cAll (comp_cNot (comp_add hf 1) hl))

/-- `cGraph` can be computed. -/
theorem computable_cGraph : Computable₂ cGraph := by
  -- the parameters for the two operands, depending on the operation `m % 3`
  let a : ℕ × (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ := fun q =>
    bif q.1 % 3 == 0 then (q.2.1 + 2, q.2.2.1, q.2.1)
    else bif q.1 % 3 == 1 then (q.2.1 + 1, q.2.1, q.2.2.2) else (q.2.1, q.2.2.2, q.2.2.1)
  let b : ℕ × (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ := fun q =>
    bif q.1 % 3 == 0 then (q.2.1 + 2, q.2.2.1, q.2.1 + 1) else (q.2.1 + 1, q.2.2.1, q.2.1)
  let c : (ℕ × (ℕ × ℕ × ℕ)) × List ℕ × List ℕ → List ℕ := fun x =>
    bif x.1.1 % 3 == 0 then
      cEx x.1.2.1 (cEx (x.1.2.1 + 1) (cAnd (x.1.2.1 + 2) x.2.1 (cAnd (x.1.2.1 + 2) x.2.2
        (cEq (x.1.2.1 + 2) (nVar x.1.2.2.2) (nMulExp (x.1.2.1 + 1) x.1.2.1)))))
    else bif x.1.1 % 3 == 1 then cEx x.1.2.1 (cAnd (x.1.2.1 + 1) x.2.2 x.2.1)
    else cAnd x.1.2.1 (cNot x.1.2.1 (cLe x.1.2.1 (nVar x.1.2.2.2) nZero)) x.2.1
  have hmod : ∀ d : ℕ, Computable fun m : ℕ => m % 3 == d := fun d =>
    (Primrec.beq.comp (Primrec.nat_mod.comp .id (.const 3)) (.const d)).to_comp
  have p1 : Computable fun p : ℕ × ℕ × ℕ => p.1 := fst
  have p2 : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := fst.comp snd
  have p3 : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := snd.comp snd
  have q1 : Computable fun q : ℕ × (ℕ × ℕ × ℕ) => q.2.1 := p1.comp snd
  have q2 : Computable fun q : ℕ × (ℕ × ℕ × ℕ) => q.2.2.1 := p2.comp snd
  have q3 : Computable fun q : ℕ × (ℕ × ℕ × ℕ) => q.2.2.2 := p3.comp snd
  have ha : Computable a :=
    cond ((hmod 0).comp fst) ((comp_add q1 2).pair (q2.pair q1))
      (cond ((hmod 1).comp fst) ((comp_add q1 1).pair (q1.pair q3)) (q1.pair (q3.pair q2)))
  have hb : Computable b :=
    cond ((hmod 0).comp fst) ((comp_add q1 2).pair (q2.pair (comp_add q1 1))) ((comp_add q1 1).pair (q2.pair q1))
  have hc : Computable c := by
    have x1 : Computable fun x : (ℕ × (ℕ × ℕ × ℕ)) × List ℕ × List ℕ => x.1.2.1 := q1.comp fst
    have x3 : Computable fun x : (ℕ × (ℕ × ℕ × ℕ)) × List ℕ × List ℕ => x.1.2.2.2 := q3.comp fst
    have u : Computable fun x : (ℕ × (ℕ × ℕ × ℕ)) × List ℕ × List ℕ => x.2.1 := fst.comp snd
    have v : Computable fun x : (ℕ × (ℕ × ℕ × ℕ)) × List ℕ × List ℕ => x.2.2 := snd.comp snd
    have m := (fst (α := ℕ) (β := ℕ × ℕ × ℕ)).comp (fst (β := List ℕ × List ℕ))
    exact cond ((hmod 0).comp m)
      (comp_cEx x1 (comp_cEx (comp_add x1 1) (comp_cAnd (comp_add x1 2) u (comp_cAnd (comp_add x1 2) v
        (comp_cEq (comp_add x1 2) (comp_nVar x3) (comp_nMulExp (comp_add x1 1) x1))))))
      (cond ((hmod 1).comp m) (comp_cEx x1 (comp_cAnd (comp_add x1 1) v u))
        (comp_cAnd x1 (comp_cNot x1 (comp_cLe x1 (comp_nVar x3) (const nZero))) u))
  have key : Computable₂ fun m p => cGraph (ofNat m) p := by
    refine computable₂_of_step (z := cGraph one) (l := left) (r := right) (a := a) (b := b) (c := c)
      (comp_cEq p1 (comp_nVar p3) (comp_nVar p2)) computable_left computable_right ha hb hc left_le right_le
      (fun p => by rw [ofNat]) fun m p => ?_
    have h3 : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
    rw [ofNat]
    interval_cases hm : m % 3 <;> simp [a, b, c, hm, cGraph]
  exact (key.comp (computable_toNat.comp fst) snd).of_eq fun q => by rw [ofNat_toNat]

/-- **The translation can be computed**: there is an algorithm that computes the Gödel number of the sentence
`ltSentence r s` from `r` and `s`. -/
theorem computable_encode_ltSentence :
    Computable fun p : CTerm × CTerm => Encodable.encode (ltSentence p.1 p.2) := by
  have h : Computable fun p : CTerm × CTerm => cLt p.1 p.2 :=
    comp_cEx (const 0) (comp_cAll (comp_cImp (const _) (comp_cEx (const 2) (comp_cEx (const 3)
      (comp_cAnd (const 4) (computable_cGraph.comp fst (const (4, 1, 2)))
        (comp_cAnd (const 4) (computable_cGraph.comp snd (const (4, 1, 3))) (const _)))))))
  exact (Computable.encode.comp h).of_eq fun p => by rw [encode_sentence, code_ltSentence]

end Computable

end CTerm

/-- **The order at infinity is decidable on `F`, if the theory of the real exponential field is decidable**: then there
is an algorithm that decides for two terms `r`, `s` in `1`, `⊕`, `·`, `∼` whether `r <_∞ s` is true in `F`. -/
theorem computablePred_ltAtInfty (h : (Language.orderedExpField.completeTheory ℝ).IsDecidable) :
    ComputablePred fun p : CTerm × CTerm =>
      FracTree.LtAtInfty (CTerm.eval FracTree p.1) (CTerm.eval FracTree p.2) := by
  obtain ⟨f, hf, hf'⟩ := (Theory.isDecidable_completeTheory_iff ℝ).mp h
  refine ComputablePred.computable_iff.mpr
    ⟨fun p => f (Encodable.encode (CTerm.ltSentence p.1 p.2)), hf.comp CTerm.computable_encode_ltSentence, ?_⟩
  funext p
  exact propext ((CTerm.realize_ltSentence p.1 p.2).symm.trans
    (mem_completeTheory.symm.trans (hf' (CTerm.ltSentence p.1 p.2)).symm))

end Arborescent
