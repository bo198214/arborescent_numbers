# Arborescent Numbers in Lean

Lean 4 / Mathlib formalisation around H. Trappmann,
[*Arborescent Numbers: Higher Arithmetic Operations and Division Trees*](https://publishup.uni-potsdam.de/opus4-ubp/frontdoor/index/index/docId/1411)
(University of Potsdam, 2007). A copy of the thesis is in this repository:
[`paper/trappmann-dissertation.pdf`](paper/trappmann-dissertation.pdf).

**The mathematics is explained in the paper
[*Fractional trees in Lean: An explanation of the formal proofs*](paper/fractional-trees.pdf)**
([LaTeX source](paper/fractional-trees.tex)): the results, the proofs, open questions, and an index of the
corresponding Lean names. This README only contains the technical details.

What is formalised, with the numbers of the thesis:

- Conjectures 3, 4, 13, 15, 16, 17, 19 and 21, and the part of Conjecture 20 about fractional trees, are proved. The
  main part of Conjecture 2 is refuted.
- The cancellation algorithm for tree fractions (Section 5.3) and algorithms for the equality and the order of
  fractional trees are proved to be correct and can be [run](#the-program-arborder).
- The uniform order, which contains the smallest coppice order with `1 < 2`, is proved to be decidable. The two orders
  are proved to be different, so this does not solve Problem 11.
- The division binary trees (Definition 23, the initial coppice) are proved to be isomorphic to the functions on
  `ℝ_{>1}` that are generated from `id` by the operation `x ⊕ y = y ^ (y ^ x)`, composition and inversion. As a
  consequence they have a linear coppice order, which solves Problem 12.
- On Problem 14: there are at least two linear coppice orders with `1 < 2` on the division binary trees, and also on the
  fractional trees. The exact number is not known.
- The cancellation algorithm for words (Section 5.2) is proved to be correct: two division binary trees are equal if and
  only if their cancelled words are equal. It can be [run](#the-program-arborder), too.
- The order at infinity is decidable on all fractional trees, *if* the theory of the real numbers with `+`, `·`, `≤` and
  `exp` is decidable. This condition is an explicit hypothesis of the theorem `computablePred_ltAtInfty`. By a theorem of
  Macintyre and Wilkie it follows from Schanuel's conjecture; neither of the two is formalised here.

The rest of the thesis is not formalised.

## Building

```bash
lake exe cache get
```

```bash
lake build
```

The first command downloads the compiled Mathlib. The versions of Lean and Mathlib are fixed in `lean-toolchain` and
`lakefile.toml`.

The proofs have no `sorry` and use only the standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`).
For a single theorem this can be checked in a Lean file with

```lean
import ArborescentNumbers
#print axioms Arborescent.conjecture16
```

## The program `arborder`

Compare two trees at `1` and at infinity:

```bash
lake exe arborder '1+2' '2+1'
```

Compare two trees in the uniform order (the result is `1+2 <> 2+1`, i.e. they are not comparable):

```bash
lake exe arborder -u '1+2' '2+1'
```

Reduce a tree fraction (the result is `[1]~[1,1]`):

```bash
lake exe arborder '[1]~*(1+2)'
```

With `-d` the trees are division binary trees, i.e. `+` is not left-commutative. Are two of them equal (the result is
`1+(2+1) != 2+2`; as fractional trees they are equal)?

```bash
lake exe arborder -d '1+(2+1)' '2+2'
```

Cancel the word of a division binary tree (the result is `[[1]~]`):

```bash
lake exe arborder -d '(1+2)*2~'
```

Without trees as arguments the program reads lines of the form `f ; g` or `f` from the standard input, also with `-u`
or `-d`.

| Syntax | Meaning |
|---|---|
| `1`, `2` | the tree `1`, and `1 + 1` |
| `f + g`, `f * g`, `f~` | the operations; `+` is not associative, so `f + g + h` is refused |
| `[f, g]` | `f + (g + 1)` |

- The algorithms are proved to be correct, but not the parser and the output in `Arborder.lean`.
- At infinity only trees without inverses are compared. For other trees, unless they are equal, the program prints
  `not compared`.
- The order at `1` is decidable, but the program stops after 1024 coefficients and then prints `not compared`.
- The algorithm for the uniform order always ends, but it can take very long for large trees. Small trees take
  milliseconds.
- For lines from the standard input the results are printed as `<`, `=`, `>`, or `-` for `not compared`.

`python/arborder.py` is a program in Python for the same questions, which is not verified:

```bash
python3 python/arborder.py '1+2' '2+1'
```

Its tests are in `python/test_arborder.py` and need `mpmath`.

`python/transseries.py` compares two trees for large `x` also if they contain inverses. It expands the functions into
transseries, with numerical coefficients and an adjustable number of terms. This is not a proof: coefficients that are `0`
up to the chosen precision are taken for `0`. The program lists the series that it has taken for `0`, and it says
`undecided` if it finds no difference:

```bash
python3 python/transseries.py '[[1]~[1,1]]' '[1,1]'
```

With one tree it prints the expansion of `ln f(e^y)`. The options are `--terms`, `--powers`, `--digits`, `--seconds` and
`--check`. Its tests are in `python/test_transseries.py` and need `mpmath`.

## Test data for the uniform order

Each line in the files `*-pairs.txt` of the folder `tests` has the form `f ; g ; result`.

| File | Pairs |
|---|---|
| `small-pairs.txt` | all 7750 pairs of the 125 smallest trees |
| `large-pairs.txt` | 1828 random pairs of larger trees |
| `open-pairs.txt` | the 12 of these pairs with `f < g` in the uniform order for which no derivation in the smallest order is known |
| `derivations.txt` | derivations in the smallest order for 16 large pairs for which `derive.py` finds none; the format is described in `derive.py` |

Compare the results with the program `arborder` (about 80 of the large pairs are not finished within 2 seconds):

```bash
python3 tests/check_uniform.py
```

Compare them with the solver Z3, which is independent of `arborder` and decides all pairs (needs `z3-solver`):

```bash
python3 tests/check_with_z3.py
```

Search for a derivation of `f < g` in the smallest order, for two trees or for all pairs of a file. This program is not
verified, but it checks each step of the derivations that it finds:

```bash
python3 python/derive.py '[2~]~*[2]' '[2~*[2]]'
```

```bash
python3 python/derive.py tests/small-pairs.txt
```

Check the stored derivations:

```bash
python3 python/derive.py --check tests/derivations.txt
```

## Files

All names are in the namespace `Arborescent`. The files are in the folder `ArborescentNumbers`. The thesis' `x ⊕ y` is
`x + y` in Lean, and `x∼` is `x⁻¹`.

| File | Thesis | Main declarations |
|---|---|---|
| `Coppice.lean` | Def. 10, 20 | `Coppice`, `LcCoppice`, `CoppiceHom` |
| `FractionalTree.lean` | Def. 1, 28 | `CTerm`, `FracTree` |
| `PowerInverseIterated.lean` | Def. 19, 21, Prop. 38 | `PowInvFun` |
| `Conjecture16.lean` | Conj. 16 | `toPowInvFun`, `Conjecture16` |
| `Word.lean`, `Loop.lean` | Def. 25, 27 | `bracket`, `Word.ev`, `FracTree.injective_of_bracket` |
| `Difference.lean` | Prop. 67, 75, 84 | `FracTree.bracket_injective`, `FracTree.cancellative` |
| `TreeFraction.lean` | Def. 34 | `TreeFrac`, `TreeFrac.val` |
| `Reduction.lean` | Def. 32–35, Prop. 74, 76–79 | `TreeFrac.IsReduced`, `TreeFrac.reduce`, `TreeFrac.val_eq_val_iff`, `FracTree.equivReduced` |
| `ExtendDerivation.lean`, `Exponential.lean`, `Ax.lean` | | `algebraicIndependent_of_exp` |
| `FormalSeries.lean`, `ExpIndependence.lean`, `ClosedSet.lean` | | `TSeries`, `linearIndependent_expS`, `FracTree.injective_formal` |
| `Expansion.lean`, `MainTheorem.lean` | Conj. 16 | `HasExpansion`, `conjecture16` |
| `CoppiceOrder.lean` | Def. 40, Conj. 4, 13 | `IsLinearCoppiceOrder`, `IsCoppiceOrder.lt_of_add_le_add`, `Conjecture13`, `Conjecture4` |
| `OrderAtOne.lean` | Def. 44, Prop. 126, Conj. 4, 13 | `LtAtOne`, `conjecture13`, `conjecture4` |
| `SlopeSeries.lean`, `SlopeFaithful.lean` | | `SlopeSeries`, `FracTree.toSlope_injective` |
| `SlopeTopology.lean` | Def. 41, Section 8 | `SlopeSeries.completeSpace_bilateral` |
| `SlopeDense.lean`, `Completion.lean` | Section 8 | `FracTree.denseRange_toSlope`, `exists_bilateral_completion` |
| `RealPower.lean` | | `SlopeSeries.rpow` |
| `ThirdOperation.lean` | Def. 45 | `exists_third_operation` |
| `HigherOperations.lean` | Conj. 21 | `higher_operations_trivial`, `exists_topological_hypercoppice` |
| `FunctionTopology.lean` | Section 8 | `Ciu` |
| `PowerLimit.lean` | | `FracTree.mem_evalClosure` |
| `NontrivialOperations.lean` | Conj. 19, 20, 21 | `EvalCompletion`, `exists_nontrivial_hypercoppice` |
| `PolySystem.lean` | | `card_le_of_polynomial` |
| `ExpPoly.lean`, `FlowHit.lean`, `Khovanskii.lean` | | `ExpPoly`, `exists_hit`, `khovanskii` |
| `TameFunctions.lean` | | `Tame.eq_or_finite` |
| `OrderAtInfinity.lean` | Def. 18, Conj. 3, 15, 17 | `conjecture3`, `conjecture15`, `conjecture17` |
| `PolynomialFunctions.lean` | Conj. 2 | `not_conjecture2` |
| `Algorithm/Word.lean`, `Algorithm/TreeFraction.lean`, `Algorithm/Uniform.lean` | | the programs, without proofs and without Mathlib |
| `DecideEq.lean` | Section 5.3.1 | `Word.isOne_iff`, `FracTree.instDecidableEq` |
| `DecideAtOne.lean` | Def. 44 | `Word.cmpAtOne`, `Word.cmpAtOne_spec` |
| `DecideAtInfinity.lean` | Def. 17, Prop. 34 | `AddTree.cmpAtInfty`, `AddTree.cmpAtInfty_spec` |
| `ComputableRecursion.lean` | | `computable₂_of_step`, `CTerm.equivNat` |
| `ModelTheory/*.lean` | | `Language.orderedExpField`, `Theory.IsDecidable` |
| `DecideAtInfinityExp.lean` | Def. 18 | `CTerm.realize_ltSentence`, `CTerm.computable_encode_ltSentence`, `computablePred_ltAtInfty` |
| `UniformOrder.lean` | Def. 43 | `FracTree.UniformLt`, `FracTree.SmallestLt`, `FracTree.UniformIsSmallest` |
| `SmallestOrder.lean` | Def. 43, Problem 11 | `FracTree.not_uniformIsSmallest`, `FracTree.smallestLt_bracket_four` |
| `DecideUniform.lean` | | `CTerm.cmpUniform`, `CTerm.cmpUniform_spec`, `FracTree.instDecidableUniformLt` |
| `DivisionTree.lean` | Def. 21, 23, Problem 12 | `DivTree`, `DivTree.toFun`, `DivTree.toFun_injective`, `DivTree.exists_toFun_iff`, `problem12` |
| `DivisionOrder.lean` | Problem 14 | `DivTree.LtAtOne`, `DivTree.LtAtInfty`, `DivTree.two_le_encard_orders`, `FracTree.two_le_encard_orders` |
| `CancelledWord.lean` | Def. 25–27, Prop. 53 | `Word.IsCancelled`, `Word.red_eq_red_iff`, `DivTree.existsUnique_isCancelled`, `DivTree.equivCancelled` |

The three files in `ModelTheory` are copied from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(Copyright 2026 The Formal Conjectures Authors, [Apache License 2.0](ArborescentNumbers/ModelTheory/LICENSE)); only the
imports, a reference to a file name and one deprecated lemma name are changed.

## Paper

`fractional-trees.pdf` is built with pdfLaTeX. Run this command in the folder `paper` until the references are resolved:

```bash
pdflatex fractional-trees.tex
```
