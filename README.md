# Arborescent Numbers in Lean

Lean 4 / Mathlib formalisation around H. Trappmann,
[*Arborescent Numbers: Higher Arithmetic Operations and Division Trees*](https://publishup.uni-potsdam.de/opus4-ubp/frontdoor/index/index/docId/1411)
(University of Potsdam, 2007).

The first goal is Conjecture 16: the coppice `P°_I` of power-inverse-iterated functions is
isomorphic to the coppice `F` of fractional trees.

## Status

The definitions and the exact statement are in place. **The conjecture is not proved in Lean yet**:
`Conjecture16` is a `Prop`, not a theorem.

| File | Thesis | Content |
|---|---|---|
| `ArborescentNumbers/Coppice.lean` | Def. 10, 20 | coppices, left-commutative coppices, homomorphisms |
| `ArborescentNumbers/FractionalTree.lean` | Def. 1, 28 | `F` (`FracTree`) and its universal property |
| `ArborescentNumbers/PowerInverseIterated.lean` | Def. 19, 21, Prop. 38 | `P°_I` (`PowInvFun`), shown to match Def. 19 literally |
| `ArborescentNumbers/Conjecture16.lean` | Conj. 16 | the universal map `π : F → P°_I`, its surjectivity, the statement |

Notation: the thesis' `x ⊕ y` is `x + y` and `x∼` is `x⁻¹`. In `P°_I`, `(f + g)(x) = g(x) ^ f(x)` and
`f * g` is the composition `f ∘ g`.

## Building

```bash
lake exe cache get
```

```bash
lake build
```
