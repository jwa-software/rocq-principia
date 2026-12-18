<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Notation

Why the code of the library writes `\Conjunction`, `\forall` and `\Universe` where Rocq writes `/\`, `forall` and `Type`, and how to read it.

- **The problem.** Logic is written with symbols: ⋀, ∀, Σ. A Rocq file is plain text, and its own spellings of them, `/\`, `forall`, `~`, are short ASCII marks that are hard to tell apart at a glance. A source written in Unicode is hard to type and to search.
- **What the library does.** Its code writes a backslash word for each of them: `\Conjunction`, `\forall`, `\Sigma`, etc. A word is plain ASCII, so it is typed and searched like any other name, and an editor that conceals words draws it as its symbol.
- **What stays.** Every symbol keeps working: `/\`, `forall` and `Type` are still notations of the library, and a project that uses it may write either form. Rocq prints the symbols in goals and messages, and a word that has no symbol of its own in Rocq, such as `\Sigma`, `\into` or `\compose`, as itself. The documents write the words in their code, as the library does, and the symbols where they show what Rocq prints; the tests write the symbols.

```
From Principia Require Import All.

Check (\forall (A : \Prop) (B : \Prop), A \Conjunction B -> B \Conjunction A).
                                    (* forall A B : Prop, A /\ B -> B /\ A : Prop *)
```

---

## The words

Each word stands for a name or a symbol that Rocq prints, and an editor that conceals it draws it as the symbol in its row. A word drawn as nothing has no symbol of its own.

### Propositions and quantifiers

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `\Conjunction` | `A /\ B` | ⋀ | U+22C0 |
| `\Disjunction` | `A \/ B` | ⋁ | U+22C1 |
| `\Sejunction` | `A _\/_ B` | ⊻ | U+22BB |
| `\Abjunction` | `A -/> B` | ↛ | U+219B |
| `\Biconditional` | `A <-> B` | ↔ | U+2194 |
| `\neg`, `\Negation` | `~ A` | ¬ | U+00AC |
| `\forall` | `forall x, p` | ∀ | U+2200 |
| `\forsome` | `forsome x, p` | ∃ | U+2203 |
| `\fun` | `fun x . body` | λ | U+03BB |
| `\Sigma` | `Sigma A B`, written `\Sigma (a : A), B a` | Σ | U+03A3 |
| `\Universe` | `Type` | 𝒰 | U+1D4B0 |
| `\Prop` | `Prop` | 𝒰ₚ | U+1D4B0, U+209A |
| `\Verum` | `Verum` | ⊤ | U+22A4 |
| `\Falsum` | `Falsum` | ⊥ | U+22A5 |

### Proofs

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `\verum` | `Verum.introduction`, the proof of `\Verum` | ⋆ | U+22C6 |
| `a \conj b` | `Conjunction.introduction a b` | ∧ | U+2227 |
| `a \disj _`, `_ \disj b` | `Disjunction.introduction_left a`, `Disjunction.introduction_right b` | ∨ | U+2228 |
| `a \sej nb`, `na \sej b` | the proofs of `A \Sejunction B` | ⊻ | U+22BB |
| `a \abj nb` | `Abjunction.introduction a nb` | | |
| `f \iff g` | `Biconditional.introduction f g` | ↔ | U+2194 |

### Types

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `\Nat` | `Nat` | ℕ | U+2115 |
| `\Nat.Fast` | `Nat.Fast` | ℕ | U+2115 |
| `\Nat0` | `Nat0` | ℕ₀ | U+2115, U+2080 |
| `\Nat0.Fast` | `Nat0.Fast` | ℕ₀ | U+2115, U+2080 |
| `\Integer` | `Integer` | ℤ | U+2124 |
| `\Rational` | `Rational` | ℚ | U+211A |
| `\Rational.Fast` | `Rational.Fast` | ℚ | U+211A |
| `\Bool` | `Bool` | 𝔹 | U+1D539 |
| `\Void` | `Void` | 𝟘 | U+1D7D8 |
| `\Unit` | `Unit` | 𝟙 | U+1D7D9 |
| `\Setoid.Decidable` | `Setoid.Decidable` | 𝕊ᵈ | U+1D54A, U+1D48 |
| `\List[A]` | `List A` | ℒ, the brackets kept | U+2112 |
| `\List.Plus[A]` | `List.Plus A`, `List+ A` | ℒ⁺, the brackets kept | U+2112, U+207A |
| `\List.Fixed[n, A]` | `List.Fixed n A` | ℒⁿ[A], the length a superscript | U+2112 |
| `\List.Heterogeneous[A, B]` | `List.Heterogeneous (A :: B :: [])` | [A × B], the commas drawn as × | U+00D7 |
| `A \Product B` | `Product A B` | ∏ | U+220F |
| `A \Coproduct B` | `Coproduct A B` | ∐ | U+2210 |
| `K \Assignment V` | `Assignment K V` | := | U+003A, U+003D |
| `A \Into B` | `Into.T A B`, the class of the conversion from `A` into `B` | ⇀ | U+21C0 |
| `A \Isomorphic B` | `Into.Isomorphism.T A B`, two conversions that undo each other | ⇌ | U+21CC |

### Values

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `a \product b` | `Product.introduction a b` | × | U+00D7 |
| `a \coproduct _`, `_ \coproduct b` | `Coproduct.introduction_left a`, `Coproduct.introduction_right b` | + | U+002B |
| `\pi_1`, `\pi_2` | `Product.first`, `Product.second` | π₁, π₂ | U+03C0, U+2081, U+2082 |
| `k \assignment v` | `Assignment.introduction k v` | | |
| `k \mapsto v` | `k \product v`, a key and its value in a map | ⟼ | U+27FC |
| `\empty` | `Emptiable.empty`, the empty collection | ε | U+03B5 |
| `a \into B`, `(\into B)` | `Into.into a`, `a` converted into `B`, and the conversion by itself | ▷ | U+25B7 |
| `\pinf`, `\ninf` | `Extended.PositiveInfinity`, `Extended.NegativeInfinity` | +∞, −∞ | U+002B, U+2212, U+221E |

### Arithmetic

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `m \add n` | `m + n`, `Add.add m n` | + | U+002B |
| `m \sub n` | `m - n`, `Sub.sub m n` | − | U+2212 |
| `m \mul n` | `m * n`, `Mul.mul m n` | ⋅ | U+22C5 |
| `m \div n` | `m /. n`, `Div.div m n` | ÷ | U+00F7 |
| `m \modulo n` | `m %. n`, `Modulo.modulo m n` | % | U+0025 |
| `m \pow n` | `m ^ n`, `Pow.pow m n` | ** | U+002A, U+002A |
| `\negate x` | `- x`, `Negate.negate x` | − | U+2212 |
| `\increment n` | `Increment.increment n` | ++ | U+002B, U+002B |
| `\decrement n` | `Decrement.decrement n` | -- | U+002D, U+002D |

### Order

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `m \precedes n` | `Ordered.precedes m n` | ≺ | U+227A |
| `m \precedes_or_equal_to n` | `Ordered.precedes_or_equal_to m n` | ⪯ | U+2AAF |
| `m \succeeds n` | `Ordered.succeeds m n` | ≻ | U+227B |
| `m \succeeds_or_equal_to n` | `Ordered.succeeds_or_equal_to m n` | ⪰ | U+2AB0 |
| `\min x y` | `Ordered.min x y` | ⨅ | U+2A05 |
| `\max x y` | `Ordered.max x y` | ⨆ | U+2A06 |

### Gates

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `\not b` | `Not.not b` | ¬ | U+00AC |
| `a \and b` | `And.and a b` | ∧ | U+2227 |
| `a \or b` | `Or.or a b` | ∨ | U+2228 |
| `a \xor b` | `Xor.xor a b` | ⊻ | U+22BB |
| `a \nand b` | `Nand.nand a b` | ⊼ | U+22BC |
| `a \nor b` | `Nor.nor a b` | ⊽ | U+22BD |
| `a \xnor b` | `Xnor.xnor a b` | ≡ | U+2261 |
| `a \implies b` | `Implies.implies a b` | → | U+2192 |
| `a \nimplies b` | `Nimplies.nimplies a b` | ↛ | U+219B |

### Collections

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `a \in c` | `Membership.BelongsTo a c` | ∈ | U+2208 |
| `a \notin c` | `~ Membership.BelongsTo a c` | ∉ | U+2209 |
| `c \ni a` | `Membership.BelongsTo a c` | ∋ | U+220B |
| `c \notni a` | `~ Membership.BelongsTo a c` | ∌ | U+220C |
| `s \included_in t` | `Inclusion.IncludedIn s t` | ⊆ | U+2286 |
| `t \includes s` | `Inclusion.IncludedIn s t` | ⊇ | U+2287 |
| `s \union t` | `Menge.union s t` | ∪ | U+222A |
| `s \intersection t` | `Menge.intersection s t` | ∩ | U+2229 |
| `s \difference t` | `Menge.difference s t` | ∖ | U+2216 |
| `\cardinality c` | `Sized.cardinality c` | ξ | U+03BE |

### Functors and monads

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `f \map x` | `Functor.map f x` | ⊙ | U+2299 |
| `fs \ap xs` | `Applicative.ap fs xs` | ⊛ | U+229B |
| `m \bind f` | `Monad.bind m f` | ⊚ | U+229A |
| `\pure a` | `Applicative.pure a` | η | U+03B7 |

### Combinators

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `\identity x` | `Combinator.identity x`, which is `x`; the combinator I | | |
| `f \compose g` | `Combinator.compose f g`, the function `\fun x . f (g x)`; the combinator B | ∘ | U+2218 |
| `\swap f` | `Combinator.swap f`, the function `\fun y x . f x y`; the combinator C | ⤨ | U+2928 |
| `f \compose.strong g` | `Combinator.compose.strong f g`, the function `\fun x . f x (g x)`; the combinator S | ∘꟱ | U+2218, U+A7F1 |
| `\tau_{1, 4} f` | `Transposition.transpose f`, the function `f` with its first and fourth argument exchanged, `\fun x4 x2 x3 x1 . f x1 x2 x3 x4`; any two places, counted from one | τ₁,₄ | U+03C4, U+2081, U+2084 |

### Projections

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `a \left b` | `Projection.left a b`, the left argument | ⋉ | U+22C9 |
| `a \right b` | `Projection.right a b`, the right argument | ⋊ | U+22CA |

### Languages

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `\lambda<{ t }>` | a term of the lambda calculus, written in its own syntax | λ, the brackets kept | U+03BB |
| `\simple<{ a }>` | a simple type of the lambda calculus | | |
| `\imp<{ c }>` | a program of Imp | | |
| `\pointer<{ c }>` | a program of Imp with pointers | | |

### Rules of computation

| Word | Stands for | Drawn as | Code point |
|:---|:---|:---|:---|
| `\beta`, in `\beta-reduction` | the rule β | β | U+03B2 |
| `\delta`, in `\delta-reduction` | the rule δ | δ | U+03B4 |
| `\iota`, in `\iota-reduction` | the rule ι | ι | U+03B9 |
| `\zeta`, in `\zeta-reduction` | the rule ζ | ζ | U+03B6 |
| `\eta`, in `\eta-expansion` | the rule η | η | U+03B7 |

- **The arrow keeps its symbol.** `->` is written as it is, between propositions as between types.
- **A word stands whole.** A type's word is written only where the type stands by itself: a path keeps the name (`Nat0.add`, `Integer.Law.addition.commutativity`), and so do the commands that take a name (`Register`, `Arguments`, `Bind Scope`).
- **A function by itself** is its word or its symbol in parentheses: `(\add)`, `(\map)`, `(\in)`, `(<)`. A word that reads another one backward has its own, `(\ni)` for `(\in)`, `(\includes)` for `(\included_in)`, `(>)` for `(<)`, and so has a negated one, `(\notin)`. `( * )` and `( ** )` are written with spaces, since `(*` opens a comment.

---

## Reading the words as symbols

- **Conceal the words in the editor.** An editor that conceals text draws a word as a symbol while the file keeps the word: Neovim's `conceal`, Emacs's `prettify-symbols-mode`, or an extension of VS Code that prettifies symbols. The table above gives the code point of each symbol.
- **Do not replace the words in the source.** The library declares no notation for ⋀, ∀ or Σ, so a file whose words were replaced by their symbols no longer compiles.
- **An example.** `Json.Answer`, in `theories/Coding/Serialization/Json.v`, as Neovim shows it with its words concealed (`\List` as ℒ, `\Product` as ∏). The screenshot was taken on 2026-12-10 at 21:17; the code it shows may have changed since.

![Json.Answer in Neovim, its words drawn as symbols](images/concealed-json-answer.png)

---

*Last revision: 2026-12-18*
