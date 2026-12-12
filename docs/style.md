<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Style

Why the code of the library writes `\Conjunction`, `\forall` and `\Universe` where Rocq writes `/\`, `forall` and `Type`, and how to read it.

- **The problem.** Logic is written with symbols: ⋀, ∀, Σ. A Rocq file is plain text, and its own spellings of them, `/\`, `forall`, `~`, are short ASCII marks that are hard to tell apart at a glance. A source written in Unicode is hard to type and to search.
- **What the library does.** Its code writes a backslash word for each of them: `\Conjunction`, `\forall`, `\Sigma`, etc. A word is plain ASCII, so it is typed and searched like any other name, and an editor that conceals words draws it as its symbol.
- **What stays.** Every symbol keeps working: `/\`, `forall` and `Type` are still notations of the library, and a project that uses it may write either form. Rocq prints the symbols in goals and messages, and `\Sigma` as itself. The documents and the tests write the symbols.

```
From Principia Require Import All.

Check (\forall (A : \Prop) (B : \Prop), A \Conjunction B -> B \Conjunction A).
                                    (* forall A B : Prop, A /\ B -> B /\ A : Prop *)
```

---

## The words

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
| `\List[A]` | `List A` | ℒ, the brackets kept | U+2112 |
| `\List.Plus[A]` | `List.Plus A`, `List+ A` | ℒ⁺, the brackets kept | U+2112, U+207A |
| `\List.Fixed[n, A]` | `List.Fixed n A` | ℒ, the brackets kept | U+2112 |
| `\Universe` | `Type` | 𝒰 | U+1D4B0 |
| `\Prop` | `Prop` | 𝒰ₚ | U+1D4B0, U+209A |
| `\Verum` | `Verum` | ⊤ | U+22A4 |
| `\Falsum` | `Falsum` | ⊥ | U+22A5 |
| `\verum` | `Verum.introduction` | ⋆ | U+22C6 |
| `\beta`, in `\beta-reduction` | the rule β | β | U+03B2 |
| `\delta`, in `\delta-reduction` | the rule δ | δ | U+03B4 |
| `\iota`, in `\iota-reduction` | the rule ι | ι | U+03B9 |
| `\zeta`, in `\zeta-reduction` | the rule ζ | ζ | U+03B6 |
| `\eta`, in `\eta-expansion` | the rule η | η | U+03B7 |
| `\left` | `Projection.left`, the left argument | ⋉ | U+22C9 |
| `\right` | `Projection.right`, the right argument | ⋊ | U+22CA |

- **The arrow keeps its symbol.** `->` is written as it is, between propositions as between types.
- **Proofs have words of their own.** `a \conj b` proves `A \Conjunction B`, `f \iff g` proves `A \Biconditional B`, etc. (see [`\conj`, `\disj`, `\sej`, `\abj`](tactics/join.md)).
- **The other words of the library** stand for operations of its types, such as `\in`, `\union`, `\and` or `\map`. Each type's document lists its own.

---

## Reading the words as symbols

- **Conceal the words in the editor.** An editor that conceals text draws a word as a symbol while the file keeps the word: Neovim's `conceal`, Emacs's `prettify-symbols-mode`, or an extension of VS Code that prettifies symbols. The table above gives the code point of each symbol.
- **Conceal the common types too.** The names of the types that most statements mention read best drawn as the symbols of mathematics, each name only where it stands whole, not inside a longer name:

| Name | Drawn as | Code point |
|:---|:---|:---|
| `Nat` | ℕ | U+2115 |
| `Nat0` | ℕ₀ | U+2115, U+2080 |
| `Integer` | ℤ | U+2124 |
| `Rational` | ℚ | U+211A |
| `List` | ℒ | U+2112 |
| `Void` | 𝟘 | U+1D7D8 |
| `Unit` | 𝟙 | U+1D7D9 |

- **Do not replace the words in the source.** The library declares no notation for ⋀, ∀ or Σ, so a file whose words were replaced by their symbols no longer compiles.
- **An example.** `Json.Answer`, in `theories/Coding/Serialization/Json.v`, as Neovim shows it with its words concealed, the names of some types too (`List` as ℒ, `\Product` as ∏). The screenshot was taken on 2026-12-10 at 21:17; the code it shows may have changed since.

![Json.Answer in Neovim, its words drawn as symbols](images/concealed-json-answer.png)

---

*Last revision: 2026-12-12*
