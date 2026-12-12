<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `hs` and `barbara`

A syllogism joins two premises that have one term in common, the middle term. The conclusion goes from the start of one premise to the end of the other and does not contain the middle term. `hs` joins `A -> B` and `B -> C` into `A -> C`. `barbara` joins two statements about every `x`. The names are from traditional logic ([Name](#name)). Rocq has no tactics with these names.

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Example joined : \forall (A : \Prop) (B : \Prop) (C : \Prop), (A -> B) -> (B -> C) -> A -> C.
Proof.
  intros A B C f g.
```

```
  A, B, C : Prop
  f : A -> B
  g : B -> C
  ============================
  A -> C
```

`B` is the middle term. After `hs &f, &g |- h.`, the conclusion is in the context with the name `h`:

```
  A, B, C : Prop
  f : A -> B
  g : B -> C
  h : A -> C
  ============================
  A -> C
```

---

## The two syllogisms

| Syllogism | First premise | Second premise | Conclusion |
|:---|:---|:---|:---|
| `hs` | `A -> B` | `B -> C` | `A -> C` |
| `barbara` | `\forall x, M x -> P x` | `\forall x, S x -> M x` | `\forall x, S x -> P x` |

- **`hypothetical syllogism` is the long name of `hs`.**
- **The premises have a fixed order.** For `hs`, the first premise ends with the middle term and the second premise starts with it. For `barbara`, the premise with `M x -> P x` is first, as in traditional logic.

`barbara`, with `M`, `P`, `S : Nat -> Prop`:

```
  M, P, S : Nat -> Prop
  mp : forall x : Nat, M x -> P x
  sm : forall x : Nat, S x -> M x
  ============================
  forall x : Nat, S x -> P x
```

After `barbara &mp, &sm |- sp.`:

```
  M, P, S : Nat -> Prop
  mp : forall x : Nat, M x -> P x
  sm : forall x : Nat, S x -> M x
  sp : forall x : Nat, S x -> P x
  ============================
  forall x : Nat, S x -> P x
```

---

## The two forms

**With `|- <name>` a syllogism is a tactic.** It adds the conclusion to the context. The name must be new.

**Without `|-` a syllogism is a term.** It is a proof of the conclusion, and it stands where a proof stands:

| Line | Effect |
|:---|:---|
| `ipso (hs &f, &g).` | Closes the goal `A -> C`. |
| `ipso (barbara &mp, &sm).` | Closes the goal `forall x : Nat, S x -> P x`. |
| `ipso (hs (hs &f, &g), &h).` | With `f : A -> B`, `g : B -> C`, `h : C -> D`, closes the goal `A -> D`. A syllogism can be a premise of another syllogism. |

---

## Errors

In the state `A, B, C : Prop`, `f : A -> B`, `g : B -> C`, with the goal `A -> C`, unless the cause gives another state. The messages are Rocq's.

| Line | Cause | Message |
|:---|:---|:---|
| <code>hs &amp;g, &amp;f &#124;- h.</code> | The premises are exchanged. After `g : B -> C`, the second premise must start with `C` | `The term "f" has type "A -> B" while it is expected to have type "C -> ?C" (cannot unify "A" and "C").` |
| <code>hs &amp;f, &amp;g &#124;- f.</code> | `f` is in the context | `f is already used.` |
| `hs &f, &g.` | Without <code>&#124;-</code> a syllogism is a term, and a term is not a line of a proof | <code>Syntax error: '&#124;-' expected after [constr] (in [ltac2_expr]).</code> |
| <code>barbara &amp;sm, &amp;mp &#124;- sp.</code> | `mp : forall x : Nat, M x -> P x`, `sm : forall x : Nat, S x -> M x`. The premises are exchanged | `The term "mp" has type "forall x : Nat, M x -> P x" while it is expected to have type "forall x : Nat, M x -> S x" (cannot unify "P x" and "S x").` |
| <code>hs &amp;sm, &amp;mp &#124;- sp.</code> | The same `mp` and `sm`. `hs` joins statements `A -> B`, not statements about every `x` | `The term "sm" has type "forall x : Nat, S x -> M x" while it is expected to have type "?A -> ?B" (unable to find a well-typed instantiation for "?A": cannot ensure that "Set" is a subtype of "Prop").` |

---

## Limits

- A syllogism finds no premise. The line gives the two premises.
- `hs`, `hypothetical`, `syllogism` and `barbara` are keywords. No variable, hypothesis or definition can have one of these names.

---

## Name

**`hs`** is short for *hypothetical syllogism*. A hypothetical statement is a statement with "if": `A -> B` says "if `A`, then `B`". The syllogism joins two of them.

**Barbara** is a name from a verse in Latin that students of logic learned in the Middle Ages. The verse is in a textbook of logic from the thirteenth century. Each name in the verse stands for one form of syllogism. The vowels of the name give the kind of each of its three statements, and the vowel `a` stands for a statement of the form "all S are P". B**a**rb**a**r**a** has three: two premises and a conclusion of that form. An example: all humans are mortal, all Greeks are humans, so all Greeks are mortal.

In the tactic, "all M are P" is written `\forall x, M x -> P x`.

---

## Grammar

The headers of [`HS.v`](../../theories/Core/Tactic/Syllogism/HS.v) and [`BARBARA.v`](../../theories/Core/Tactic/Syllogism/BARBARA.v) in `theories/Core/Tactic/Syllogism/`.

---

*Last revision: 2026-12-12*
