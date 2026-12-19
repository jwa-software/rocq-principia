<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# The tactic language

A proof in Principia is written **forward**: each step derives a new fact from the facts at hand, and the last step gives the goal the fact that proves it. Rocq's own tactics are not loaded; the library declares every tactic a proof uses.

---

## A proof at a glance

```
From Principia Require Import Coding.All.

Example chaining
  : \forall (A : \Prop) (B : \Prop) (C : \Prop), (A -> B) -> (B -> C) -> A -> C.
Proof.
  intros A B C f g a.
  modus ponens f, a |- b.
  modus ponens g, b |- c.
  ipso c.
Qed.
```

- **Each step goes forward.** `modus ponens f, a |- b` derives `b : B` from `f : A -> B` and `a : A`. No step turns the goal into the premises of a lemma, as Rocq's `apply` does.
- **The tactics are the library's.** `ipso c` closes the goal with `c`, where Rocq writes `exact c`; `exact` itself is an `Unbound value`.
- **Principia writes context names bare unless they also name globals.** Here `f` is the hypothesis that `intros` introduced. If a global named `f` were in scope, the proof would write `&f` for the hypothesis. By default the tactics accept either spelling.

---

## The tactics

Each tactic has a page. A page shows the state before and after the tactic as Rocq prints it, each of its forms, and each of its errors with the message.

**The context**

| Tactic | What it does |
|:---|:---|
| [`intro`, `intros`](tactics/intro.md) | Move the variables and the premises of the goal into the context. |
| [`extro`, `extros`](tactics/extro.md) | Move items of the context back into the goal. |
| [`mv`, `rm`](tactics/mv-rm.md) | Rename an item of the context. Remove items of the context. |
| [`let`, `let proof`](tactics/let.md) | Name a term. Name a proof. |
| [`lemma`](tactics/lemma.md) | State a fact in the middle of a proof, and prove it in a block. |
| [`exue`](tactics/exue.md) | Take the outermost constructor off an equation: from `C a = C b`, add `a = b`. |

**The goal**

| Tactic | What it does |
|:---|:---|
| [`ipso`](tactics/ipso.md) | Close the goal with a proof of it. |
| [`ut supra`](tactics/ut-supra.md) | Close the goal with the first item of the context that proves it, the premises of the goal included. |
| [`quod idem est`](tactics/quod-idem-est.md) | Close a goal `a = b` when `a` and `b` compute to the same term. |
| [`ex ... quodlibet`](tactics/ex-falso-quodlibet.md) | Close any goal with a proof of something impossible. |
| [`quod est absurdum`](tactics/quod-est-absurdum.md) | Close any goal with the first item of the context that is impossible, the premises of the goal included. |
| [`per reflexionem`](tactics/per-reflexionem.md) | Close a goal by computing the test that decides it. |
| [`try`](tactics/try.md) | Close the goal with the first tactic of a list that closes it. |
| [`match`](tactics/match.md) | Split a proof into cases, one for each constructor. With `by <eliminator>` after `end`, an induction. |
| [`divide et impera`](tactics/divide-et-impera.md) | Split a goal whose type has one constructor into one goal for each argument of it. |
| [`exists`](tactics/exists.md) | Prove a goal `\forsome x, P x` by a value for `x`. |
| [`conj`, `disj`, `sej`, `abj`](tactics/join.md) | Close a goal with a connective by proofs about its sides. |

**Statements**

| Tactic | What it does |
|:---|:---|
| [`simpl`](tactics/simpl.md) | Compute. |
| [`unfold`](tactics/unfold.md) | Write the body of a definition for its name. |
| [`apply \beta-reduction`, `\delta-reduction`, `\iota-reduction`, `\zeta-reduction`, `\eta-expansion`](tactics/reductions-and-expansion.md) | Apply one rule of computation, and nothing else. |
| [`leibniz`](tactics/leibniz.md) | Rewrite by an equation. |
| [`euclid`](tactics/euclid.md) | Write a derivation as a chain of formulas, each with its reason. |
| [`mutatis mutandis`](tactics/mutatis-mutandis.md) | Move a statement about one type into another type, through a conversion. |

**The rules of logic**

| Tactic | What it does |
|:---|:---|
| [`modus ponens` and the other moods](tactics/modus.md) | Conclude from a statement with a connective and a statement about one of its sides. |
| [`hs`, `barbara`](tactics/syllogism.md) | Join two premises that have a middle term. |
| [`\conj`, `\disj`, `\sej`, `\abj`](tactics/join.md) | Build a statement with a connective from proofs about its sides. |
| [`refl`, `symm`, `trans`, `congru`](tactics/equality.md) | The rules of `=`. |
| [`dni`, `tnr`, `de morgan`, `dne`](tactics/negation.md) | The rules of `~`. |

---

## From Rocq's tactics to these

| Rocq | Here |
|:---|:---|
| `intro`, `intros` | [The same](tactics/intro.md) |
| `exact h` | [`ipso h`](tactics/ipso.md) |
| `reflexivity` | [`quod idem est`](tactics/quod-idem-est.md) |
| `split` | [`divide et impera`](tactics/divide-et-impera.md) |
| `left`, `right` | [`disj a, _` and `disj _, b`](tactics/join.md), which also close the goal |
| `exists w` | [`exists w`](tactics/exists.md) |
| `contradiction h`, `discriminate h` | [`ex h quodlibet`](tactics/ex-falso-quodlibet.md) |
| `contradiction`, `discriminate` | [`quod est absurdum`](tactics/quod-est-absurdum.md) |
| `injection h as k` | [<code>exue h &#124;- k</code>](tactics/exue.md), one constructor at a line |
| <code>destruct h as [a &#124; b] eqn:e</code> | [<code>match h with &#124; a &#124; b end &#124;- e</code>](tactics/match.md) |
| <code>induction n as [&#124; n' IH] using Nat.induction</code> | [<code>match n with &#124; One &#124; Successor (n' by IH) end by Nat.induction</code>](tactics/match.md) |
| <code>rewrite e in h &#124;- *</code> | [<code>leibniz e in h &#124;- *</code>](tactics/leibniz.md) |
| `unfold d in h` | [`unfold d in h`](tactics/unfold.md) |
| `simpl in h`, `simpl` | [`simpl h`, `simpl`](tactics/simpl.md) |
| `pose (x := t)`, `set (x := t) in h` | [`let x := t`, `let x := t in h`](tactics/let.md) |
| `pose proof t as p` | [`let proof p := t`](tactics/let.md) |
| `assert (h : T)` | [`lemma h : T.`](tactics/lemma.md) |
| `rename h into g`, `clear h` | [`mv h g`, `rm h`](tactics/mv-rm.md) |
| `revert h`, `generalize dependent h` | [`extro h`, `extros h1 h2`](tactics/extro.md) |
| `symmetry in h`, `symmetry` | [`symm in h`, <code>symm in &#124;- *</code>](tactics/equality.md) |
| <code>solve [a &#124; b]</code>, <code>try solve [a &#124; b]</code> | [<code>try [a &#124; b]</code>, <code>try? [a &#124; b]</code>](tactics/try.md) |

Some tactics of Rocq have no counterpart, because a proof here names every fact it uses:

| Rocq | What to write |
|:---|:---|
| `apply f` | The step forward: [`ipso (f h)`](tactics/ipso.md), once `f h` proves the goal |
| `apply f in h`, `specialize (f h)` | [`let proof p := f h`](tactics/let.md) |
| `assumption` | [`ut supra`](tactics/ut-supra.md), or [`ipso h`](tactics/ipso.md) with the hypothesis named |
| `exfalso` | [`ex (n a) quodlibet`](tactics/ex-falso-quodlibet.md), from `a : A` and `n : ~ A` |
| `auto`, `trivial` and every other search | Nothing: no tactic looks for a proof |

**The grammar of a tactic** opens the file that declares it, which is named after the tactic in capitals: `theories/Tactic/IPSO.v`, `theories/Core/Tactic/SYMM.v`.

---

## Rules of inference

The rules of logic are written by their names. `f`, `g`, `h`, `a` and the like stand for proofs of the premises:

| Rule | From | Concludes | Written |
|:---|:---|:---|:---|
| [Modus ponens](tactics/modus.md) | `A -> B`, `A` | `B` | `modus ponens f, a` |
| [Modus tollens](tactics/modus.md) | `A -> B`, `\neg B` | `\neg A` | `modus tollens f, nb` |
| [Modus tollendo ponens](tactics/modus.md) | `A \Disjunction B`, `\neg A` | `B` | `modus tollendo ponens h, na` |
| [Modus ponendo tollens](tactics/modus.md) | `\neg (A \Conjunction B)`, `A` | `\neg B` | `modus ponendo tollens h, a` |
| [Modus aequans](tactics/modus.md) | `A \Biconditional B`, `A` | `B` | `modus aequans e, a` |
| [Hypothetical syllogism](tactics/syllogism.md) | `A -> B`, `B -> C` | `A -> C` | `hs f, g` |
| [Barbara](tactics/syllogism.md) | `\forall x, M x -> P x`, `\forall x, S x -> M x` | `\forall x, S x -> P x` | `barbara mp, sm` |
| [Double negation introduction](tactics/negation.md) | `A` | `\neg \neg A` | `dni a` |
| [Triple negation reduction](tactics/negation.md) | `\neg \neg \neg A` | `\neg A` | `tnr h` |
| [De Morgan](tactics/negation.md) | `\neg (A \Disjunction B)` | `(\neg A) \Conjunction (\neg B)` | `de morgan h` |

The laws of `=` and the introductions of the connectives are written the same way:

| Rule | From | Concludes | Written |
|:---|:---|:---|:---|
| [Reflexivity](tactics/equality.md) | -- | `x = x` | `refl x` |
| [Symmetry](tactics/equality.md) | `x = y` | `y = x` | `symm e` |
| [Transitivity](tactics/equality.md) | `x = y`, `y = z` | `x = z` | `trans e1, e2` |
| [Congruence](tactics/equality.md) | `x = y` | `f x = f y` | `congru f, e` |
| [Conjunction](tactics/join.md) | `A`, `B` | `A \Conjunction B` | `a \conj b` |
| [Disjunction](tactics/join.md) | `A` | `A \Disjunction B` | `a \disj _` |
| [Sejunction](tactics/join.md) | `A`, `\neg B` | `A \Sejunction B` | `a \sej nb` |
| [Abjunction](tactics/join.md) | `A`, `\neg B` | `A \Abjunction B` | `a \abj nb` |

**A rule is a term or a tactic.** Bare, it is a term, which stands where its conclusion is wanted: `ipso (modus tollens f, nb)`. Followed by `|- <p>`, it is a tactic that adds the conclusion to the context under the name `<p>`. The page of each rule shows the two forms. The introductions of the connectives are terms only, written between their proofs; `let proof <p> := a \conj b.` adds one to the context.

**An equation may be given the other way round.** `ipso`, the second premise of every modus and each side of `conj`, `disj`, `sej` and `abj` also take an equation flipped, beneath any number of `~`:

- with `e : a = b`, `ipso e` closes `b = a`;
- with `e : a = b` and `c : C`, `conj e, c` closes `b = a \Conjunction C`;
- with `h : b = a -> P`, `modus ponens h, e` proves `P`;
- with `n : ~ (a = b)`, `ipso n` closes `\neg (b = a)`.

The proof is read as written first; when both readings fail, the error is the first one. `leibniz`, `trans` and `let` take their equation as written, since they build something new from it. Only `leibniz?` finds the direction itself, for several equations whose directions differ: with `e : a = b`, it puts `b` for `a` where `a` occurs in the goal, and otherwise `a` for `b`.

---

## A derivation written out

A run of `leibniz` steps names the laws it uses and leaves the reader to work out what each one makes of the formula. **`euclid` writes the derivation as a chain**: every step shows the formula it reaches and the reason for it.

```
From Principia Require Import Types.All.

Local Open Scope principia_nat0_scope.

Example rotating
  : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0), (a \add b) \add c = c \add (b \add a).
Proof.
  intros a b c.
  euclid (a \add b) \add c
    = (b \add a) \add c   per Nat0.Law.addition.commutativity a b
    = c \add (b \add a)   per Nat0.Law.addition.commutativity (b \add a) c.
Qed.
```

A chain also takes steps with an order (`<`, `<=`, `>`, `>=`) and with `->` and `<->`. The page of [`euclid`](tactics/euclid.md) shows each kind of step, the three forms of a chain and its errors.

---

## Branches closed in one line

A case analysis gives one goal for each constructor. `Month` has twelve, and eleven of the twelve branches of this proof close in the same way. **`try` closes each goal with the first tactic of its list that closes it**, so one line closes all twelve:

```
Example last
  : \forall (m : Month), Month.next m = Month.January -> m = Month.December.
Proof.
  intros m e.
  match m with | | | | | | | | | | | | end; unfold Month.next in e;
    try [ex e quodlibet | quod idem est].
Qed.
```

The page of [`try`](tactics/try.md) shows the twelve goals, the same proof without `try`, and the forms `try?` and `try verbose`.

---

## Principles

1. **The closing tactics compute; a step that changes a statement is written.**
   - `quod idem est` closes `a = b` when the two sides compute to the same term.
   - `ex h quodlibet` computes the statement of `h`, then needs the empty type or a clash of constructors.
   - `ipso h` closes the goal when the statement of `h` computes to it.
   - `leibniz` takes an equation given whole, never a law left to be instantiated.

   A step that changes a statement by computing is written out, with `unfold` or `simpl`, or as the term `simpl h`, which is `h` with its type reduced: `leibniz (simpl e) in |- *`.
2. **Every refusal says what and where**, in the tactic's own words: `unfold: negate does not occur in h`, `rm: the goal depends on n, so it cannot be cleared`.
3. **The same [rule for context names](../STYLE.md#b4----context-names-and-globals) applies in a term and in a tactic argument.** Write `h` for a hypothesis, a local definition or a type introduced by `intros`. Write `&h` if Rocq can also resolve `h` as a global at that point, whether imported or declared earlier in the file. A name being introduced and the closing proof `facto` stay bare.

   When folding or unfolding a local definition, `&` is part of the syntax of [`let`](tactics/let.md), [`unfold`](tactics/unfold.md) and [`apply δ-reduction`](tactics/reductions-and-expansion.md).

   The default setting, `NonStrict`, accepts both spellings. The optional command `Ltac2 Set Local.checking := Strict` requires `&` on every reference to the context except `facto`, even when no global shares the name. The diagnostic reads `<tactic>: h is in the context; write &h`.
4. **A type has one eliminator, its `induction`, written by hand.** A file that declares a type opens with `Unset Elimination Schemes.` under `#[local]`, so Rocq generates none of its own: `Nat.T_ind` does not exist, and `match ... by Nat.induction` names the only one there is. The flag is local to the file, so your own types keep the eliminators Rocq generates for them.

---

## Moving a statement into another type

**`mutatis mutandis` moves a statement about one type into another type, through a conversion and its laws.** So far the library gives them for its binary number types: a statement about `Nat0.Fast` moves into `Nat0`, where the laws are.

```
Example moving
  : \forall (a : \Nat0.Fast) (d : \Nat.Fast),
      (a < Nat0.Fast.Positive d -> a \modulo d = a)%nat0_fast.
Proof.
  intros a d h.
  mutatis mutandis (Nat0.Fast -> Nat0) in h |- *.
  ipso (Nat0.Law.modulo.identity _ _ h).
Qed.
```

The page of [`mutatis mutandis`](tactics/mutatis-mutandis.md) shows what moves and what does not, and how a type of your own joins the tactic.

---

## Classical logic

**`dne`, double negation elimination, concludes `A` from `\neg \neg A`.** It is classical, so it comes with the axiom and not with the other rules: it exists only after `From Principia Require Import Axioms.All`. It is written like `dni`, and on the goal `dne in |- *` turns `A` into `\neg \neg A`, which is proof by contradiction. See the page of [`dni`, `tnr`, `de morgan` and `dne`](tactics/negation.md), and [Layout](layout.md#the-layer-of-axioms).

---

## How the language is built

- **The proof mode is Ltac2.** `theories/Tactic/Ltac.v` exports `Ltac2.Init` and never `Ltac2.Notations`, the file that declares the syntax of Rocq's tactics. A tactic therefore exists only once the library declares it; `intro` and `intros` are borrowed as they are.
- **Every file with a proof imports the language**, through `Core.All` or `Tactic.All`. A file that does not is in Rocq's default proof mode, with Rocq's own tactics.
- **`Principia.Tactic`** declares the tactics that name no definition of the library, and **`Core.Tactic`**, inside `Principia.Core`, those that apply the laws of `Core`.
- **Each tactic has its file.** The moods, the syllogisms and the introductions each have a folder: `Core/Tactic/Modus/MODUS_PONENS.v`, `Core/Tactic/Syllogism/BARBARA.v`, `Core/Tactic/Join/CONJ.v`.

**`let` and `match` take over Ltac2's own `let ... in` and `match ... with ... end`.** In a proof, and in any file that imports `Tactic.All` or `Core.All`, those Ltac2 constructs no longer parse. Ltac2 code is therefore written only in files that import `Tactic.Ltac` and no tactic file, as the files of `Principia.Tactic` and `Core.Tactic` do. A function that several tactics share lives in `Tactic/Auxiliary.v`; `Tactic/Local.v` holds the `&` check and its switch.

---

*Last revision: 2026-12-19*
