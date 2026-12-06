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
  : forall (A : Prop) (B : Prop) (C : Prop), (A -> B) -> (B -> C) -> A -> C.
Proof.
  intros A B C f g a.
  modus ponens &f, &a |- b.
  modus ponens &g, &b |- c.
  ipso &c.
Qed.
```

- **Each step goes forward.** `modus ponens &f, &a |- b` derives `b : B` from `f : A -> B` and `a : A`. No step turns the goal into the premises of a lemma, as Rocq's `apply` does.
- **The tactics are the library's.** `ipso &c` closes the goal with `c`, where Rocq writes `exact c`; `exact` itself is an `Unbound value`.
- **`&` marks a name of the proof context.** `&f` is the `f` that `intros` introduced, told apart from a name of the library, which is written bare. The mark is optional: a bare `f` is accepted too. Only a file that sets `Ltac2 Set Local.checking := Strict` has to write it.

---

## From Rocq's tactics to these

| Rocq | Here |
|:---|:---|
| `intro`, `intros` | The same |
| `exact h` | `ipso &h` |
| `reflexivity` | `quod idem est` |
| `split` | `divide et impera` |
| `left`, `right` | The terms `disjoin a, _` and `disjoin _, b` |
| `exists w` | `exists &w` |
| `contradiction h`, `discriminate h` | `ex &h quodlibet` |
| <code>destruct h as [a &#124; b] eqn:e</code> | <code>match &amp;h with &#124; a &#124; b end &#124;- e</code> |
| <code>induction n as [&#124; n' IH] using Nat.induction</code> | <code>match &amp;n with &#124; One &#124; Successor (n' by IH) end per Nat.induction</code> |
| <code>rewrite e in h &#124;- *</code> | <code>leibniz &amp;e in &amp;h &#124;- *</code> |
| `unfold d in h`, `simpl in h` | `simpl d in &h`, `simpl in &h` |
| `pose (x := t)`, `set (x := t) in h` | `let x := t`, `let x := t in &h` |
| `pose proof t as p` | `let proof p := t` |
| `assert (h : T)` | `lemma h : T.` |
| `rename h into g`, `clear h` | `mv &h g`, `rm &h` |
| `revert h`, `generalize dependent h` | `extro &h`, `extros &h1 &h2` |
| `symmetry in h`, `symmetry` | `symm in &h`, <code>symm in &#124;- *</code> |
| <code>solve [a &#124; b]</code>, <code>try solve [a &#124; b]</code> | `try a, b`, `try? a, b` |

Some tactics of Rocq have no counterpart, because a proof here names every fact it uses:

| Rocq | What to write |
|:---|:---|
| `apply f` | The step forward: `ipso (f &h)`, once `f &h` proves the goal |
| `apply f in h`, `specialize (f h)` | `let proof p := f &h` |
| `assumption` | `ipso &h`, with the hypothesis named |
| `exfalso` | `ex (&n &a) quodlibet`, from `a : A` and `n : ~ A` |
| `auto`, `trivial` and every other search | Nothing: no tactic looks for a proof |

**The grammar of a tactic** opens the file that declares it, which is named after the tactic in capitals: `theories/Tactic/IPSO.v`, `theories/Core/Tactic/SYMM.v`.

---

## Rules of inference

The rules of logic are written by their names. `f`, `g`, `h`, `a` and the like stand for proofs of the premises:

| Rule | From | Concludes | Written |
|:---|:---|:---|:---|
| Modus ponens | `A -> B`, `A` | `B` | `modus ponens &f, &a` |
| Modus tollens | `A -> B`, `~ B` | `~ A` | `modus tollens &f, &nb` |
| Modus tollendo ponens | `A \/ B`, `~ A` | `B` | `modus tollendo ponens &h, &na` |
| Modus ponendo tollens | `~ (A /\ B)`, `A` | `~ B` | `modus ponendo tollens &h, &a` |
| Modus aequans | `A <-> B`, `A` | `B` | `modus aequans &e, &a` |
| Hypothetical syllogism | `A -> B`, `B -> C` | `A -> C` | `hs &f, &g` |
| Barbara | `forall x, M x -> P x`, `forall x, S x -> M x` | `forall x, S x -> P x` | `barbara &mp, &sm` |
| Double negation introduction | `A` | `~ ~ A` | `dni &a` |
| Triple negation reduction | `~ ~ ~ A` | `~ A` | `tnr &h` |
| De Morgan | `~ (A \/ B)` | `~ A /\ ~ B` | `de morgan &h` |

The laws of `=` and the introductions of the connectives are written the same way:

| Rule | From | Concludes | Written |
|:---|:---|:---|:---|
| Reflexivity | -- | `x = x` | `refl &x` |
| Symmetry | `x = y` | `y = x` | `symm &e` |
| Transitivity | `x = y`, `y = z` | `x = z` | `trans &e1, &e2` |
| Congruence | `x = y` | `f x = f y` | `congru &f, &e` |
| Conjunction | `A`, `B` | `A /\ B` | `conjoin &a, &b` |
| Disjunction | `A` | `A \/ B` | `disjoin &a, _` |
| Sejunction | `A`, `~ B` | `A _\/_ B` | `sejoin &a, &nb` |
| Abjunction | `A`, `~ B` | `A -/> B` | `abjoin &a, &nb` |

- **A rule is a term or a tactic.** Bare, it is a term, which stands where its conclusion is wanted and nests: `ipso (modus tollens &f, &nb)`, `hs (hs &f, &g), &h`. Followed by `|- <p>`, it is a tactic that adds the conclusion to the context under the name `<p>`.
- **The premises keep their order**, the connective first.
- **A rule on a disjunction, a conjunction or a biconditional reads either side**: `modus tollendo ponens` also concludes `A` from `A \/ B` and `~ B`.

**An equation may be given the other way round.** `ipso` and the second premise of every modus also take an equation flipped, beneath any number of `~`:

- with `e : a = b`, `ipso &e` closes `b = a`;
- with `h : b = a -> P`, `modus ponens &h, &e` proves `P`;
- with `n : ~ (a = b)`, `ipso &n` closes `~ (b = a)`.

The proof is read as written first; when both readings fail, the error is the first one. `leibniz`, `trans` and `let` take their equation as written, since they build something new from it. Only `leibniz?` finds the direction itself: with `e : a = b`, `leibniz? &e in |- *` puts `b` for `a` where `a` occurs in the goal, and otherwise `a` for `b`.

---

## A derivation written out

A run of `leibniz` steps names the laws it uses and leaves the reader to work out what each one makes of the formula. **`euclid` writes the derivation as a chain**: every step shows the formula it reaches and the reason for it.

```
From Principia Require Import Types.All.

Local Open Scope principia_nat0_scope.

Example rotating
  : forall (a : Nat0) (b : Nat0) (c : Nat0), (a + b) + c = c + (b + a).
Proof.
  intros a b c.
  euclid (&a + &b) + &c
    = (&b + &a) + &c   per Nat0.addition.commutativity &a &b
    = &c + (&b + &a)   per Nat0.addition.commutativity (&b + &a) &c.
Qed.

Example squeezed
  : forall (n : Nat0) (u : Nat0), n < u * u -> u * u <= n -> Falsum.
Proof.
  intros n u beyond within.
  euclid &n
    <  &u * &u   per &beyond
    <= &n        per &within
    |- loop.
  ex (Nat0.order.strict.irreflexivity &n &loop) quodlibet.
Qed.
```

- **A step is a relation, the formula it reaches, and its reason after `per`.** Neither the formula nor the reason takes parentheses.
- **A step with `=` rewrites.** Its reason is an equation, and the step holds when the formula before it, with one side of the equation replaced by the other, is the formula written. The equation is read as written or the other way round, whichever gives the step, since the formula the step reaches is written down. Several reasons separated by commas are used in turn, and `per definitionem` says that the two formulas are the same by computation.
- **A step with an order or a connective is proved by its reason**: `<` and `<=`, `>` and `>=`, `->` and `<->`. Steps of `<` and `<=` together state `<`, as `squeezed` does; steps of `->` and `<->` together state `->`.
- **The chain has three forms.** Alone, it closes the goal. Ended by `|- <p>`, it adds what it states to the context as `<p>`. Inside a term it is a term: `let proof h : a < c := euclid ...`, `ipso (euclid ...)`.
- **Any relation with an infix symbol can be given steps.** The file that defines the relation declares them, as `theories/Relation/Lattice.v` does for the order of a lattice, `[=` and `[[`; two steps of one relation join by its instance of `Transitive`.
- **It adds no power and finds no reason.** The proof is the one that `leibniz`, `trans` and the laws of the order give, and every step names its own reason. A formula that itself holds a relation, such as an equation inside a chain of `->`, takes parentheses.

The header of `theories/Core/Tactic/EUCLID.v` gives the whole grammar and what the tactic refuses.

---

## Branches closed in one line

A case analysis gives one goal for each constructor. `Month` has twelve, so this proof has twelve branches, and eleven of them say the same thing:

```
Example last
  : forall (m : Month), Month.next m = Month.January -> m = Month.December.
Proof.
  intros m e.
  match &m with | | | | | | | | | | | | end; simpl Month.next in &e.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - quod idem est.
Qed.
```

With `try` the twelve lines are one:

```
Example last
  : forall (m : Month), Month.next m = Month.January -> m = Month.December.
Proof.
  intros m e.
  match &m with | | | | | | | | | | | | end; simpl Month.next in &e;
    try ex &e quodlibet, quod idem est.
Qed.
```

For January to November `e` is a contradiction, such as `Month.February = Month.January`, and `ex &e quodlibet` closes the branch. For December it is none, so that tactic fails there and the next of the list, `quod idem est`, closes `Month.December = Month.December`.

- **`try <t1>, <t2>, ...` closes the goal by the first tactic of the list that closes it.** After `;` each goal is treated by itself, so the branches may be closed by different tactics of the list. When no tactic of the list closes a goal, the line is refused: `try: no tactic of the list closes the goal`.
- **`try? <t1>, <t2>, ...` leaves a goal that no tactic of the list closes**, as it was and with no error. It serves where one branch needs a proof of its own. The line closes the others, and the lines below prove the one that is left:

  ```
  match &m with | | | | | | | | | | | | end; simpl Month.next in &e; try? ex &e quodlibet.
  quod idem est.
  ```

- **`try verbose` and `try? verbose` say which tactic was used**, by its place in the list, one line for each goal closed. On the proof above, `try verbose ex &e quodlibet, quod idem est` prints `try: tactic 1 closes the goal` eleven times and then `try: tactic 2 closes the goal`. Write the word to see what a line does, and take it out again: a build shows these lines too.
- **A tactic closes a goal when no goal is left after it.** One that succeeds and leaves a goal, as a rewriting does, counts as one that fails, and the goal is put back before the next is tried.
- **The list holds one tactic or more**, each bare or in parentheses. A sequence takes parentheses, `try (simpl in |- *; quod idem est)`, and so does a tactic that ends in a list of its own.
- **It is not Rocq's `try`**, which never fails: that is `try?` here.
- **What it does not do.** It looks for no proof: it runs the tactics written, in the order written.

---

## Principles

1. **Nothing is reduced on your behalf.**
   - `quod idem est` closes `a = b` only when both sides are the same term as written.
   - `ex &h quodlibet` needs the empty type, or a clash of constructors, as written.
   - `leibniz` takes an equation given whole, never a law left to be instantiated.

   A step that computes is written out first, with `simpl`, or as the term `simpl &h`, which is `&h` with its type reduced: `leibniz (simpl &e) in |- *`.
2. **Every refusal says what and where**, in the tactic's own words: `simpl: negate does not occur in h`, `rm: the goal depends on n, so it cannot be cleared`.
3. **A name of the context may be written `&h`**: a hypothesis, a local definition or a type introduced by `intros`. By default the bare name is accepted as well. `Ltac2 Set Local.checking := Strict` makes the mark required: every tactic then refuses a bare name of the context with `<tactic>: h is in the context; write &h`. A name of the library, and a name being introduced, such as the `b` after `as`, never take the mark.
4. **A type has one eliminator, its `induction`, written by hand.** A file that declares a type opens with `Local Unset Elimination Schemes.`, so Rocq generates none of its own: `Nat.T_ind` does not exist, and `match ... per Nat.induction` names the only one there is. The flag is local to the file, so your own types keep the eliminators Rocq generates for them.

---

## Moving a statement into the unary types

**`mutatis mutandis` moves a statement about a binary number into the unary type its conversion lands in**, where the laws are: `Nat0.Fast` into `Nat0`, `Bin.Signed` into `Integer`, etc.

| Written | What moves |
|:---|:---|
| <code>mutatis mutandis in &#124;- *</code> | The goal |
| `mutatis mutandis in &h1, &h2` | The hypotheses named |
| <code>mutatis mutandis in &amp;h1, &amp;h2 &#124;- *</code> | Both |
| `mutatis mutandis in *` | Every place where something moves |

```
Example moving
  : forall (a : Nat0.Fast) (d : Nat.Fast), (a < Nat0.Fast.Positive d -> a %. d = a)%nat0_fast.
Proof.
  intros a d h.
  mutatis mutandis in &h |- *.
  ipso (Nat0.modulo.identity _ _ &h).
Qed.
```

What the tactic does to a statement:

1. **An equation `x = y` becomes `into x = into y`**, `into` being the conversion, and a relation with a conversion law, such as `x < y`, becomes the relation of the unary type. Either may stand beneath any number of `~`.
2. **`into` is pushed through every operation with a law**, such as `+`, `*` and `shift.left`, and through every constructor, until it stands on variables and on terms with no law, which it keeps.
3. **A literal becomes its bits**: `10%nat0_fast` becomes `Nat0.Positive (Nat.append.bit false 1)`.

**It refuses a place with nothing to move.** It does not move beneath `/\`, `->` or a quantifier, so a conjunction is split first, and a fact the binary type needs is stated as a `lemma` whose proof moves it.

**A conversion and its laws join the tactic** by `Ltac2 Set MUTATIS_MUTANDIS.conversions` and `Ltac2 Set MUTATIS_MUTANDIS.laws` in the file that proves them, as `Nat.v` does.

---

## Classical logic

**`dne`, double negation elimination, concludes `A` from `~ ~ A`.** It is classical, so it comes with the axiom and not with the other rules: it exists only after `From Principia Require Import Axioms.All`. It is written like `dni`, and on the goal `dne in |- *` turns `A` into `~ ~ A`, which is proof by contradiction. See [Layout](layout.md#the-layer-of-axioms).

---

## How the language is built

- **The proof mode is Ltac2.** `theories/Tactic/Ltac.v` exports `Ltac2.Init` and never `Ltac2.Notations`, the file that declares the syntax of Rocq's tactics. A tactic therefore exists only once the library declares it; `intro` and `intros` are borrowed as they are.
- **Every file with a proof imports the language**, through `Core.All` or `Tactic.All`. A file that does not is in Rocq's default proof mode, with Rocq's own tactics.
- **`Principia.Tactic`** declares the tactics that name no definition of the library, and **`Core.Tactic`**, inside `Principia.Core`, those that apply the laws of `Core`.
- **Each tactic has its file.** The moods, the syllogisms and the introductions each have a folder: `Core/Tactic/Modus/MODUS_PONENS.v`, `Core/Tactic/Syllogism/BARBARA.v`, `Core/Tactic/Join/CONJOIN.v`.

**`let` and `match` take over Ltac2's own `let ... in` and `match ... with ... end`.** In a proof, and in any file that imports `Tactic.All` or `Core.All`, those Ltac2 constructs no longer parse. Ltac2 code is therefore written only in files that import `Tactic.Ltac` and no tactic file, as the files of `Principia.Tactic` and `Core.Tactic` do. A function that several tactics share lives in `Tactic/Auxiliary.v`; `Tactic/Local.v` holds the `&` check and its switch.
