<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# `euclid`

`euclid` writes a derivation as a chain. The chain starts with a formula. Each step has a relation, the formula that it reaches, and the reason after `per`. Rocq has no tactic for this. The tactic has its name from the first common notion of Euclid ([Name](#name)).

Back to [The tactic language](../tactic.md).

---

## Before and after

```
Local Open Scope principia_nat0_scope.

Example rotating : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0), (a \add b) \add c = c \add (b \add a).
Proof.
  intros a b c.
```

```
  a, b, c : Nat0
  ============================
  a + b + c = c + (b + a)
```

Without `euclid`, the proof is two rewritings. The lines give the laws. They do not show the formulas between:

```
  leibniz (Nat0.Law.addition.commutativity a b) in |- *.
  leibniz (Nat0.Law.addition.commutativity (b \add a) c) in |- *.
  quod idem est.
```

With `euclid`, each formula is written, and its reason is after `per`:

```
  euclid (a \add b) \add c
    = (b \add a) \add c   per Nat0.Law.addition.commutativity a b
    = c \add (b \add a)   per Nat0.Law.addition.commutativity (b \add a) c.
```

The chain states `(a \add b) \add c = c \add (b \add a)`. That is the goal, so the chain closes it.

---

## A step with `=`

The reason of a step with `=` is an equation. `euclid` rewrites the formula before the step by the equation. The step holds when the result is the formula that the step writes.

| Step | Formula before | Reason |
|:---|:---|:---|
| `= (b \add a) \add c   per Nat0.Law.addition.commutativity a b` | `(a \add b) \add c` | The law proves `a \add b = b \add a`. `b \add a` is written for `a \add b`. |
| `= b   per e` | `a` | `e : b = a`. `euclid` reads the equation in the direction that gives the step. A step has no `->` and no `<-`. |
| `= c \add (b \add a)   per Nat0.Law.addition.commutativity a b, Nat0.Law.addition.commutativity (b \add a) c` | `(a \add b) \add c` | Two reasons, with a comma. `euclid` uses them in the order of the line. |
| `= Nat.Successor n   per definitionem` | `Nat.One \add n` | `Nat.add 1 n` computes to `Nat.Successor n`. `definitionem` stands alone. |
| `= Nat.Successor n   per Identity.reflexivity (Nat.Successor n)` | `Nat.One \add n` | One reason that proves the step itself, after computation. |

`euclid` compares the formulas as they are written. It computes only for `definitionem` and for a reason that proves the whole step.

---

## A step with an order

The relations are `<` and `<=`, or `>` and `>=`. The reason of the step is a proof of the step.

```
Example ordered : \forall (a : \Nat0) (b : \Nat0) (c : \Nat0) (d : \Nat0), a = b -> b <= c -> c < d -> a < d.
Proof.
  intros a b c d e le lt.
  euclid a
    =  b   per e
    <= c   per le
    <  d   per lt.
Qed.
```

| The steps of the chain | The chain states |
|:---|:---|
| `=` only | `a = d` |
| `=` and `<=` | `a <= d` |
| At least one `<` | `a < d` |
| `>`, `>=` and `=` | `a > d`, or `a >= d` when no step is `>` |

- **A chain goes one way.** `<` and `<=` stand together. `>` and `>=` stand together. `=` stands with all of them.
- **A chain that states `a < d` also closes the goal `a <= d`.**
- **`euclid` reads the order from the reason.** The relation that the reason proves must have an instance of `Order.Partial.Strict`. The orders of `Nat0` and `Integer` have one, for example.

---

## A step with `->` or `<->`

The formulas are propositions. The reason of the step is a proof of the step.

```
Example passed : \forall (A : \Prop) (B : \Prop) (C : \Prop), (A -> B) -> (B \Biconditional C) -> A -> C.
Proof.
  intros A B C f g.
  euclid A
    ->  B   per f
    <-> C   per g.
Qed.
```

| The steps of the chain | The chain states |
|:---|:---|
| `<->` only | `A <-> C` |
| At least one `->` | `A -> C` |

A chain that states `A <-> C` also closes the goal `A -> C`.

A formula that contains one of the relations of a chain stands in parentheses. The first formula does not need them:

```
  euclid m = n
    -> (m <= n)%n0   per f
    -> (n = n)       per g.
```

---

## The three forms

**The chain alone closes the goal**, as in the examples above.

**`|- <name>` at the end adds what the chain states to the context.** The goal does not change.

```
  n, u : Nat0
  beyond : Nat0.Proposition.LessThan n (u * u)
  within : Nat0.Proposition.LessThanOrEqualTo (u * u) n
  ============================
  Falsum
```

```
  euclid n
    <  u \mul u   per beyond
    <= n          per within
    |- loop.
```

```
  n, u : Nat0
  beyond : Nat0.Proposition.LessThan n (u * u)
  within : Nat0.Proposition.LessThanOrEqualTo (u * u) n
  loop : Nat0.Proposition.LessThan n n
  ============================
  Falsum
```

**Inside a term, the chain is a proof of what it states.**

```
  let proof l
    : a < c
    := euclid a
      < b   per h
      < c   per k.
```

```
  ipso (euclid a
    < b   per h
    < c   per k).
```

---

## Errors

A message gives the number of the step. The first step after the first formula is step 1.

### Steps with `=`

In the state `m, n : Nat`, `e : m = n`, with the goal `Nat.add m n = Nat.add n m`, unless the cause gives another state. Each chain starts with `euclid m \add n`.

| Step | Cause | Message |
|:---|:---|:---|
| `= n \add m   per Nat.Law.addition.associativity m n n.` | The law proves `(m \add n) \add n = m \add (n \add n)`. `m \add n` contains neither side | `euclid, step 1: (Nat.Law.addition.associativity m n n) does not prove (Nat.add m n = Nat.add n m): neither side of (Nat.add (Nat.add m n) n = Nat.add m (Nat.add n n)) occurs in (Nat.add m n)` |
| `= n \add m   per e, Nat.Law.addition.commutativity m n.` | After `e`, the formula is `n \add n`. It does not contain `m \add n` or `n \add m` | `euclid, step 1: the reasons e, (Nat.Law.addition.commutativity m n) do not prove (Nat.add m n = Nat.add n m): neither side of (Nat.add m n = Nat.add n m) occurs in (Nat.add n n)` |
| `= m \add n   per Nat.Law.addition.commutativity m n.` | The step writes the formula that is before it | `euclid, step 1: the formula (Nat.add m n) is the one before it` |
| `= n \add m   per Nat.Law.addition.commutativity.` | The law has no arguments | `euclid, step 1: Nat.Law.addition.commutativity proves (forall m n : Nat, Nat.add m n = Nat.add n m), a law still waiting for arguments; write Nat.Law.addition.commutativity <arguments>` |
| `= n \add m   per definitionem.` | `m \add n` does not compute to `n \add m` | `euclid, step 1: (Nat.add m n) does not compute to (Nat.add n m)` |
| `= n \add m   per definitionem, e.` | `definitionem` with a second reason | `euclid, step 1: definitionem stands alone, with no other reason` |
| `= n \add m   per l.` | `l : Nat.Proposition.LessThan m n` | `euclid, step 1: l proves (Nat.Proposition.LessThan m n), which is not an equation` |
| `= n \add n   per e.` | The step holds. The chain states `m \add n = n \add n`, and the goal is `m + n = n + m` | `euclid: the chain proves (Nat.add m n = Nat.add n n), but the goal is (Nat.add m n = Nat.add n m)` |
| <code>= n \add m   per Nat.Law.addition.commutativity m n &#124;- e.</code> | `e` is in the context | `euclid: e is already in the context` |

### Steps with an order or with `->`

In the state `a, b, c : Nat0`, `lt : Nat0.Proposition.LessThan a b`, `le : Nat0.Proposition.LessThanOrEqualTo b c`, `gt : Nat0.Proposition.LessThan a c`, with the goal `Nat0.Proposition.LessThan a c`, unless the cause gives another state. These are `a < b`, `b <= c`, `c > a` and `a < c` as Rocq prints them. Each chain starts with `euclid a`.

| Steps | Cause | Message |
|:---|:---|:---|
| `< b   per lt` then `> c   per gt.` | `<` and `>` in one chain | `euclid, step 2: the step turns the chain around; > and >= stand together, and with no other relation but =` |
| `<= b   per lt` then `<= c   per le.` | `lt` proves `a < b`, and the step writes `<=` | `euclid, step 1: lt proves (Nat0.Proposition.LessThan a b), a strict order; write the step with < or >` |
| `< b   per lt` then `< c   per le.` | `le` proves `b <= c`, and the step writes `<` | `euclid, step 2: le proves (Nat0.Proposition.LessThanOrEqualTo b c), an order with equality; write the step with <= or >=` |
| `<  b   per lt, le` then `<= c   per le.` | Two reasons for a step with an order | `euclid, step 1: a step with an order takes one reason, the proof of the step, and lt, le is not one` |
| `<  b   per definitionem` then `<= c   per le.` | `definitionem` for a step with an order | `euclid, step 1: a step with an order takes one reason, the proof of the step, and definitionem is not one` |
| `< c   per lt.` | `lt` proves `a < b`, and the step writes `a < c` | `euclid, step 1: lt proves (Nat0.Proposition.LessThan a b), which is not a < c` |
| `<= b   per e` then `<= c   per le.` | `e : a = b` | `euclid, step 1: e proves (a = b), an equation; write the step with =` |
| `<= b   per h` then `<= c   per k.` | `h : a <= b`, `k : b <= c`. The chain states `a <= c`, and the goal is `a < c` | `euclid: the chain proves (Nat0.Proposition.LessThanOrEqualTo a c), but the goal is (Nat0.Proposition.LessThan a c)` |
| `-> b   per lt.` | `a` and `b` are numbers | `euclid, step 1: -> stands between propositions, and the formulas here are of the type Nat0` |
| `<-> B   per f` then `<-> C   per g.`, after `euclid A` | `f : A -> B` | `euclid, step 1: f proves (A -> B), which is not (A <-> B)` |
| `->  B   per f` then `<-> C   per g.`, after `euclid A` | The chain states `A -> C`, and the goal is `A <-> C` | `euclid: the chain proves (A -> C), but the goal is (A <-> C)` |
| `-> (m <= n)%n0   per f` then `-> n = n   per g.`, after `euclid m = n` | The formula `n = n` has no parentheses | `Syntax error: 'per' expected after [term level 98] (in [custom:Principia.Core.Notations.euclid_tail]).` |

---

## Limits

- `euclid` finds no reason. Each step gives its own. A chain proves nothing that `leibniz`, `trans` and the laws of an order do not prove.
- A formula and a reason need no parentheses. A formula ends at `per`. A reason ends at the next relation, at a comma or at `|-`.
- The chain must state the goal in the direction of the goal. A chain that states `a = c` does not close the goal `c = a`.
- A relation with a symbol of its own gets its steps in the file that defines it. [`theories/Relation/Lattice.v`](../../theories/Relation/Lattice.v) does this for `[=` and `[[`. Two steps of one such relation join by its instance of `Transitive`.
- `euclid`, `per` and `definitionem` are keywords. No variable, hypothesis or definition can have one of these names.

---

## Name

Book I of Euclid's *Elements* (about 300 BC) starts with definitions, postulates and common notions. Euclid wrote in Greek. The first common notion:

> Τὰ τῷ αὐτῷ ἴσα καὶ ἀλλήλοις ἐστὶν ἴσα.

In the translation of T. L. Heath (1908):

> Things which are equal to the same thing are also equal to one another.

A chain uses this rule to join its steps. The first step states `a = b`. The second step states `b = c`. `a` and `c` are equal to the same thing, `b`, so the chain states `a = c`. Steps with an order or with `->` join in the same way: from `a < b` and `b <= c`, the chain states `a < c`.

---

## Grammar

The header of [`theories/Core/Tactic/EUCLID.v`](../../theories/Core/Tactic/EUCLID.v).

---

*Last revision: 2026-12-21*
