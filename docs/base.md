<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Base types

A base type is built from no other type: every constructor takes no argument, so its values can be listed. `theories/Types/Base/` holds them, such as `Bool` and `Comparison`, one file each.

- **Each type lives in a module of its name.** The type is written by that name, `Bool`, and the constructors stand behind it: `Comparison.Less`, `Kleene3.unknown`.
- **Only `Bool` gives its constructors bare.** `true` and `false` are `Bool.true` and `Bool.false`. Every other constructor is written with the prefix of its type, so a bare `true` is the one of `Bool`, beside `Kleene3.true`.
- **`Bool` is written with words, the other types with symbols.** `b1 \and b2` needs no scope, and `\and` is the and of every type that has one. The symbols of `Kleene3` are in scopes of their own, which are not opened: `%k3` and `%k3_strong`.
- **The laws of a type stand in its file**, in its module `Law`: those of `Bool` in `theories/Types/Base/Bool.v`, such as `Bool.Law.and.commutativity`. `Search _ inside Bool.Law.` lists them.

`From Principia Require Import Types.Base.All` brings the types and their notations.

---

## Empty

- **The problem.** A function sometimes has a case that cannot happen, and its type has to say so. A proposition has `Falsum` for this, and a type needs the same thing.
- **The type.** `Empty` has no constructor, so no value of it can be written. It is to types what `Falsum` is to propositions.
- **From nothing, anything.** `Empty.elimination A e` is a value of any type `A`, from an `e : Empty`.

---

## Unit

- **The problem.** Some results carry no information, such as an operation that only succeeds. The type of such a result needs exactly one value.
- **The type.** `Unit` has the one value `Unit.introduction`. It is to types what `Verum` is to propositions.

---

## Bool

- **The problem.** A proposition cannot be computed: `n = 3` is a statement, not an answer. A test that a program runs needs a value that it can return and that a `match` can take apart.
- **The type.** `Bool` has `true` and `false`.
- **The operations.** `Bool.not`, `Bool.and`, `Bool.or` and `Bool.xor`; their negations `Bool.nand`, `Bool.nor` and `Bool.xnor`; and the implication `Bool.implies` with its negation `Bool.nimplies`. They are written as words in every file, with no scope to open: `\not`, `\and`, `\or`, `\xor`, `\nand`, `\nor`, `\xnor`, `\implies` and `\nimplies`. `\not` binds tightest, then `\and` and `\nand`, `\xor` and `\xnor`, and `\or` and `\nor`; `\nimplies` and `\implies` come after, and `\implies` groups to the right: `\not true \or false \and true` is `false`, and `a \and b \implies c` is `(a \and b) \implies c`.
- **Only the words, outside `Bool.v`.** The functions are written by their words everywhere else, and Rocq prints them so. An operation by itself, as an argument, is written in parentheses, as in `Distributive (\and) (\xor)`, `List.summation (\and) true l` or `\map (\not) o`.
- **The gates are those of every type.** Each is the operation of a class of `Types.Typeclass` (`Not`, `And`, `Or`, `Xor`, `Nand`, `Nor`, `Xnor`, `Implies` and `Nimplies`), and the type of its operands chooses it: `true \and false` is the and of `Bool`, and `(6 \and 3)%n0` the bitwise and of `Nat0`, `2`. `Bool`, `Bit`, `Byte` and the words have all nine, `Nat0` and `Nat0.Fast` `\and`, `\or` and `\xor`, and `Kleene3` `\not`, `\and`, `\or` and `\implies`. An operation whose operands have no known type is refused, and `simpl` leaves `a \and b` as it is: `unfold (_ \and _)` unfolds it, and `simpl` then computes it.
- **The laws are under the gate names**, `Bool.Law.not`, `and`, `or`, `xor`, `nand`, `nor`, `xnor`, `implies` and `nimplies`: `Bool.Law.and.commutativity`, `Bool.Law.not.De.Morgan.and`, `Bool.Law.nand.specification`. The names `conjunction`, `disjunction` and the like are kept for the connectives of propositions.
- **As a proposition.** `Assert b`, in `Types.Former.Assert`, reads a `Bool` as the proposition that it is `true`, for the laws that tie a test to its statement.
- **What it does not say.** That a value may be unknown; that is `Kleene3`.

---

## Comparison

- **The problem.** Two `Bool` tests, `<` and `=`, take two runs to order two values, and a search tree or a sort needs the whole answer at once.
- **The type.** `Comparison` has `Comparison.Less`, `Comparison.Equal` and `Comparison.Greater`, read as "the first argument precedes, equals or succeeds the second". Every `compare` of the library answers one, as [Order](order.md) explains.
- **`Comparison.transpose` swaps the arguments.** `Comparison.transpose Comparison.Less` is `Comparison.Greater`, and `Comparison.Equal` stays.

---

## Kleene3

- **The problem.** A `Bool` must be `true` or `false`. A value that is not known yet has no `Bool` to hold it: the answer of a computation that has not ended, or an SQL field that is `NULL`. A third value is needed, and the connectives must still give an answer when the known arguments decide it.
- **The type.** `Kleene3` has `Kleene3.true`, `Kleene3.unknown` and `Kleene3.false`. The negation, the conversions and the two orders belong to the type, and their notations stand under `%k3`.
- **The logics.** The connectives `and`, `or` and `implies` belong to a logic on these values, and there are two. `Kleene3.Strong` is the strong three-valued logic of Kleene, also called K3, and `Kleene3.Weak` is his weak one. `Kleene3.Logic` lists what a logic on these values has, its operations and the laws of both, and Rocq checks each logic against it.
- **The files.** `theories/Types/Base/Kleene3.v` holds the type, `Kleene3/Logic.v` holds `Kleene3.Logic`, and `Kleene3/Strong.v` and `Kleene3/Weak.v` hold the two logics.
- **The operations.** `Kleene3.not`, `Kleene3.Strong.and`, `Kleene3.Strong.or` and `Kleene3.Strong.implies`, written `\not`, `\and`, `\or` and `\implies`, the operations of the classes `Not`, `And`, `Or` and `Implies`, which `Kleene3` gives to its not and to the connectives of this logic; `%k3_strong` holds the orders, so one scope writes a whole formula. Their laws are under the gate names, `Kleene3.Strong.Law.and.commutativity`, as those of `Bool` are. `\not` swaps `true` and `false` and keeps `unknown`. `\and` takes the lesser of its arguments, and `\or` the greater:

| `\and` | `true` | `unknown` | `false` |
|:---|:---|:---|:---|
| **`true`** | `true` | `unknown` | `false` |
| **`unknown`** | `unknown` | `unknown` | `false` |
| **`false`** | `false` | `false` | `false` |

| <code>&#124;&#124;</code> | `true` | `unknown` | `false` |
|:---|:---|:---|:---|
| **`true`** | `true` | `true` | `true` |
| **`unknown`** | `true` | `unknown` | `unknown` |
| **`false`** | `true` | `unknown` | `false` |

- **A known argument can decide.** `(Kleene3.unknown \and Kleene3.false)%k3_strong` is `Kleene3.false`, and `(Kleene3.unknown \or Kleene3.true)%k3_strong` is `Kleene3.true`, whatever the unknown value turns out to be.
- **Implication.** `v1 \implies v2` is `(\not v1) \or v2`, so `Kleene3.unknown \implies Kleene3.unknown` is `Kleene3.unknown`, not `Kleene3.true`.
- **What it does not have.** The excluded middle and the law of contradiction: `(Kleene3.unknown \or (\not Kleene3.unknown))%k3_strong` and `(Kleene3.unknown \and (\not Kleene3.unknown))%k3_strong` are both `Kleene3.unknown`. A law that holds for `Bool` holds for `Kleene3` only when it has no such case.

### The weak logic

`Kleene3.Weak.and`, `Kleene3.Weak.or` and `Kleene3.Weak.implies`, written `\and`, `\or` and `\implies` under `%k3_weak`, where they are this logic's, give `unknown` as soon as one argument is `unknown`. On the known values they are the connectives of `Bool`:

| `\and` | `true` | `unknown` | `false` |
|:---|:---|:---|:---|
| **`true`** | `true` | `unknown` | `false` |
| **`unknown`** | `unknown` | `unknown` | `unknown` |
| **`false`** | `false` | `unknown` | `false` |

| <code>&#124;&#124;</code> | `true` | `unknown` | `false` |
|:---|:---|:---|:---|
| **`true`** | `true` | `unknown` | `true` |
| **`unknown`** | `unknown` | `unknown` | `unknown` |
| **`false`** | `true` | `unknown` | `false` |

The two logics give different results only where one argument is `unknown` and the other one decides in the strong logic:

| Formula | Under `%k3_strong` | Under `%k3_weak` |
|:---|:---|:---|
| `Kleene3.unknown \and Kleene3.false` | `Kleene3.false` | `Kleene3.unknown` |
| `Kleene3.false \and Kleene3.unknown` | `Kleene3.false` | `Kleene3.unknown` |
| <code>Kleene3.unknown &#124;&#124; Kleene3.true</code> | `Kleene3.true` | `Kleene3.unknown` |
| <code>Kleene3.true &#124;&#124; Kleene3.unknown</code> | `Kleene3.true` | `Kleene3.unknown` |

- **What it keeps.** Every law of `Kleene3.Logic`: associativity, distributivity, De Morgan, etc.
- **What it loses.** Absorption: `(Kleene3.false \and (Kleene3.false \or Kleene3.unknown))%k3_weak` is `Kleene3.unknown`, not `Kleene3.false`. So `Kleene3.Weak.and` is not the minimum of the truth order, and the weak logic gives no lattice.
- **`unknown` decides.** `Kleene3.Weak.Law.and.annihilativity` says that `unknown \and v` and `v \and unknown` are `unknown`, and `Kleene3.Weak.Law.and.unknown.specification` that an `\and` is `unknown` exactly when an argument is. `Kleene3.Weak.Law.or` has the same two laws.
- **The weak result is below the strong one** in the information order: `Kleene3.Weak.Law.information.approximation.and` says `(Kleene3.Weak.and v1 v2 [= Kleene3.Strong.and v1 v2)%k3`. Where the two results differ, the weak one is `unknown`.

### All and any

Each logic folds a list of values into one: `all` is the `\and` of the values, `true` for the empty list, and `any` their `\or`, `false` for the empty list. They are `List.summation` of the logic's `and` and `or`.

| The values of the list | `Kleene3.Strong.all` | `Kleene3.Weak.all` | `Kleene3.Strong.any` | `Kleene3.Weak.any` |
|:---|:---|:---|:---|:---|
| `true`, `true` | `true` | `true` | `true` | `true` |
| `true`, `unknown` | `unknown` | `unknown` | `true` | `unknown` |
| `unknown`, `false` | `false` | `unknown` | `unknown` | `unknown` |
| none | `true` | `true` | `false` | `false` |

- **What decides.** In the strong logic one `false` decides `all` and one `true` decides `any`: `Kleene3.Strong.Law.all.falsity.specification`, `Kleene3.Strong.Law.any.truth.specification`. In the weak logic one `unknown` decides both: `Kleene3.Weak.Law.all.unknown.specification`, `Kleene3.Weak.Law.any.unknown.specification`.
- **The laws of both logics** stand in `Kleene3.Logic`, under `all` and `any`: when the result is `true` or `false`, the result of a concatenation, De Morgan, the conversion from `Bool`, and the monotonicity in the information order.

### To and from Bool

`Kleene3.convert.from.bool` sends `true` to `Kleene3.true` and `false` to `Kleene3.false`. Three values do not fit into two, so there is more than one way back, and each says what happens to `Kleene3.unknown`:

| Function | `Kleene3.true` | `Kleene3.unknown` | `Kleene3.false` |
|:---|:---|:---|:---|
| `Kleene3.convert.into.bool : Kleene3 -> Option Bool` | `Some true` | `None` | `Some false` |
| `Kleene3.test.true : Kleene3 -> Bool` | `true` | `false` | `false` |
| `Kleene3.test.not.false : Kleene3 -> Bool` | `true` | `true` | `false` |

### The two orders

```
 truth order          information order

    true               true       false
     |                     \     /
  unknown                  unknown
     |
   false
```

- **The truth order** is `false < unknown < true`, written `<` and `<=` under `%k3`. `Kleene3.precedes` decides it, so `Kleene3` is an ordered type, and in this order `Kleene3.Strong.and` is the minimum and `Kleene3.Strong.or` the maximum.
- **The information order**, written `v1 [= v2` under `%k3`, holds when `v1` is `unknown` or `v1` is `v2`: `unknown` carries no information, and `true` and `false` carry all of it. `true` and `false` are not comparable in it, so it is a partial order and not a total one.
- **Every connective is monotone in the information order.** More information in the arguments never takes information from the result, which is why a known argument can decide.

---

*Last revision: 2026-12-11*
