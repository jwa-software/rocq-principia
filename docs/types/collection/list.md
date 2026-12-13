<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Lists

A list holds elements in an order and may hold one element twice: the digits of a number, the characters of a text, the steps of a path. `theories/Types/Collection/List.v` and `theories/Types/Collection/List/` hold the lists, and `From Principia Require Import Types.Collection.All` brings them.

Back to [Collections](../../collections.md).

- **The problem.** A use of a sequence often knows more about it: that it is not empty, that it has exactly `n` elements, or that each place holds a value of its own type. A plain list cannot say so, and every proof that uses it pays with an `Option` or a length checked by hand.
- **The lists.** `\List[A]` is any sequence, `\List.Plus[A]` one of one element or more, `\List.Fixed[n, A]` one of exactly `n` elements, and `\List.Heterogeneous[A, B, ...]` one whose places each have a type of their own. The table at the end of this page sets them side by side.

```
From Principia Require Import Coding.All.

Local Open Scope principia_nat0_scope.

Compute List.Plus.maximum (3 :: 1 :: [2])%list_plus.          (* 3 *)
Compute List.Fixed.convert.from.list 2 (1 :: 2 :: [])%list.    (* Some ... *)
Compute List.Fixed.convert.from.list 3 (1 :: 2 :: [])%list.    (* None *)

Definition x : \List.Heterogeneous[\Nat0, \Bool] := (1, true)%list_heterogeneous.
Compute List.Heterogeneous.get 1 x.                            (* Some true *)
Compute (x == x).                                              (* true *)
```

---

## List

- **The type.** `\List[A]` is empty, `[]`, or an element before a list, `a :: l`, both under the key `%list`. The constructors are `List.Nil` and `List.Cons`.
- **The operations.** `l1 ++ l2` joins two lists, `f \map l` changes every element, `List.filter p l` keeps the elements that pass, and `List.fold.right f z l` combines them into one value. `\cardinality l` counts the elements. `List.reverse`, `List.nth`, `List.take`, etc., stand in the same file. Each walks the list from its head, once or twice, carrying what it has built so far, so it takes time in proportion to the length, `List.reverse` included, and none of them deepens the stack of an extracted program. `l1 ++ l2` cancels on either side (`List.Law.concatenation.cancellativity`, the instance of `Cancellative`).
- **An end is an `Option`.** `List.head`, `List.last` and `List.tail` answer `None` on the empty list, since it has no end.
- **Sorting follows the order of the elements.** `List.sort.merge l` sorts by the `Ordered` instance of the element type, and `List.sort.insertion l` does the same more slowly; their laws take no premise. `List.insert`, `List.merge`, `List.maximum` and `List.minimum` go the same way.
- **Another order is given by `.by'`.** `List.sort.merge.by' ordering l` sorts by a test `ordering : A -> A -> \Bool`, for an order that is not the instance's (descending, by a key), and so do `List.insert.by'` and its kin. Their laws take the totality and the transitivity of `ordering` as premises. The prime is there because `by` is a keyword of Rocq.
- **What it does not say.** That a list has an element; that is `List.Plus`. Nor that its elements are distinct or in order; those are the sets and the sorted collections.

---

## List.Plus

- **The problem.** The greatest element of a list exists only when the list is not empty, so on a `List` it is an `Option`. Where a sequence is known to hold something, that `Option` is noise in every proof that uses it.
- **The type.** `\List.Plus[A]`, in `theories/Types/Collection/List/Plus.v`, is a list of one element or more: `[a]`, or an element before such a list, `a :: x`, under the key `%list_plus`. The constructors are `List.Plus.Singleton` and `List.Plus.Cons`. The name is that of the Kleene plus.
- **The ends are total.** `List.Plus.head (5 :: 6 :: [7])` is `5`, with no `Option`, and so are `List.Plus.last`, `List.Plus.maximum` and `List.Plus.minimum`.
- **Its length is a `Nat.Fast`**, the binary number with no zero.
- **As a `List` does,** it is a `Monad`: `\pure a` is `[a]`, and `fs \ap xs` and `m \bind f` stay non-empty. It is ordered as the list of its elements, `x \precedes y`, and `++` cancels on either side.
- **`List.Plus.convert.into.list`** gives the same elements as a `List`.

---

## List.Fixed

- **The problem.** The coordinates of a point in three dimensions, a row of a table of fixed width: a list whose length is part of its type, so that a function on it never meets a list of another length.
- **The type.** `\List.Fixed[n, A]`, in `theories/Types/Collection/List/Fixed.v`, is empty, `List.Fixed.Nil`, where `n` is `0`, and otherwise an element before a list of one element fewer, `List.Fixed.Cons`. Each constructor carries the proof that `n` fits it (`List.Fixed.Ended n`, `List.Fixed.Continued n`), so a list of another length cannot be built.
- **The operations.** `f \map x` changes every element and keeps the length. `List.Fixed.get i x` gives the element at place `i`, `None` past the end. `List.Fixed.convert.into.list` gives the elements as a `List`, and `List.Fixed.convert.from.list n l` answers `None` for a list of any other length. `\cardinality x` is `n` itself. `==`, `\in`, `Hash` and `\precedes` read the list of the elements.
- **Written as a tuple.** A value is written `(1, 2, 3)%list_fixed`, one element with a comma after it, `(1, )%list_fixed`, and none `( )%list_fixed`; the type fixes the length.
- **Place by place.** `List.Fixed.replicate n a` holds `n` copies of `a`, and is `\pure a`: `fs \ap xs` applies each function to the element at its place, an `Applicative` that keeps the length.
- **Proofs.** `match ... per List.Fixed.induction` goes through a list of any length; a `match` takes apart a list of a given length without solving for it.
- **`Array`** is its name in `theories/Coding/Structure/Array.v`, which names `List.Fixed.replicate` `Array.make` and adds `Array.set i b x`.

---

## List.Heterogeneous

- **The problem.** A record of a name, an age and a flag holds a fixed number of values of different types. A list cannot hold them, and a nested `Product` has to be written anew for each number of places.
- **The type.** `\List.Heterogeneous[A, B, ...]`, in `theories/Types/Collection/List/Heterogeneous.v`, holds one element of each of the types, in order: `\List.Heterogeneous[A,]` with one type, `\List.Heterogeneous[]` with none, and `\List.Heterogeneous[types]`, with no comma, for a list `types` of types. A value is written as a tuple under the key `%list_heterogeneous`: `(1, true)`, one element with a comma after it, `(1, )`, and none `( )`; `a :: x` puts `a` in front of a heterogeneous list `x`. The constructors are `List.Heterogeneous.Nil` and `List.Heterogeneous.Cons`.
- **The operations.** `List.Heterogeneous.get i x` gives the element at place `i`, of the type `List.Heterogeneous.Element i types`. `\cardinality x` is the number of types in `types`. `List.Heterogeneous.concat` joins two, and `List.Heterogeneous.split` takes them apart again. `convert.into.product` and `convert.from.product` go between a list of two places and a pair.
- **Nesting and the classes.** A heterogeneous list may hold another one. `==`, `Hash` and `\precedes` (first elements first) read it when each of its types has them.
- **What it does not say.** That an element is in it: its places have different types, so it has no membership and no `\map`.
- **`Tuple`** is its name in `theories/Coding/Structure/Tuple.v`, which adds `Tuple.first` and `Tuple.rest`.

---

## The lists side by side

| | `\List[A]` | `\List.Plus[A]` | `\List.Fixed[n, A]` | `\List.Heterogeneous[A, B, ...]` |
|:---|:---|:---|:---|:---|
| Length | any | one or more | exactly `n`, in the type | that of `types`, in the type |
| Elements | of type `A` | of type `A` | of type `A` | each of its own type |
| `\map` | yes | yes | yes, the length kept | no |
| `\cardinality` | a `Nat0.Fast` | a `Nat.Fast` | `n`, as a `Nat0.Fast` | the number of types, as a `Nat0.Fast` |
| `\in` | yes | yes | yes | no |
| `==` | when `A` has it | when `A` has it | when `A` has it | when each type has it |
| `Hash`, `\precedes` | when `A` has it | when `A` has it | when `A` has it | when each type has it |
| `\pure`, `\ap` | yes | yes | yes, place by place | no |
| `\bind` | yes | yes | no | no |
| `++` cancels | yes | yes | no `++` | no `++` |
| A value written | `(1 :: 2 :: [])%list` | `(1 :: [2])%list_plus` | `(1, 2)%list_fixed` | `(1, true)%list_heterogeneous` |
| Name in `Coding/Structure` | `Stack` (at its head) | none | `Array` | `Tuple` |

---

*Last revision: 2026-12-13*
