<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# List.Heterogeneous

A `List.Heterogeneous` is a list whose every place has a type of its own. `theories/Types/Collection/List/Heterogeneous.v` holds it, and `From Principia Require Import Types.Collection.All` brings it.

**This page writes the words of the code drawn as symbols**, as an editor shows them ([Reading the words as symbols](../../notation.md#reading-the-words-as-symbols)): where it shows `[A × B]`, the file holds `\List.Heterogeneous[A, B]`, and `[ℕ₀ × 𝔹]` is `\List.Heterogeneous[\Nat0, \Bool]`.

Back to [Lists](list.md), which sets the lists side by side.

- **The problem.** A record of a name, an age and a flag holds a fixed number of values of different types. A list cannot hold them, and a nested `Product` has to be written anew for each number of places.
- **What it does not say.** That an element is in it: its places have different types, so it has no membership, no `⊙`, no `η` and no fold, each of which would treat every place alike.
- **`Tuple`** is its name in `theories/Coding/Structure/Tuple.v`, which gives `List.Heterogeneous.Element`, `.get`, `.set`, `.first`, `.rest`, `.concat` and `.split` again under `Tuple`.

## Inductive

The list of the types says how many places a value has and what each place holds:

```
[]              ( )              no place
[A × ]          (a, )            one place, with a : A
[A × B]         (a, b)           two places, with a : A and b : B
[A × B × C]     (a, b, c)        three places, with a : A, b : B and c : C
```

There are two ways to build one, and the list of the types says which of them applies:

```
a list of the types []              is  List.Heterogeneous.Nil
a list of the types A :: types      is  List.Heterogeneous.Cons a x,  with a : A and x a list of the types types
```

So a value has exactly one element for each type, in their order: `(1, 2)%list_heterogeneous` is refused as a `[ℕ₀ × 𝔹]`. `[types]`, with no comma, is the type of the lists whose places have the types of a list `types`, so `[A × B]` is `[A :: B :: []]`. The list `(1, true)` of `[ℕ₀ × 𝔹]` is two `List.Heterogeneous.Cons` around the empty list, each of one type fewer:

```
 Cons                    of the types ℕ₀ :: 𝔹 :: []
 ├── 1
 └── Cons                of the types 𝔹 :: []
     ├── true
     └── Nil             of the types []
```

A value is written as a tuple under the key `%list_heterogeneous`: `(1, true)`, one element with a comma after it, `(1, )`, and none, `( )`; `a :: x` puts `a` in front of a list `x`. Rocq prints a value by its constructors, `List.Heterogeneous.Cons 1 (...)`, and its type by the name `Tuple (Nat0 :: Bool :: [])`. A list may hold another one: `(1, (2, true))` is a `[ℕ₀ × [ℕ₀ × 𝔹]]`.

A proof goes through a list of any types by `match types with | | A types' by IH end by List.induction`, the induction on the list of the types, and takes the value apart by a plain `match` at each step.

## Operations

Each operation goes through the places one at a time, as the list of the types gives them. A place is counted by a unary number (`Nat0`), which the type of the place computes with; a count is a binary number (`Nat0.Fast`). An editor draws both `ℕ₀`, so each row says which one it takes.

The table of each group names the operation, the notation that writes it and the symbol an editor draws for that notation, with `N/A` where there is none: an operation without a notation, a notation that is drawn as it is written, or a notation that stands for no operation of its own. A notation of a scope is written with its key, `( ... )%list_heterogeneous` for a tuple; a notation written without a key reads everywhere. An operation named after a class (`Ordered.compare`, `Sized.cardinality`) is one a heterogeneous list has by its instance of that class.

**Building.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| N/A | `\List.Heterogeneous[A, B]` | `[A × B]` | `∀ (A : 𝒰) (B : 𝒰), 𝒰` | the type of the lists of an `A`, then a `B`; a type more for each place more |
| N/A | `\List.Heterogeneous[A,]` | `[A × ]` | `∀ (A : 𝒰), 𝒰` | the type of the lists of one place |
| N/A | `\List.Heterogeneous[]` | `[]` | `𝒰` | the type of the list of no place |
| N/A | `\List.Heterogeneous[types]` | `[types]` | `∀ (types : ℒ[𝒰]), 𝒰` | the type of the lists whose places have the types of the list `types` |
| N/A | `( )%list_heterogeneous` | N/A | `[]` | the list of no place, the constructor `List.Heterogeneous.Nil` |
| N/A | `(a, )%list_heterogeneous` | N/A | `∀ (A : 𝒰) (a : A), [A × ]` | the list of `a` alone |
| N/A | `(a, b)%list_heterogeneous` | N/A | `∀ (A : 𝒰) (B : 𝒰) (a : A) (b : B), [A × B]` | the list of `a`, then `b`; an element more for each place more |
| N/A | `(a :: x)%list_heterogeneous` | N/A | `∀ (A : 𝒰) (types : ℒ[𝒰]) (a : A) (x : [types]), [A :: types]` | `a` in front of `x`, the constructor `List.Heterogeneous.Cons a x`: `(7, 1, true)` for `a = 7` and `x = (1, true)` |
| `Emptiable.empty` | `\empty` | `ε` | `[]` | the list of no place (`Emptiable`) |
| `List.Heterogeneous.concat` | N/A | N/A | `∀ (types1 : ℒ[𝒰]) (types2 : ℒ[𝒰]) (x1 : [types1]) (x2 : [types2]), [types1 ++ types2]` | the places of `x1`, then those of `x2`: `(1, 5, 1, true)` for `x1 = (1, 5)` and `x2 = (1, true)` |
| `List.Heterogeneous.split` | N/A | N/A | `∀ (types1 : ℒ[𝒰]) (types2 : ℒ[𝒰]) (x : [types1 ++ types2]), [types1] ∏ [types2]` | `x` taken apart again, a pair: the first places, as many as `types1` has, and the rest: `(1, 5) × (1, true)` for `x = (1, 5, 1, true)` and `types1 = ℕ₀ :: ℕ₀ :: []` |

**The types of the places.** These compute on the list of the types, and the types of the operations are written with them.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Heterogeneous.Head` | N/A | N/A | `∀ (types : ℒ[𝒰]), 𝒰` | the type of the first place: `ℕ₀` for `types = ℕ₀ :: 𝔹 :: []`; `Falsum` on `[]`, so that nothing stands first in a list of no place |
| `List.Heterogeneous.tail` | N/A | N/A | `∀ (types : ℒ[𝒰]), ℒ[𝒰]` | `types` without its first: `𝔹 :: []` for `types = ℕ₀ :: 𝔹 :: []`; `[]` on `[]` |
| `List.Heterogeneous.Element` | N/A | N/A | `∀ (i : ℕ₀) (types : ℒ[𝒰]), 𝒰` | the type of the place `i`, the first at `0`, `i` a `Nat0`: `𝔹` for `i = 1` and `types = ℕ₀ :: 𝔹 :: []`; `Unit` past the end |
| `List.Heterogeneous.concat.types` | `(types1 ++ types2)%list_heterogeneous_types` | N/A | `∀ (types1 : ℒ[𝒰]) (types2 : ℒ[𝒰]), ℒ[𝒰]` | the types of `types1`, then those of `types2` |

**Places.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Heterogeneous.get` | N/A | N/A | `∀ (types : ℒ[𝒰]) (i : ℕ₀) (x : [types]), Option (List.Heterogeneous.Element i types)` | the element at the place `i`, of the type that place has, `i` a `Nat0`: `Some 1` for `i = 0` and `Some true` for `i = 1` on `x = (1, true)`; `None` past the end |
| `List.Heterogeneous.set` | N/A | N/A | `∀ (types : ℒ[𝒰]) (i : ℕ₀) (b : List.Heterogeneous.Element i types) (x : [types]), [types]` | `x` with the element at the place `i` made `b`, an element of the type of that place, `i` a `Nat0`: `(1, false)` for `i = 1`, `b = false` and `x = (1, true)`; `x` itself past the end. Rocq reads the type of the result first, so the call stands where that type is known, as in `Definition y : [ℕ₀ × 𝔹] := List.Heterogeneous.set 1 false x` |
| `List.Heterogeneous.first` | N/A | N/A | `∀ (A : 𝒰) (types : ℒ[𝒰]) (x : [A :: types]), A` | the first element of `x`, with no `Option`, since the type says there is one: `1` for `x = (1, true)` |
| `List.Heterogeneous.rest` | N/A | N/A | `∀ (A : 𝒰) (types : ℒ[𝒰]) (x : [A :: types]), [types]` | `x` without its first element: `(true, )` for `x = (1, true)` |

**Counting.**

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `Sized.cardinality` | `\cardinality x` | `ξ x` | `∀ (types : ℒ[𝒰]) (x : [types]), ℕ₀` | the number of places, a `Nat0.Fast`; it reads the list of the types and not `x` (`Sized`) |

**Order.** A heterogeneous list is ordered where each of its types is. One that holds a `𝔹` is not, since `Bool` has no order.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Heterogeneous.precedes` | `x1 \precedes x2` | `x1 ≺ x2` | `∀ (A : 𝒰) (types : ℒ[𝒰]) (OA : Ordered A) (OT : Ordered [types]) (x1 : [A :: types]) (x2 : [A :: types]), 𝔹` | whether `x1` comes before `x2`: by the first elements, the rests compared only where the first elements are equal: `true` for `x1 = (1, 5)` and `x2 = (1, 7)` |
| `Ordered.precedes_or_equal_to` | `x1 \precedes_or_equal_to x2` | `x1 ⪯ x2` | `∀ (types : ℒ[𝒰]) (O : Ordered [types]) (x1 : [types]) (x2 : [types]), 𝔹` | whether `x1` comes before `x2` or is equal to it (`Ordered`) |
| `Ordered.succeeds` | `x1 \succeeds x2` | `x1 ≻ x2` | `∀ (types : ℒ[𝒰]) (O : Ordered [types]) (x1 : [types]) (x2 : [types]), 𝔹` | whether `x2` comes before `x1` (`Ordered`) |
| `Ordered.succeeds_or_equal_to` | `x1 \succeeds_or_equal_to x2` | `x1 ⪰ x2` | `∀ (types : ℒ[𝒰]) (O : Ordered [types]) (x1 : [types]) (x2 : [types]), 𝔹` | whether `x2` comes before `x1` or is equal to it (`Ordered`) |
| `Ordered.compare` | `x1 <=> x2` | `x1 ⇔ x2` | `∀ (types : ℒ[𝒰]) (O : Ordered [types]) (x1 : [types]) (x2 : [types]), Comparison` | `Comparison.Less` where `x1` comes before `x2`, `Comparison.Equal` where the two are equal, `Comparison.Greater` otherwise (`Ordered`) |
| N/A | `\min x1 ... xk` | `⨅ x1 ... xk` | `∀ (types : ℒ[𝒰]) (O : Ordered [types]) (x1 : [types]) ... (xk : [types]), [types]` | the one of two lists or more that comes first (`Ordered`): `\min x1 x2 x3` is `\min x1 (\min x2 x3)` |
| N/A | `\max x1 ... xk` | `⨆ x1 ... xk` | `∀ (types : ℒ[𝒰]) (O : Ordered [types]) (x1 : [types]) ... (xk : [types]), [types]` | the one of two lists or more that comes last (`Ordered`): `(1, 7)` for `x1 = (1, 5)` and `x2 = (1, 7)` |

**What the instances are built from.** Each reads the first place by a function given for it and the rest by one given for the rest, so an instance is built a place at a time.

| Operation | Notation | Concealed | Type | What it gives |
|:---|:---|:---|:---|:---|
| `List.Heterogeneous.equal_to` | N/A | N/A | `∀ (A : 𝒰) (types : ℒ[𝒰]) (first : A -> A -> 𝔹) (rest : [types] -> [types] -> 𝔹) (x1 : [A :: types]) (x2 : [A :: types]), 𝔹` | whether `first` passes the first elements of `x1` and `x2`, and `rest` their rests: `==` on heterogeneous lists |
| `Setoid.Decidable.equal_to` | `x1 == x2` | `x1 ≡ x2` | `∀ (types : ℒ[𝒰]) (E : Comparable [types]) (x1 : [types]) (x2 : [types]), 𝔹` | whether the two lists hold equal elements at each place, where each of the types has `==`: `true` for `(1, true)` with itself, `false` with `(1, false)` (`Comparable`) |
| `Setoid.Decidable.not_equal_to` | `x1 =/= x2` | `x1 ≢ x2` | `∀ (types : ℒ[𝒰]) (E : Comparable [types]) (x1 : [types]) (x2 : [types]), 𝔹` | whether the two lists differ at some place (`Comparable`) |
| `List.Heterogeneous.hash.absorb` | N/A | N/A | `∀ (A : 𝒰) (types : ℒ[𝒰]) (S : 𝒰) (Code : 𝒰) (H : Hasher S Code) (first : A -> S -> S) (rest : [types] -> S -> S) (x : [A :: types]) (s : S), S` | the first element of `x` read into the state `s` by `first`, then the rest by `rest`: `Hash` on heterogeneous lists |
| `Hash.digest` | N/A | N/A | `∀ (types : ℒ[𝒰]) (S : 𝒰) (Code : 𝒰) (H : Hash [types]) (hasher : Hasher S Code) (x : [types]), Code` | the code that the hasher of state `S` gives `x`, where each of the types has a hash (`Hash`) |
| `Into.into` | `x \into (A \Product B)` | `x ▷ (A ∏ B)` | `∀ (A : 𝒰) (B : 𝒰) (x : [A × B]), A ∏ B` | a list of two places as a pair: `1 × true` for `x = (1, true)` (`Into`) |
| `Into.into` | `p \into \List.Heterogeneous[A, B]` | `p ▷ [A × B]` | `∀ (A : 𝒰) (B : 𝒰) (p : A ∏ B), [A × B]` | a pair as a list of two places: `(5, false)` for `p = 5 × false` (`Into`) |

## Propositions

A proposition is a statement about a list. It computes nothing: a law proves it, or a hypothesis assumes it, and nothing of it is left in the extracted code. The proposition of the heterogeneous lists stands in `List.Heterogeneous.Proposition`, and the test that answers it with a `𝔹` is named beside it.

| Proposition | Type | What it states | Its test |
|:---|:---|:---|:---|
| `List.Heterogeneous.Proposition.Precedes` | `∀ (A : 𝒰) (types : ℒ[𝒰]) (RA : A -> A -> 𝒰ₚ) (RT : [types] -> [types] -> 𝒰ₚ) (x1 : [A :: types]) (x2 : [A :: types]), 𝒰ₚ` | the first element of `x1` stands in `RA` to that of `x2`, or the two are equal and the rest of `x1` stands in `RT` to that of `x2` | `List.Heterogeneous.precedes` |

## Instances

**The classes.** Each is declared in `theories/Types/Collection/List/Heterogeneous.v`. Those of `Comparable`, `Hash` and `Ordered` come in twos, one for the list of no place and one that adds a place, so that Rocq builds the instance of a list from those of its types.

| Instance | Type | What it gives |
|:---|:---|:---|
| `List_Heterogeneous_emptiable` | `Emptiable []` | `ε` is `( )` |
| `List_Heterogeneous_sized` | `∀ (types : ℒ[𝒰]), Sized [types]` | `ξ x` is the number of types, as a `Nat0.Fast` |
| `List_Heterogeneous_into_product` | `∀ (A : 𝒰) (B : 𝒰), [A × B] ⇀ A ∏ B` | `x ▷ (A ∏ B)`, a list of two places as a pair |
| `Product_into_list_heterogeneous` | `∀ (A : 𝒰) (B : 𝒰), A ∏ B ⇀ [A × B]` | `p ▷ [A × B]`, a pair as a list of two places |
| `List_Heterogeneous_empty_comparable` | `Comparable []` | `==` on the list of no place, which is `true` |
| `List_Heterogeneous_comparable` | `∀ (A : 𝒰) (types : ℒ[𝒰]) (CA : Comparable A) (CT : Comparable [types]), Comparable [A :: types]` | `==` by `List.Heterogeneous.equal_to`, with `==` for the first place and for the rest |
| `List_Heterogeneous_empty_hash` | `Hash []` | the hash of the list of no place |
| `List_Heterogeneous_hash` | `∀ (A : 𝒰) (types : ℒ[𝒰]) (XA : Hash A) (XT : Hash [types]), Hash [A :: types]` | the hash by `List.Heterogeneous.hash.absorb` |
| `List_Heterogeneous_empty_ordered` | `Ordered` of the relation on `[]` that never holds | `≺` on the list of no place, which is `false` |
| `List_Heterogeneous_ordered` | `∀ (A : 𝒰) (types : ℒ[𝒰]) (RA : A -> A -> 𝒰ₚ) (OA : Ordered A) (RT : [types] -> [types] -> 𝒰ₚ) (OT : Ordered [types]), Ordered (List.Heterogeneous.Proposition.Precedes RA RT)` | `≺` by `List.Heterogeneous.precedes`, its relation `List.Heterogeneous.Proposition.Precedes RA RT` |

```
From Principia Require Import All.

Local Open Scope principia_nat0_scope.

Definition x : [ℕ₀ × 𝔹] := (1, true)%list_heterogeneous.

Compute List.Heterogeneous.get 1 x.   (* Some true *)
Compute (x == x).                     (* true *)
Compute x ▷ (ℕ₀ ∏ 𝔹).                 (* 1 × true *)
```

---

*Last revision: 2026-12-23*
