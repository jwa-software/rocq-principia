<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Imp with pointers

`theories/Language/Imp/Pointer.v` holds `Imp.Pointer`: `Imp` with a heap, the commands that read, write, allocate and free its cells, the runs of a program, which may fault, and separation logic, shown sound. `theories/Language/Imp/Pointer/LinkedList.v` holds a linked list in the heap and a program that reverses it in place, with its derivation. `theories/Language/Memory.v` holds the heap, `Memory.Heap`. `From Principia Require Import Language.All` brings all three.

Back to [Language](../language.md).

---

## The problem

A program with pointers keeps addresses in its variables, and reads and writes the cells at those addresses. Two variables can hold the same address:

- `x` and `y` both hold `5`, and the cell `5` holds `7`.
- `[x] := 1` writes `1` into the cell `5`.
- `[y]` now reads `1`, although the command named only `x`.

Hoare logic proves a triple about a command from the variables that the command names. With pointers this is not enough: to show that `[x] := 1` leaves `[y]` as it was, an assertion has to say that `x` and `y` hold different addresses, and a proof about a larger program has to say this for every pair of pointers it uses.

Separation logic (Reynolds, O'Hearn) splits the heap instead:

- **The separating conjunction** `p ** q` holds of a heap that splits into two parts with no common address, `p` of one part and `q` of the other. Under `x |-> 7 ** y |-> 7`, `x` and `y` hold different addresses.
- **A small axiom** describes a command on the cells it uses, and on no other cell.
- **The frame rule** adds to both sides of a triple a part of the heap that the command does not use: from `{{ p }} c {{ q }}` it gives `{{ p ** r }} c {{ q ** r }}`.

## The heap

`Memory.Heap` is `Map.Avl \Integer \Integer`: finitely many cells, each an address that holds an integer.

| Name | What it is |
|:---|:---|
| `Memory.Heap.empty` | The heap with no cell. |
| `Memory.Heap.block a vs` | The cells `a`, `a \add 1`, ..., which hold the values of the non-empty list `vs` in order. |
| `Memory.Heap.Proposition.Disjoint h1 h2` | No address is a cell of both heaps. |
| `Memory.Heap.union h1 h2` | The cells of both heaps. |

- **A heap is finite**, as a computer's memory is. A finite heap always has a free address, so an allocation always finds one.
- **Two heaps with the same cells can be two values**, since the tree inside a `Map.Avl` can have more than one shape. The assertions compare heaps by `Map.Avl.Proposition.Equivalent`, the same value at every address, never by `=`.

```
From Principia Require Import Language.All.

Compute Map.Avl.find 6%z (Memory.Heap.block 5%z (7%z :: [8%z])%list_plus).
(* Some 8 *)
```

## Programs as values

`Imp.Pointer` has the commands of `Imp` and four more. Values and addresses are both integers, and the expressions are those of `Imp`. A program can be written between `\pointer<{` and `}>`:

| Notation | Textbook | Constructor | What it does |
|:---|:---|:---|:---|
| `#X := [e]` | `x := [e]` | `Lookup X e` | Reads the cell at the address `e` into `X`. |
| `[e] := e'` | `[e] := e'` | `Mutation e e'` | Writes the value of `e'` into the cell at `e`. |
| `#X := alloc (e1, e2)` | `x := cons(e1, e2)` | `Allocation X es` | Takes free cells, one for each value, and puts the first address in `X`. |
| `free e` | `dispose e` | `Deallocation e` | Removes the cell at `e` from the heap. |
| `skip`, `#X := a`, `c ; d`, `if`, `while` | as in `Imp` | `Skip`, `Assignment`, etc. | As in `Imp`. |

`alloc` takes one value or more, as a `List+`; with one value it allocates one cell.

```
From Principia Require Import Language.All.

Definition X : \Nat0 := 0%n0.
Definition Y : \Nat0 := 1%n0.

Example pair
  : \pointer<{ #X := alloc (1, 2) ; #Y := [#X + 1] ; free #X }>
    = Imp.Pointer.Sequence
        (Imp.Pointer.Allocation X
          (Imp.Arithmetic.Number 1%z :: [Imp.Arithmetic.Number 2%z])%list_plus)
        (Imp.Pointer.Sequence
          (Imp.Pointer.Lookup Y
            (Imp.Arithmetic.Addition (Imp.Arithmetic.Location X) (Imp.Arithmetic.Number 1%z)))
          (Imp.Pointer.Deallocation (Imp.Arithmetic.Location X)))
  := Identity.reflexivity _.
```

The notations have the limits of those of `Imp`:

- **`#` on both sides.** A location is written `#X` where it is read and where it is written.
- **A location is a global name**, such as `X` above, never a number.
- **New keywords.** `alloc` and `free`, with `skip`, `while` and `do`, are keywords wherever `Imp.Pointer` is imported.

## How a program runs

`Imp.Pointer.Execution c s h o`: `c`, started in the state `s` and the heap `h`, ends in `o`. The outcome `o` is one of two:

- **`Imp.Pointer.Outcome.Normal t k`**: the run stops in the state `t` and the heap `k`.
- **`Imp.Pointer.Outcome.Fault`**: a lookup, a mutation or a `free` used an address that the heap does not hold.

An allocation takes any address `a` whose cells `a`, `a \add 1`, ... are all free, so it has one run for each such address. A program cannot rely on the address it gets.

The program below allocates one cell that holds `7`, here at the address `5`, and reads it back into `Y`:

```
Example run
  : \forsome (t : Imp.State),
      \forsome (h : Memory.Heap),
        Imp.Pointer.Execution \pointer<{ #X := alloc (7) ; #Y := [#X] }>
          (\fun (n : \Nat0) . 0%z) Memory.Heap.empty (Imp.Pointer.Outcome.Normal t h)
        \Conjunction t Y = 7%z
  := Exists.introduction _
       (Exists.introduction _
         ((Imp.Pointer.Execution.Sequence _ _ _ _ _ _ _
             (Imp.Pointer.Execution.Allocation
               X [Imp.Arithmetic.Number 7%z]%list_plus (\fun (n : \Nat0) . 0%z)
               Memory.Heap.empty 5%z (\fun (a : \Integer) . (Identity.reflexivity _) \disj _))
             (Imp.Pointer.Execution.Lookup
               Y (Imp.Arithmetic.Location X)
               (Assignment.McCarthy.store (\fun (n : \Nat0) . 0%z) (X \assignment 5%z))
               (Memory.Heap.union Memory.Heap.empty (Memory.Heap.block 5%z [7%z]%list_plus))
               7%z (Identity.reflexivity _))) \conj
           (Identity.reflexivity _))).
```

A lookup in the empty heap faults:

```
Example fault
  : Imp.Pointer.Execution \pointer<{ #Y := [3] }>
      (\fun (n : \Nat0) . 0%z) Memory.Heap.empty Imp.Pointer.Outcome.Fault
  := Imp.Pointer.Execution.Fault \pointer<{ #Y := [3] }> (\fun (n : \Nat0) . 0%z)
       Memory.Heap.empty 3%z (Identity.reflexivity _) (Identity.reflexivity _).
```

## Assertions

`Imp.Pointer.Assertion` is `Imp.State -> Memory.Heap -> \Prop`: a property of a state and a heap. The notations stand in `principia_imp_pointer_scope`, written `(...)%imp_pointer`:

| Notation | Name | Holds when |
|:---|:---|:---|
| -- | `Imp.Pointer.Assertion.Empty` | The heap has no cell. |
| `e \|-> es` | `Imp.Pointer.Assertion.PointsTo e es` | The heap is the cells `e`, `e + 1`, ... and no other, holding the values of `es` in order. |
| `p ** q` | `Imp.Pointer.Assertion.Conjunction.Separating p q` | The heap splits into two disjoint parts, `p` holding of one and `q` of the other. |

`p ** q` is commutative and associative: `Imp.Pointer.Assertion.Law.conjunction.separating.commutativity` and `associativity` in the same module.

```
Example cell
  : (Imp.Arithmetic.Number 5%z |-> [Imp.Arithmetic.Number 7%z]%list_plus)%imp_pointer
      (\fun (n : \Nat0) . 0%z) (Memory.Heap.block 5%z [7%z]%list_plus)
  := Map.Avl.Law.equivalence.reflexivity _.
```

## Separation logic

The triple `{{ p }} c {{ q }}` is `Imp.Pointer.Separation.Proposition.Valid p c q`: `c`, started in a state and a heap where `p` holds,

- does not fault, and
- stops, if it stops, where `q` holds.

`Imp.Pointer.Separation.Derivable` gives the triples by these rules:

| Constructor | Textbook rule |
|:---|:---|
| `Lookup` | `{e = a /\ a \|-> v} x := [e] {x = v /\ a \|-> v}` |
| `Mutation` | `{e \|-> -} [e] := e' {e \|-> e'}` |
| `Allocation` | `{emp /\ es = vs} x := cons(es) {x \|-> vs}` |
| `Deallocation` | `{e \|-> -} dispose e {emp}` |
| `Skip`, `Assignment`, `Composition`, `Conditional`, `Iteration`, `Consequence` | As in `Imp`, with a heap in every assertion. |
| `Existential` | From `{p v} c {q}` for every `v`: `{exists v. p v} c {q}`. |
| `Frame` | From `{p} c {q}`: `{p ** r} c {q ** r}`, when `r` reads no location that `c` writes. |

- **The small axioms** are the four rules on the heap. Each speaks of the cells its command uses and of no other cell; `a`, `v` and `vs` are values that the triple names.
- **The side condition of the frame rule** is `Imp.Pointer.Assertion.Proposition.IndependentOf r c`: `r` cannot tell apart two states that agree outside the locations that `c` writes, `Imp.Pointer.Proposition.Modifies c`.

**`Imp.Pointer.Separation.Law.frame`**: the frame rule holds of valid triples. **`Imp.Pointer.Separation.Law.soundness`**: every triple the rules give is valid.

```
Imp.Pointer.Separation.Law.frame
  : \forall (p : Imp.Pointer.Assertion) (q : Imp.Pointer.Assertion) (r : Imp.Pointer.Assertion)
      (c : Imp.Pointer),
      ({{ p }} c {{ q }})%imp_pointer -> Imp.Pointer.Assertion.Proposition.IndependentOf r c
      -> ({{ p ** r }} c {{ q ** r }})%imp_pointer

Imp.Pointer.Separation.Law.soundness
  : \forall (p : Imp.Pointer.Assertion) (c : Imp.Pointer) (q : Imp.Pointer.Assertion),
      Imp.Pointer.Separation.Derivable p c q -> ({{ p }} c {{ q }})%imp_pointer
```

## An example: swapping two cells

The program swaps the values of the cells that `x` and `y` point to, with `t1` and `t2` as temporaries:

```
{ x = a  /\  y = b  /\  a |-> m ** b |-> n }
  t1 := [x] ; t2 := [y] ; [x] := t2 ; [y] := t1
{ a |-> n ** b |-> m }
```

`Composition` joins four steps. In each step `Frame` joins a small axiom with the rest of the heap, and `Consequence` reshapes the assertions:

| Step | Command | Small axiom, on the cell | Frame |
|:---|:---|:---|:---|
| 1 | `t1 := [x]` | `Lookup`, on `a` | `x = a`, `y = b`, `b \|-> n` |
| 2 | `t2 := [y]` | `Lookup`, on `b` | `x = a`, `y = b`, `t1 = m`, `a \|-> m` |
| 3 | `[x] := t2` | `Mutation`, on `a` | the values of `x`, `y`, `t1`, `t2`, and `b \|-> n` |
| 4 | `[y] := t1` | `Mutation`, on `b` | the values of `x`, `y`, `t1`, `t2`, and `a \|-> n` |

Steps 2 and 4 use the cell on the right of `**`, so they first swap the two sides by `commutativity`. The whole derivation is the example `language_all_derives_imp_pointer_swap` in [`test/LanguageAll.v`](../../test/LanguageAll.v), with the locations `0` to `3` for `x`, `y`, `t1` and `t2`.

## Linked lists and their reversal

`Imp.Pointer.Assertion.LinkedList vs e` holds of a heap that is exactly the linked list of the values `vs`, starting at the address `e`:

- **A node** is two cells: the cell at its address holds the value, the next cell holds the address of the next node.
- **The address `0` ends the list.** The empty list is the address `0` with an empty heap; a node never stands at `0`.

The laws of `LinkedList` stand in `Imp.Pointer.Assertion.Law.linkage`: at the address `0` the list is empty, at any other address it has a first node, and it moves to another heap equivalent to its own, or to another state where its address has the same value.

`Imp.Pointer.reverse i j k` reverses in place the list at the location `i`, with `j` holding the part reversed so far and `k` the next node:

```
j := 0 ;
while ~ (i = 0) do
  k := [i + 1] ; [i + 1] := j ; j := i ; i := k
end
```

**`Imp.Pointer.Separation.Law.reversal.derivability`**: when the three locations differ, the rules give the triple from the list of `vs` at `i` to the list of `List.reverse vs` at `j`. **`reversal.validity`** is the same triple, valid by `soundness`.

```
Imp.Pointer.Separation.Law.reversal.derivability
  : \forall (i : \Nat0) (j : \Nat0) (k : \Nat0) (vs : \List[\Integer]),
      \neg (i = j) -> \neg (j = k) -> \neg (i = k)
      -> Imp.Pointer.Separation.Derivable
          (Imp.Pointer.Assertion.LinkedList vs (Imp.Arithmetic.Location i))
          (Imp.Pointer.reverse i j k)
          (Imp.Pointer.Assertion.LinkedList (List.reverse vs) (Imp.Arithmetic.Location j))
```

The loop keeps two lists apart: the list at `i`, not yet reversed, and the list at `j`, reversed so far, whose values together give `List.reverse vs`. A turn of the loop takes the first node off the list at `i` by `Existential`, reads and rewrites its second cell by `Lookup` and `Mutation`, each joined to the rest of the heap by `Frame`, and puts the node in front of the list at `j`. The example `language_all_derives_imp_pointer_reverse` in [`test/LanguageAll.v`](../../test/LanguageAll.v) reverses the list `1`, `2`.

## What it does not say

- **No completeness.** The rules are sound; that they give every valid triple is not proved.
- **No separating implication**, the magic wand `-*`, and no predicate for a tree in the heap.
- **No pointer type.** An address is an integer, and every integer can be one: `#X + 1` is an address too.
- **Nothing about stopping.** As in `Imp`, a triple speaks of the runs that stop, and of faults.
- **Assertions are Rocq propositions.** The side condition of the frame rule is a property of `r`, not a test of which variables a formula names.

---

*Last revision: 2026-12-21*
