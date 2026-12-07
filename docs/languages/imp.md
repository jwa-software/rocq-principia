<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Imp

`theories/Language/Imp.v` holds `Imp`, the small imperative language of the textbooks (Winskel's IMP): its programs as values, the state they change, and two ways to say how a program runs, which agree. `From Principia Require Import Language.All` brings it.

Back to [Language](../language.md).

---

## The problem

A program of an imperative language changes the values of its variables: `x := x + 1` adds one to `x`, and `while` repeats a command. A proof about such programs needs the programs as values, the values of the variables as a state, and a definition of what a program does to the state.

## Programs as values

A variable is a location, named by a number: in the examples below, `x` is the location `0` and `y` the location `1`.

| Textbook | `Imp` |
|:---|:---|
| `skip` | `Skip` |
| `x := a` | `Assignment x a` |
| `c1 ; c2` | `Sequence c1 c2` |
| `if b then c1 else c2` | `Conditional b c1 c2` |
| `while b do c` | `While b c` |

The expressions have types of their own:

| Type | Constructors |
|:---|:---|
| `Imp.Arithmetic` | `Number`, `Location`, `Addition`, `Subtraction`, `Multiplication` |
| `Imp.Boolean` | `Constant`, `Equal`, `LessOrEqual`, `Negation`, `Conjunction`, `Disjunction` |

## The state

`Imp.State` gives each location an integer. `Imp.Arithmetic.evaluate a s` is the value of `a` in the state `s`, and `Imp.Boolean.evaluate` does the same for a boolean expression. `x := a` changes one location: the state after it is `Assignment.McCarthy.store s [x := Imp.Arithmetic.evaluate a s]`.

```
From Principia Require Import Language.All.

Compute Imp.Arithmetic.evaluate
  (Imp.Arithmetic.Addition (Imp.Arithmetic.Number 2%z) (Imp.Arithmetic.Location 0%n0))
  (Assignment.McCarthy.store (fun (n : Nat0) . 0%z) [0%n0 := 3%z]%assignment).
(* 5 *)
```

## How a program runs

| Name | What it is |
|:---|:---|
| `Imp.Execution c s t` | The big-step semantics: `c`, started in the state `s`, stops in the state `t`. |
| `Imp.Step (c, s) (c', s')` | The small-step semantics: one step takes the command `c` in the state `s` to the command `c'` in the state `s'`. |
| `Imp.Reduction (c, s) (c', s')` | Zero steps or more: `Closure.Reflexive (Closure.Transitive Step)`. |

`Execution` is a relation, not a function, since a program may never stop: `while true do skip` has no state `t` with `Execution (While (Constant true) Skip) s t`. A step computes each expression it needs at once.

The program `x := 1 ; y := x + 1`, started where every location holds `0`, stops with `y` at `2`:

```
From Principia Require Import Language.All.

Example run
  : forsome (t : Imp.State),
      Imp.Execution
        (Imp.Sequence
          (Imp.Assignment 0%n0 (Imp.Arithmetic.Number 1%z))
          (Imp.Assignment 1%n0
            (Imp.Arithmetic.Addition (Imp.Arithmetic.Location 0%n0) (Imp.Arithmetic.Number 1%z))))
        (fun (n : Nat0) . 0%z) t
      /\ t 1%n0 = 2%z
  := Exists.introduction _
       (conjoin
         (Imp.Execution.sequence _ _ _ _ _
           (Imp.Execution.assignment _ _ _) (Imp.Execution.assignment _ _ _)),
         (Identity.reflexivity _)).
```

## The laws

- **`Imp.execution.determinism`**: a program started in one state stops in one state at most.
- **`Imp.execution.reduction`** and **`Imp.reduction.execution`**: the two semantics agree. A run from `s` that stops in `t` is a reduction from `(c, s)` to `(Skip, t)`, and such a reduction is a run.

```
Imp.execution.reduction
  : forall (c : Imp) (s : Imp.State) (t : Imp.State),
      Imp.Execution c s t -> Imp.Reduction (c, s) (Imp.Skip, t)

Imp.reduction.execution
  : forall (c : Imp) (s : Imp.State) (t : Imp.State),
      Imp.Reduction (c, s) (Imp.Skip, t) -> Imp.Execution c s t
```

## What it does not say

- **No memory but the locations.** There is no heap, no pointer and no allocation.
- **No procedures.** A program is one command; nothing calls another.
- **No errors.** Every expression has a value: there is no division, and an integer has no bound, so nothing overflows.
- **Nothing about stopping.** The laws speak of the runs that stop; whether a program stops is not decided here.

---

*Last revision: 2026-12-07*
