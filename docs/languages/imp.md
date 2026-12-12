<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Imp

`theories/Language/Imp.v` holds `Imp`, the small imperative language of the textbooks (Winskel's IMP): its programs as values, the state they change, two ways to say how a program runs, which agree, and Hoare logic, which proves what a program does for every input. `From Principia Require Import Language.All` brings it.

Back to [Language](../language.md).

---

## The problem

A program of an imperative language changes the values of its variables: `x := x + 1` adds one to `x`, and `while` repeats a command. A proof about such programs needs the programs as values, the values of the variables as a state, and a definition of what a program does to the state.

## Programs as values

A variable is a location, named by a number.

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

## Notations

A program can be written between `\imp<{` and `}>`, close to the textbook, with no space between `imp` and `<{`. The name in front says which language's grammar reads the program, so another language of the layer can have its own brackets the same way. Each row is one form, written three ways:

| Notation | Textbook | Constructors |
|:---|:---|:---|
| `skip` | `skip` | `Skip` |
| `#X := a` | `X := a` | `Assignment X a` |
| `c ; d` | `c ; d` | `Sequence c d` |
| `if g then c else d end` | `if g then c else d` | `Conditional g c d` |
| `while g do c end` | `while g do c` | `While g c` |
| `1` | `1` | `Number 1` |
| `#X` | `X` | `Location X` |
| `a + b`, `a - b`, `a * b` | `a + b`, `a - b`, `a * b` | `Addition a b`, `Subtraction a b`, `Multiplication a b` |
| `true`, `false` | `true`, `false` | `Constant true`, `Constant false` |
| `a = b`, `a <= b` | `a = b`, `a <= b` | `Equal a b`, `LessOrEqual a b` |
| `~ g`, `g && h`, `g || h` | `not g`, `g and h`, `g or h` | `Negation g`, `Conjunction g h`, `Disjunction g h` |

`*` binds tighter than `+` and `-`, these tighter than `=` and `<=`, and these tighter than `~`, `&&` and `||`, in that order.

The factorial of `x` in the textbook:

```
y := 1 ;
while not (x = 0) do
  y := y * x ;
  x := x - 1
```

The same program with the notations, and with the constructors. Rocq checks that the two are one value:

```
From Principia Require Import Language.All.

Definition X : \Nat0 := 0%n0.
Definition Y : \Nat0 := 1%n0.

Example factorial
  : \imp<{
      #Y := 1 ;
      while ~ #X = 0 do
        #Y := #Y * #X ;
        #X := #X - 1
      end
    }>
    = Imp.Sequence
        (Imp.Assignment Y (Imp.Arithmetic.Number 1%z))
        (Imp.While
          (Imp.Boolean.Negation
            (Imp.Boolean.Equal (Imp.Arithmetic.Location X) (Imp.Arithmetic.Number 0%z)))
          (Imp.Sequence
            (Imp.Assignment Y
              (Imp.Arithmetic.Multiplication
                (Imp.Arithmetic.Location Y) (Imp.Arithmetic.Location X)))
            (Imp.Assignment X
              (Imp.Arithmetic.Subtraction
                (Imp.Arithmetic.Location X) (Imp.Arithmetic.Number 1%z)))))
  := Identity.reflexivity _.
```

The notations have three limits:

- **`#` on both sides.** A location is written `#X` where it is read and where it is written.
- **A location is a global name**, such as `X` above. A bound variable `y` is printed as `#y`, but it cannot be written in a program; a law about any location is written with the constructors.
- **Three new keywords.** `skip`, `while` and `do` are keywords wherever `Imp` is imported, so none of them can name a variable.

## The state

`Imp.State` gives each location an integer. `Imp.Arithmetic.evaluate a s` is the value of `a` in the state `s`, and `Imp.Boolean.evaluate` does the same for a boolean expression. `x := a` changes one location: the state after it is `Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s)`.

```
From Principia Require Import Language.All.

Compute Imp.Arithmetic.evaluate
  (Imp.Arithmetic.Addition (Imp.Arithmetic.Number 2%z) (Imp.Arithmetic.Location 0%n0))
  (Assignment.McCarthy.store (\fun (n : \Nat0) . 0%z) (0%n0 \assignment 3%z)).
(* 5 *)
```

## How a program runs

| Name | What it is |
|:---|:---|
| `Imp.Execution c s t` | The big-step semantics: `c`, started in the state `s`, stops in the state `t`. |
| `Imp.Step (c \product s) (c' \product s')` | The small-step semantics: one step takes the command `c` in the state `s` to the command `c'` in the state `s'`. |
| `Imp.Reduction (c \product s) (c' \product s')` | Zero steps or more: `Closure.Reflexive (Closure.Transitive Step)`. |

`Execution` is a relation, not a function, since a program may never stop: `\imp<{ while true do skip end }>` has no state `t` that it stops in. A step computes each expression it needs at once.

The program `x := 1 ; y := x + 1`, started where every location holds `0`, stops with `y` at `2`:

```
From Principia Require Import Language.All.

Definition X : \Nat0 := 0%n0.
Definition Y : \Nat0 := 1%n0.

Example run
  : \forsome (t : Imp.State),
      Imp.Execution \imp<{ #X := 1 ; #Y := #X + 1 }> (\fun (n : \Nat0) . 0%z) t
      \Conjunction t Y = 2%z
  := Exists.introduction _
       ((Imp.Execution.sequence _ _ _ _ _
           (Imp.Execution.assignment _ _ _) (Imp.Execution.assignment _ _ _)) \conj
         (Identity.reflexivity _)).
```

## The laws

- **`Imp.Law.execution.determinism`**: a program started in one state stops in one state at most.
- **`Imp.Law.execution.reduction`** and **`Imp.Law.reduction.execution`**: the two semantics agree. A run from `s` that stops in `t` is a reduction from `c \product s` to `Imp.Skip \product t`, and such a reduction is a run.

```
Imp.Law.execution.reduction
  : \forall (c : Imp) (s : Imp.State) (t : Imp.State),
      Imp.Execution c s t -> Imp.Reduction (c \product s) (Imp.Skip \product t)

Imp.Law.reduction.execution
  : \forall (c : Imp) (s : Imp.State) (t : Imp.State),
      Imp.Reduction (c \product s) (Imp.Skip \product t) -> Imp.Execution c s t
```

## Hoare logic

A triple `{{ p }} c {{ q }}` says: `c`, started in a state where `p` holds, stops, if it stops, in a state where `q` holds. It is `Imp.Hoare.Valid p c q`. `p` and `q` are assertions, `Imp.Assertion`: properties of a state, such as `\fun s . s X = 0`. The notation stands in `principia_imp_scope`: open it with `Local Open Scope principia_imp_scope.`, or write `({{ p }} c {{ q }})%imp`.

To prove a triple for every input without looking at the runs, `Imp.Hoare.Derivable` gives a rule for each form of command, after Hoare (1969), and the rule of consequence:

| Constructor | Textbook rule |
|:---|:---|
| `skip` | `{p} skip {p}` |
| `assignment` | `{q[x := a]} x := a {q}` |
| `composition` | from `{p} c {q}` and `{q} d {r}`: `{p} c ; d {r}` |
| `conditional` | from `{p and b} c {q}` and `{p and not b} d {q}`: `{p} if b then c else d {q}` |
| `iteration` | from `{p and b} c {p}`: `{p} while b do c {p and not b}` |
| `consequence` | from `p' -> p`, `{p} c {q}` and `q -> q'`: `{p'} c {q'}` |

In `assignment`, `q[x := a]` is `q` read in the state after the assignment: `\fun s . q (Assignment.McCarthy.store s (x \assignment Imp.Arithmetic.evaluate a s))`. In `iteration`, `p` is the loop invariant: it holds before each turn of the loop and after it.

**`Imp.Hoare.Law.soundness`**: every triple the rules give holds.

```
Imp.Hoare.Law.soundness
  : \forall (p : Imp.Assertion) (c : Imp) (q : Imp.Assertion),
      Imp.Hoare.Derivable p c q -> {{ p }} c {{ q }}
```

**An example.** The program below multiplies `X` by `Y` into `Z` by repeated addition. Its invariant is `Z + X * Y = m * n`, with `m` and `n` the values `X` and `Y` start with:

- `start`: after `#Z := 0`, the invariant holds, since `0 + m * n = m * n`;
- `round`: one turn of the loop keeps it, since `(z + y) + (x - 1) * y = z + x * y`;
- `finish`: when the loop stops, `X` is `0`, so `Z = m * n`.

The setup and the three facts:

```
From Principia Require Import Language.All.

Local Open Scope principia_imp_scope.

Definition X : \Nat0 := 0%n0.
Definition Y : \Nat0 := 1%n0.
Definition Z : \Nat0 := 2%n0.

Definition multiplication : Imp :=
  \imp<{
    #Z := 0 ;
    while ~ #X = 0 do
      #Z := #Z + #Y ;
      #X := #X - 1
    end
  }>.

Definition invariant := \fun (m : \Integer) (n : \Integer) (s : Imp.State) .
  (s Z \add s X \mul s Y = m \mul n).

Lemma start
  : \forall (m : \Integer) (n : \Integer) (s : Imp.State),
      s X = m \Conjunction s Y = n -> (0 \add s X \mul s Y = m \mul n)%z.
Proof.
  intros m n s h.
  match &h with | hx hy end.
  leibniz
    -> &hx,
    -> &hy,
    -> (Integer.Law.addition.left.identity (&m \mul &n))
    in |- *.
  quod idem est.
Qed.

Lemma round
  : \forall (m : \Integer) (n : \Integer) (s : Imp.State),
      (s Z \add s X \mul s Y = m \mul n)
      -> ((s Z \add s Y) \add (s X \sub 1) \mul s Y = m \mul n)%z.
Proof.
  intros m n s h.
  euclid ((&s Z \add &s Y) \add (&s X \sub 1) \mul &s Y)%z
    = ((&s Z \add &s Y) \add (&s X \add (\negate (1))) \mul &s Y)%z
        per Integer.Law.subtraction.specification (&s X) 1%z
    = ((&s Z \add &s Y) \add (&s X \mul &s Y \add (\negate (1)) \mul &s Y))%z
        per Integer.Law.multiplication.right.distributivity.over.addition (&s Y) (&s X)
              (\negate (1))%z
    = ((&s Z \add &s Y) \add (&s X \mul &s Y \add (\negate (1 \mul &s Y))))%z
        per Integer.Law.multiplication.left.negation 1%z (&s Y)
    = ((&s Z \add &s Y) \add (&s X \mul &s Y \add (\negate (&s Y))))
        per Integer.Law.multiplication.left.identity (&s Y)
    = (&s Z \add (&s Y \add (&s X \mul &s Y \add (\negate (&s Y)))))
        per Integer.Law.addition.associativity (&s Z) (&s Y) (&s X \mul &s Y \add (\negate (&s Y)))
    = (&s Z \add (&s X \mul &s Y \add (&s Y \add (\negate (&s Y)))))
        per Integer.Law.addition.left.commutativity (&s Y) (&s X \mul &s Y) (\negate (&s Y))
    = (&s Z \add (&s X \mul &s Y \add 0))%z
        per Integer.Law.addition.right.inverse (&s Y)
    = (&s Z \add &s X \mul &s Y)
        per Integer.Law.addition.right.identity (&s X \mul &s Y)
    = (&m \mul &n)
        per &h.
Qed.

Lemma finish
  : \forall (m : \Integer) (n : \Integer) (s : Imp.State),
      (s Z \add s X \mul s Y = m \mul n)
      -> \not ((s X) == 0%z) = false
      -> s Z = (m \mul n).
Proof.
  intros m n s h f.
  let proof g := congru (\not), &f.
  leibniz (Bool.Law.not.involution ((&s X) == 0%z)) in &g.
  let proof x0 := modus aequans (Setoid.Decidable.reflection (&s X) 0%z), &g.
  leibniz
    -> &x0,
    -> (Integer.Law.multiplication.left.annihilation (&s Y)),
    -> (Integer.Law.addition.right.identity (&s Z))
    in &h.
  ipso &h.
Qed.
```

The rules put them together, in the same file:

```
Example multiplication_correct
  : \forall (m : \Integer) (n : \Integer),
      {{ \fun (s : Imp.State) . s X = m \Conjunction s Y = n }}
        multiplication
      {{ \fun (s : Imp.State) . s Z = (m \mul n) }}.
Proof.
  intros m n.
  let test := Imp.Boolean.Negation
                (Imp.Boolean.Equal (Imp.Arithmetic.Location X) (Imp.Arithmetic.Number 0%z)).
  let proof initialization
    : Imp.Hoare.Derivable
        (\fun (s : Imp.State) . s X = &m \Conjunction s Y = &n) \imp<{ #Z := 0 }> (invariant &m &n)
    := Imp.Hoare.Derivable.consequence _ _ _ _ _
         (\fun (s : Imp.State) (h : s X = &m \Conjunction s Y = &n) . start &m &n s h)
         (Imp.Hoare.Derivable.assignment (invariant &m &n) Z (Imp.Arithmetic.Number 0%z))
         (\fun (s : Imp.State) (h : invariant &m &n s) . h).
  let proof body
    : Imp.Hoare.Derivable
        (\fun (s : Imp.State) . invariant &m &n s \Conjunction Imp.Boolean.evaluate &test s = true)
        \imp<{ #Z := #Z + #Y ; #X := #X - 1 }>
        (invariant &m &n)
    := Imp.Hoare.Derivable.consequence _ _ _ _ _
         (\fun (s : Imp.State)
             (h : invariant &m &n s \Conjunction Imp.Boolean.evaluate &test s = true) .
           match h with Conjunction.introduction a _ => round &m &n s a end)
         (Imp.Hoare.Derivable.composition _ _ _ _ _
           (Imp.Hoare.Derivable.assignment _ Z
             (Imp.Arithmetic.Addition (Imp.Arithmetic.Location Z) (Imp.Arithmetic.Location Y)))
           (Imp.Hoare.Derivable.assignment (invariant &m &n) X
             (Imp.Arithmetic.Subtraction
               (Imp.Arithmetic.Location X) (Imp.Arithmetic.Number 1%z))))
         (\fun (s : Imp.State) (h : invariant &m &n s) . h).
  let proof loop
    : Imp.Hoare.Derivable
        (invariant &m &n) (Imp.While &test \imp<{ #Z := #Z + #Y ; #X := #X - 1 }>)
        (\fun (s : Imp.State) . s Z = (&m \mul &n))
    := Imp.Hoare.Derivable.consequence _ _ _ _ _
         (\fun (s : Imp.State) (h : invariant &m &n s) . h)
         (Imp.Hoare.Derivable.iteration (invariant &m &n) &test _ &body)
         (\fun (s : Imp.State)
             (h : invariant &m &n s \Conjunction Imp.Boolean.evaluate &test s = false) .
           match h with Conjunction.introduction a b => finish &m &n s a b end).
  let proof facto
    := Imp.Hoare.Law.soundness _ _ _ (Imp.Hoare.Derivable.composition _ _ _ _ _ &initialization &loop).
  ipso facto.
Qed.
```

In `body`, the two assignments name their expressions: Rocq has to know them before it can compare the precondition the rules give with the one `round` proves.

**`Imp.Hoare.Law.completeness`**: the rules give every triple that holds.

```
Imp.Hoare.Law.completeness
  : \forall (p : Imp.Assertion) (c : Imp) (q : Imp.Assertion),
      {{ p }} c {{ q }} -> Imp.Hoare.Derivable p c q
```

The proof goes through the weakest precondition, `Imp.Hoare.Precondition.Weakest c q`: the states from which every run of `c` that stops ends where `q` holds. It asks nothing of a run that never stops, so the textbooks also call it the weakest liberal precondition.

- **`Imp.Hoare.Law.precondition.weakest.characterization`**: a precondition makes a triple valid exactly when it implies the weakest one.
- **`Imp.Hoare.Law.precondition.weakest.derivability`**: the rules give `Derivable (Precondition.Weakest c q) c q` for every `c` and `q`. For a loop, the invariant is the weakest precondition of the loop itself.

The rule of consequence joins the two. The completeness is relative, in Cook's sense: an assertion is any Rocq proposition, so the weakest precondition is always one, and the implications that the rule of consequence needs are left to proofs in Rocq.

## Verification conditions

Most of the proof by the rules above only puts rules together, and which rule comes next follows from the program. Only the loop invariant needs a person. `Imp.Hoare.Annotated` is a program whose loops carry their invariants, with the constructors of `Imp` and `While i b c` for a loop with the invariant `i`. From it three functions compute the rest:

| Function | What it gives |
|:---|:---|
| `Imp.Hoare.Annotated.erase c` | The program without its invariants. |
| `Imp.Hoare.Annotated.Precondition c q` | The precondition the rules give `c` for `q`, read backward; a loop's is its invariant. |
| `Imp.Hoare.Annotated.Conditions c q` | What is left to prove: for each loop, that a turn keeps the invariant, and that the invariant gives what follows the loop. |

**`Imp.Hoare.Annotated.Law.conditions.soundness`**: when the conditions hold, the rules give the computed precondition.

```
Imp.Hoare.Annotated.Law.conditions.soundness
  : \forall (c : Imp.Hoare.Annotated) (q : Imp.Assertion),
      Imp.Hoare.Annotated.Conditions c q
      -> Imp.Hoare.Derivable (Imp.Hoare.Annotated.Precondition c q)
           (Imp.Hoare.Annotated.erase c) q
```

The multiplication again, in the same file. The conditions are `round` and `finish`, and `start` gives the precondition; the rules are not named:

```
Definition annotated := \fun (m : \Integer) (n : \Integer) .
  Imp.Hoare.Annotated.Sequence
    (Imp.Hoare.Annotated.Assignment Z (Imp.Arithmetic.Number 0%z))
    (Imp.Hoare.Annotated.While (invariant m n)
      (Imp.Boolean.Negation
        (Imp.Boolean.Equal (Imp.Arithmetic.Location X) (Imp.Arithmetic.Number 0%z)))
      (Imp.Hoare.Annotated.Sequence
        (Imp.Hoare.Annotated.Assignment Z
          (Imp.Arithmetic.Addition (Imp.Arithmetic.Location Z) (Imp.Arithmetic.Location Y)))
        (Imp.Hoare.Annotated.Assignment X
          (Imp.Arithmetic.Subtraction
            (Imp.Arithmetic.Location X) (Imp.Arithmetic.Number 1%z))))).

Example multiplication_correct_by_conditions
  : \forall (m : \Integer) (n : \Integer),
      {{ \fun (s : Imp.State) . s X = m \Conjunction s Y = n }}
        multiplication
      {{ \fun (s : Imp.State) . s Z = (m \mul n) }}.
Proof.
  intros m n.
  let post := \fun (s : Imp.State) . s Z = (&m \mul &n).
  let proof conditions
    : Imp.Hoare.Annotated.Conditions (annotated &m &n) &post
    := \verum \conj
         ((\fun (s : Imp.State) h .
             match h with Conjunction.introduction a _ => round &m &n s a end) \conj
           ((\verum \conj \verum) \conj
             (\fun (s : Imp.State) h .
               match h with Conjunction.introduction a b => finish &m &n s a b end))).
  let proof facto
    := Imp.Hoare.Law.soundness _ _ _
      (Imp.Hoare.Derivable.consequence _ _ _ _ _
        (\fun (s : Imp.State) (h : s X = &m \Conjunction s Y = &n) . start &m &n s h)
        (Imp.Hoare.Annotated.Law.conditions.soundness (annotated &m &n) &post &conditions)
        (\fun (s : Imp.State) (g : &post s) . g)).
  ipso facto.
Qed.
```

`Conditions` computes to a conjunction of the conditions, so the proof of `conditions` is the conditions themselves, in the order the program has them: `\verum` stands for a part that asks nothing, an assignment's.

## What it does not say

- **No memory but the locations.** There is no heap, no pointer and no allocation; [Imp with pointers](pointer.md) adds them.
- **No procedures.** A program is one command; nothing calls another.
- **No errors.** Every expression has a value: there is no division, and an integer has no bound, so nothing overflows.
- **Nothing about stopping.** The laws and the triples speak of the runs that stop; whether a program stops is not decided here.
- **Assertions are Rocq propositions.** An assertion is any `State -> \Prop`, not a formula of a language of its own.

---

*Last revision: 2026-12-12*
