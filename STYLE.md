<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Style

**How the Rocq code and the comments of Principia are written.** The rules hold for `theories/`; the content of `test/` follows none of them (D5). [Notation](docs/notation.md) lists the words the code writes for Rocq's symbols, and [Contributing](CONTRIBUTING.md) the steps of a contribution.

**Read this page with the words concealed.** The code writes each symbol as a backslash word, which an editor draws as the symbol (see [Reading the words as symbols](docs/notation.md#reading-the-words-as-symbols)). This page writes the drawn form: where it shows `∀ (x : 𝒰), x = x`, the file holds `\forall (x : \Universe), x = x`.

The rules are deliberately customized, and in places stricter than common Rocq practice. Where they and common practice disagree, this file wins.

- **Part A -- Definition and Fixpoint**: how a definition, a type and an instance are laid out, and how the case of a name reads.
- **Part B -- Theorem and its kin**: how a proof is laid out, in a `Theorem`, a `Lemma` or a local lemma.
- **Part C -- Comments**: the license header, the plain style and extended definition comments.
- **Part D -- Miscellaneous**: what holds for every declaration, the imports, the notations, the folder `test/`, the localities, and the line width.

The rules of Parts A, B and D change nothing in the term Rocq builds -- Rocq's printer echoes the code back in its own form whatever was written -- so they choose what a reader of the source sees. Rule D3 is the exception: the order of imports can change what a name means.

---

## Part A -- Definition and Fixpoint

### A1 -- A definition's arguments go to the right of the `:=`

**Write `Definition f := λ (x : X) . ...`, not `Definition f (x : X) := ...`.** `Definition` binds a name to a term, and a function is written as the term it is. Where the type is stated, it stands whole before the `:=`.

**`Fixpoint` keeps its binders on the left**: the guard checker looks for the decreasing argument among them, and moved to the right the definition fails ("Recursive definition of len is ill-formed.").

```rocq
(* [ℕ₀ -> ℕ₀] *)
Definition double := λ (n : ℕ₀) . n + n.

(* [∀ {A : 𝒰}, ℒ[A] -> ℕ₀] *)
Fixpoint length {A : 𝒰} (l : ℒ[A]) : ℕ₀ :=
  match l with
  | []      => 0%n0
  | _ :: l' => ++ (length l')
  end.
```

### A2 -- Every `Definition` and `Fixpoint` states its full type above it

**Give the full type immediately above every `Definition` and `Fixpoint`.** Use `(* [type] *)` in the plain style (C2) or the `Type:` field in an extended definition comment (C11).

Write the type that `About <name>` reports, using the words of the code (`∀`, `𝒰`, `𝒰ₚ`, `⋀`, ...) for the symbols it prints. Keep implicit arguments in braces and give each binder its own annotation (D1). Use the file's only-parsing abbreviation for the type it stands for, as in `[Date -> Day]` in `Date.v`. A definition written as in A1 can leave its result type implicit. Check the comment against `About <name>` because Rocq skips comments.

### A3 -- Every constructor gets a `|`, including the only one

**An `Inductive` writes `|` before every constructor**, so that a second constructor is a one-line diff and every constructor line looks like the others.

```rocq
Inductive T : 𝒰 :=
  | introduction : ℕ₀ -> T.
```

### A4 -- An `Instance` puts its name, its type and its body on separate lines

```rocq
Instance Map_Avl_sized
  : ∀ {K : 𝒰} {E : Comparable K} {R : K -> K -> 𝒰ₚ} {O : Ordered R}
      {V : 𝒰}, Sized (Map.Avl K V) :=
  λ (K : 𝒰) (E : Comparable K) (R : K -> K -> 𝒰ₚ) (O : Ordered R) (V : 𝒰) .
    ({| Sized.cardinality := @Map.Avl.size K E R O V |}).
```

The type -- which class, for which type -- is the point of an instance; on its own line it is read without scanning.

### A5 -- A name's case tells a statement from a computation

**The test is whether the name, applied to all its arguments, can stand after a `:`. A `Definition` or `Fixpoint` that can is a type or a proposition, and is CamelCase; one that cannot is a value it computes, and is lowercase**, so a reader knows from the name alone whether it states or computes. The line is not drawn between `𝒰ₚ` and everything else: `Nat0.Proposition.Divides d n` can be the statement of a theorem and `List.Heterogeneous.Element types i` the type of a variable, so both are CamelCase, while nothing has the type `Nat0.divides d n`, which is `true` or `false`. A value standing for a constructor keeps its casing (`Rational.Zero`). **Every constructor is CamelCase, of a data type and of a `Prop` alike** (`Lambda.Abstraction`, `Lambda.Simple.Typing.Abstraction`, `Closure.Transitive.Step`), so that a constructor is told from a function and from a law (which has `.Law.` in its path). The exception is a constructor whose name is written in lowercase wherever it is used, in the literature of its subject or in every language: `true`, `false`, Allen's relations between intervals (`before`, `finished_by`), the bytes of `Literal.Byte` (`x00`), `introduction` for the one constructor of a type, etc.

**The path tells what a capitalized name is.** A proposition stated by a `Definition` or a `Fixpoint` stands in the module `Proposition` of its type (`List.Proposition.Sorted`), as a law stands in `Law` (`List.Law.sortedness.reflection`) and a test read with "is" in `test` (`List.test.sorted`): a name with `.Proposition.` in its path states, one with `.Law.` is proved, one with `.test.` computes a `𝔹`. A proposition declared by an `Inductive` has a module of its own (`Closure.Transitive`) and stands in no `Proposition`, and neither does an assertion of a program logic (`Imp.Pointer.Assertion.PointsTo`), which `.Assertion.` in its path already names as a proposition about a state; a constructor and a type have none of the three in their path.

```rocq
List.Proposition.Sorted R l        (* 𝒰ₚ: states that l is sorted by R *)
List.test.sorted l                 (* 𝔹: computes whether it is *)
List.Law.sortedness.reflection l   (* a proof that the two agree *)

Nat0.Proposition.LessThan m n      (* 𝒰ₚ: states that m is less than n *)
Nat0.less_than m n                 (* 𝔹: computes whether it is *)

Nat0.Proposition.Even n            (* 𝒰ₚ *)
Nat0.test.even n                   (* 𝔹 *)

List.Heterogeneous.Element types i (* 𝒰: the type at place i *)
List.Heterogeneous.get x i         (* Option: the element at place i *)
```

---

## Part B -- Theorem and its kin

### B1 -- A two-character bullet over several lines stands alone

**A two-character bullet (`--`, `++`, `**`) whose tactics take two lines or more stands alone on its line**, its tactics below it at the bullet's column + 2. A bullet whose tactic takes one line keeps it on the bullet's line. The bullet and the space after it are three characters, so a tactic after a bullet at an even column stands at an odd one; a bullet cannot be replaced by a one-character bullet that an enclosing level uses ("Wrong bullet -: Current bullet * is not finished.").

```rocq
      * intro h.
        match h with | h1 | h2 end.
        --
          let proof facto := modus aequans p, (disjoin (modus aequans q, (disjoin h1, _)), _).
          ipso facto.
        -- ipso (modus aequans p, (disjoin _, h2)).
```

### B2 -- A `let proof` with a type puts its type and its value on lines of their own

**A `let proof` that states its type puts the type and the value each on a line of its own, below `let` and indented by two -- three lines at least, however short it is**: never `let proof h : T := v` on one line, nor the type or the value beside `let proof h`. A `let proof` without a type stays on one line when it fits, and otherwise puts its value below; a value that goes on over more lines is indented under its `:=`.

```rocq
  let proof e
    := positive.injectivity e.
  let proof h
    : Nat0.Proposition.LessThan m n
    := order.strict.transitivity a b.
```

### B3 -- A `leibniz` with several equations puts each on a line of its own

**A single equation stays on the line of `leibniz`, with no arrow, its converse written `(symm <e>)`; several equations stand one per line below `leibniz`, indented by two, each with its arrow, and `in <places>.` takes the last line**: `->` on every line or `<-` on every line, and `leibniz?` with no arrow where their directions differ. The tactic refuses every other shape.

```rocq
  leibniz (symm (concatenation.associativity p q r)) in |- *.
  leibniz
    <- (Tree.Canonical.Law.building.flattening l),
    <- (keys (Tree.Canonical.build l))
    in mapped.
  leibniz?
    e,
    ab
    in ax.
```

### B4 -- Context names and globals

**Write a context name bare unless Rocq can resolve it as a global at that point.** This holds for a hypothesis, a local definition and a type introduced by `intros`. A global may come from an import or from an earlier declaration in the same module. If a law named `reflexivity` is in scope, mark a hypothesis of that name with `&` both in a term (`ipso &reflexivity.`) and as a tactic argument (`rm &reflexivity.`).

A name being introduced is always bare, as in `intro h`, `let proof p`, a branch of `match` or a binder of `λ`. Write `facto` bare throughout. Folding or unfolding a local definition writes its name with `&` whatever is in scope, as part of the syntax of `let`, `unfold` and `apply δ-reduction`: `let &y in |- *`, `unfold &y in |- *`.

---

## Part C -- Comments

### C1 -- Every file opens with its license and its author

**Every file that can hold a comment opens with two SPDX tags, one per line -- `SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>`, then `SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0` -- and one blank line after them**. Each comment syntax frames them so that the tag lines end at their value: in `.v` the framed comment of C4; in Markdown (`README.md`, `STYLE.md`, `docs/*.md`, `CHANGELOG.md`, `.github/pull_request_template.md`, etc.) `<!--` and `-->` on lines of their own around the two bare tags; `; ` before each tag in `dune`; `# ` in `.gitignore`, `_CoqProject`, Makefiles, YAML and opam files. Headers only: the repo carries no `LICENSES/` or `REUSE.toml`, so it is not REUSE-compliant. Exempt: `LICENSE`, which has no comment syntax and is the PolyForm text with the line `Required Notice: Copyright Junzhe Wang <research@junzhewang.de>` above it; any generated file, such as `opam/rocq-principia.opam`, which `dune build @opam` rewrites; and `dune-project`, whose metadata already names the author and the license. The commercial license is described in `COMMERCIAL.md`, contact `licensing@junzhewang.de`.

```rocq
(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
```

### C2 -- Concise by default

**Say it in the fewest words that still carry the fact.** A longer comment is the exception, not the default.

For an extended definition comment, use C11.

**The plain style**:

- **One sentence per item is the aim, three the ceiling**, in plain words; the sentence to keep is the one that names what the thing is. A first sense of what "the reader must know" runs far too long.
- Say what the item is, or when it holds.
- Do not explain Rocq itself: why a scope is opened, why an argument is implicit, what `Export` or `only parsing` does.
- Do not go into other fields or their literature; the item's own subject is enough.

```rocq
(* Too sophisticated. *)
(* [step] is extensional: it is invariant under pointwise equality of
 * its functional argument, which stands in for function extensionality.
 *)

(* Plain. *)
(* [step] is extensional when [step x f] and [step x g] are the same whenever
 * [f] and [g] agree on every input.
 *)
```

**Concision is cutting words, never facts -- and the facts a reader has to know are fewer than they seem.** Keep the fact the code cannot show, and drop the rest.

### C3 -- A marker is never bare

**`TODO: <text>` is the only permitted form**, and the text says what the marker waits on: a technical blocker in the code, never a plan, a date or a discussion (C8). `TODO` for planned work, `FIXME` for something known to be wrong, `HACK` for a deliberate ugliness with its reason. A proof that must not be trusted is `Admitted`, which `Print Assumptions` shows, not a comment.

### C4 -- A comment that spans lines is framed

**A multi-line comment opens with `(*`, runs a ` * ` down the left edge of every line after the first, and closes with ` *)` alone on the last line.** A comment that fits on one line stays on one line. The rail marks every line as prose once the opener has scrolled away, and a new last line is a one-line diff.

```rocq
(* Framed: the rail marks every line as comment, and the closer sits
 * on its own line so the next addition does not touch this one.
 *)
```

### C5 -- A comment speaks of its own subject only

**Forbidden, not discouraged.** A comment explains its item in its own terms: what it is, what it does, and why it is shaped so. It never names a client that uses it (`[U8.conversion.shifting.right]` in `Byte.v`), never says what the item is for elsewhere ("so that adders chain"), never says how another part of the library uses a word, and never justifies a shape by another type's proof. A dependency the code itself uses may be named.

```rocq
(* Not this: the second half is about the library, not about the graph. *)
(* The number of edges, called the size of the graph in graph theory; [size]
 * means the number of elements elsewhere in the library.
 *)

(* This. *)
(* The number of edges, called the size of the graph in graph theory. *)
```

### C6 -- A comment does not restate the code

**The code already says what an item is built from; the comment says what the item is.** A type's file does not explain its own layout either: the house rules (the module, the carrier `T`, the scope opened inside, `Export (notations)`) are left out. What the code and the rules cannot say -- the concept, the condition, the reason for a shape -- is what stays.

```rocq
(* Not this: the definition below already shows the map and the sets. *)
(* A graph whose edges have a direction, stored as a sorted map from each
 * vertex to the set of its successors.
 *)

(* This: the concept only. *)
(* A graph whose edges have a direction: an edge from [u] to [v] is not one
 * from [v] to [u].
 *)
```

**A collection's comments speak of the collection, never of the list or tree that holds it**: a reader of a set's operation meets its elements, not the structure inside.

```rocq
(* Not this. *)
(* The elements, in the order the list inside holds them. *)
(* A set walks as the list inside. *)

(* This. *)
(* The elements of [s], as a list. *)
(* Walking a set visits each of its elements once. *)
```

### C7 -- A word that names code means only that code

**In a comment, `none`, `some`, `list`, `true` and their kin read as `None`, `Some`, `List`, `true`.** Use such a word only for the term it names; for anything else, say what it is ("the empty set where [u] is not a vertex", not "none").

### C8 -- A comment documents the code, not the discussion around it

**A reader has the code and nothing else to attach prose to.** A comment never argues for a design, never answers an objection, and never alludes to a discussion or a plan ("as discussed", "for now", "later"). A tactic's comment gives its grammar: the forms it accepts, what each slot is, what each form does.

### C9 -- A comment never counts its siblings

**A comment names its subject, never its position among others** ("A fifth scope", "The third case"); the count goes stale with the next sibling.

### C10 -- Nested brackets never touch

**When quoted code holds brackets of its own, a space stands between the two brackets, so that no `[[` or `]]` appears**: `[[` is a notation of the library (the strict order of a lattice). A comment about the notation `[[` itself still writes it, as the quoted code `[a [[ c]` does.

```rocq
(* Not this. *)
(* [Mutation e e'] is [[e] := e'], and [[]] is the empty list. *)

(* This. *)
(* [Mutation e e'] is [ [e] := e' ], and [ [] ] is the empty list. *)
```

### C11 -- Extended definition comments

**Use an extended definition comment to explain what an application returns.** For example, `Induced R f` already denotes a relation before it receives `y` and `x`. In `Induction.Step`, the result type `𝒰` alone leaves the structure of the induction step implicit.

**It is the exception, for a definition whose type does not show what its application returns.** Every other comment keeps the plain style (C2).

Write three consecutive comments above the definition.

1. **Meaning.** Start with `Let ...` to introduce the parameters and their mathematical roles. Use `The application [...] returns ...` to name the result, then `For any ...` to explain what the result does or when it holds. Use the public spelling in the prose.
2. **Full path.** Put the declaration's path on its own line, including the final `.T` where applicable.
3. **Type and schematic representation.** In one framed comment (C4), give the full type from A2 under `Type:` without universe levels. Leave one blank line with the ` *` prefix. Under `Schematic representation:`, use symbolic levels such as `𝒰@{i}` and `𝒰@{j}`. After the `∀` binders, give each argument of the application its own line and group the result in parentheses.

The schematic representation is a reading aid. In `Induction.Step` it sketches the returned type by replacing `R y x` and `F y` with their sorts, `𝒰ₚ` and `𝒰@{j}`. That substitution hides how the types depend on `x` and `y`. Only the `Type:` field gives the Rocq signature.

```rocq
(* Let [A] and [B] be types, [R : B -> B -> 𝒰ₚ] a binary relation
 * on [B], and [f : A -> B] a function from [A] to [B].
 * The application [Induced R f] returns the binary relation on [A]
 * induced by [R] along [f].
 * For any [y : A] and [x : A], [Induced R f y x] holds if and only if
 * [R (f y) (f x)] holds.
 *)
(* Induced.T *)
(* Type:
 *   [∀ {A : 𝒰} {B : 𝒰},
 *      (B -> B -> 𝒰ₚ) -> (A -> B) -> A -> A -> 𝒰ₚ]
 *
 * Schematic representation:
 *   [∀ {A : 𝒰@{i}} {B : 𝒰@{j}},
 *      (B -> B -> 𝒰ₚ) ->
 *      (A -> B) ->
 *      (A -> A -> 𝒰ₚ)]
 *)
```

---

## Part D -- Miscellaneous

### D1 -- One binder, one annotation

**Write `(A : 𝒰) (B : 𝒰)`, never `(A B : 𝒰)`**, in `Definition`, `Fixpoint`, `Inductive`, `Theorem` and `fun` alike.

Grouping works only while the types agree, so the day one of them changes the group is broken up and the diff covers binders that did not change. Written apart, each binder is edited, reordered or removed on its own, and its type stands where it is.

```rocq
(* [∀ (A : 𝒰) (B : 𝒰), A -> B -> A] *)
Definition first := λ (A : 𝒰) (B : 𝒰) (a : A) (_ : B) . a.

(* Not this. *)
Definition first' := λ (A B : 𝒰) (a : A) (_ : B) . a.
```

### D2 -- Every line starts at an even column

**Every line is indented by 0, 2, 4, 6, ... columns.** A line continuing another is indented two further than the line it continues, never aligned one column past a parenthesis above it; aligning lands on odd columns and moves whenever a name on the line above is renamed. A bullet over several lines follows B1.

- **A line continuing the operand of `\Conjunction X` or `\Disjunction X` stands at the word's column + 14**, one column right of `X`. The columns are those of the file, so this rule and its example below keep the words.
- **Exception: the bars and the `end` of a `match` over several lines stand at the column of the `m` of `match`**, odd or not, so that the arms read as the arms of that `match`. A `match` too long for one line, the tactic's too, stands on three lines or more: `match ... with`, the branches, `end ...`.
- **Exception: the `;` lines of a record literal stand one column right of the `{|` that opens it**, under its `|`, so that the field names line up.

```rocq
      -> match o with
         | Imp.Pointer.Outcome.Normal t k => p t k /\ Imp.Boolean.evaluate b t = false
         | Imp.Pointer.Outcome.Fault => \Falsum
         end

          vs = (v :: vs')%list
          \Conjunction (e |-> [Imp.Arithmetic.Number v]%list_plus
                        ** Imp.Pointer.Assertion.LinkedList vs' (Imp.Arithmetic.Number j)) s h

  {| Ordered.transitivity  := transitivity
   ; Ordered.antisymmetry  := antisymmetry |}
```

Rocq does not read whitespace, so a build cannot tell a misplaced line; the diff can.

### D3 -- The `Require` lines are sorted

**Sort the `Require` lines alphabetically**, which orders them by library and then by module. A sorted block answers "is this already required" at a glance, and two branches that each add a line rarely collide.

Sorting changes meaning when two required modules define the same name: the one imported last wins, silently. So import order never carries meaning here: such a name is always written qualified (`Alpha.limit`), and the order is free to be alphabetical.

### D4 -- A notation's `: scope` goes on its own line

**In a `Notation` or an `Infix`, the `: scope` starts a new line, indented two columns**, where a reader finds at a glance in which scope the notation exists.

```rocq
Notation "p ** q" := (Assertion.Conjunction.Separating p q)
  (at level 40, left associativity)
  : principia_imp_pointer_scope.
```

### D5 -- `test/` follows none of these rules

**The files of `test/` hold only guards**, examples that check what the library computes and states, and no rule of this file binds them.

### D6 -- A locality is an attribute on a line of its own, and a setting always writes it

**A locality is written `#[local]`, `#[export]` or `#[global]`, alone on the line above its command -- never the keyword `Local`, never beside the command -- and a command that changes how Rocq reads, prints or searches always writes it, as the one Rocq applies when none is written, so that nothing rests on a default**: `#[export]` above `Instance`, `Existing Instance`, `Abbreviation`, `Add Printing Coercion` and `Ltac2 Set`; `#[global]` above `Notation`, `Reserved Notation`, `Number Notation`, `String Notation`, `Ltac2 Notation`, `Arguments`, `Coercion`, `Bind Scope`, `Delimit Scope`, `Open Scope`, `Register` and `Hint Mode`. A command that declares a name (`Definition`, `Theorem`, `Lemma`, `Fixpoint`, `Parameter`, `Axiom`, the `Ltac2` definitions, `Declare Scope`, `Create HintDb`, `Declare Custom Entry`) writes one only when it is local, so a local lemma is a `Lemma` under `#[local]`. `Module`, `Class` and `Inductive` take none, and `Set` and `Unset` take none where they have none, their default being one no attribute gives. Another attribute (`#[warnings=...]`) stands on its own line above the locality.

```rocq
#[local]
Lemma order_bottom : ∀ (x : Fast), 0 <= x.

#[export]
Instance Nat0_Fast_ordered
  : Ordered (<) :=

#[global]
Notation "a ∧ b" := (And.and a b)
  : principia_type_scope.
```

### D7 -- A line aims at 100 columns, a recommendation never forced

**A line is kept within 100 columns where it can be broken well, and a line that cannot -- a long token at a deep indent, a string -- stays long, without comment**. A line is broken at the outermost structure, as D2 indents it. A change that pushes a line past 100 columns need not wrap it: the line may stay or be wrapped, and either choice is right.

---

*Last revision: 2026-12-21*
