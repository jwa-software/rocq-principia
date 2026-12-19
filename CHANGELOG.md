<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Changelog

The releases 0.7.1 to 0.59.2 list their pull requests; each pull request's description lists its breaking changes, every name removed or renamed with what replaces it.

## 0.59.2 -- 2026-12-19

- docs(style): name the ampersand that let and unfold write for a local definition (#404)

## 0.59.1 -- 2026-12-19

- refactor: write a name of the proof context bare unless a global shares it (#402)

## 0.59.0 -- 2026-12-19

- refactor!: add combinators and spell membership and inclusion by one notation each (#400)

## 0.58.0 -- 2026-12-14

- perf!: make Iterator.fold and List.collect tail-recursive (#398)

## 0.57.0 -- 2026-12-14

- refactor!: convert by the class Into and name the conventions represent and interpret (#396)

## 0.56.0 -- 2026-12-13

- refactor(Types)!: gather the laws of the empty collection under empty (#394)

## 0.55.0 -- 2026-12-13

- refactor!: name nothing with a keyword and a prime (#392)

## 0.54.0 -- 2026-12-13

- refactor(Tactic)!: name the eliminator of an induction after end by (#390)

## 0.53.0 -- 2026-12-13

- refactor!: make every recursion that computes tail-recursive (#388)

## 0.52.0 -- 2026-12-12

- refactor(Types)!: remove Menge.Predicate, the sets given by a predicate (#386)

## 0.51.0 -- 2026-12-12

- refactor!: split the directed graph, write the proof of Verum as \verum, add the reduction tactics (#384)

## 0.50.0 -- 2026-12-12

- refactor(Types)!: rename the empty type Empty to Void (#382)

## 0.49.2 -- 2026-12-12

- feat(Types): write the empty collection as \empty (#380)

## 0.49.1 -- 2026-12-12

- feat(Types): add Menge.Avl, a set of ordered elements on an AVL tree (#378)

## 0.49.0 -- 2026-12-12

- refactor!: write whole types and assignments by their words (#376)

## 0.48.1 -- 2026-12-12

- refactor: write the constructors of Bool bare (#374)

## 0.48.0 -- 2026-12-12

- refactor(Types)!: make List.Fixed and List.Heterogeneous inductive types (#372)

## 0.47.2 -- 2026-12-12

- style(Types): write a list of fixed length as \List.Fixed[n, A] (#370)

## 0.47.1 -- 2026-12-12

- refactor: write every lambda as \fun and every list type as \List[A] (#368)

## 0.47.0 -- 2026-12-12

- refactor(Types)!: make Graph.Directed an Inductive around its map (#366)

## 0.46.0 -- 2026-12-12

- refactor(Types)!: split the multiset into Multiset, Multiset.Avl and Multiset.Ordered (#364)

## 0.45.2 -- 2026-12-12

- docs: accept contributions under a contributor license agreement (#362)

## 0.45.1 -- 2026-12-12

- refactor: write every locality as an attribute on its own line (#360)

## 0.45.0 -- 2026-12-12

- refactor!: give every leibniz one shape, the tactic refusing the others (#358)

## 0.44.0 -- 2026-12-12

- refactor!: write map and bind infix, build Monad on Applicative and state the laws with the words (#356)

## 0.43.1 -- 2026-12-11

- refactor(Extended): write the infinities as \ninf and \pinf (#354)

## 0.43.0 -- 2026-12-11

- refactor!: split simpl into unfold and simpl (#352)

## 0.42.0 -- 2026-12-11

- refactor!: name the conversions every mutatis mutandis moves along (#350)

## 0.41.0 -- 2026-12-11

- refactor!: name the law in every per reflexionem (#348)

## 0.40.1 -- 2026-12-11

- style: write every let proof that states its type on three lines (#346)

## 0.40.0 -- 2026-12-11

- refactor!: read the order of Ordered as precedence (#344)

## 0.39.0 -- 2026-12-11

- refactor!: sort lists and heaps by the order of their elements (#342)

## 0.38.0 -- 2026-12-11

- refactor!: hold a directed graph in an ordered map so that equal graphs are equal (#340)

## 0.37.0 -- 2026-12-11

- refactor!: make every shared operation a class chosen by its operands' types (#338)

## 0.36.0 -- 2026-12-11

- refactor!: take the error type of Result first (#336)

## 0.35.0 -- 2026-12-11

- refactor!: make \and an operation chosen by type (#334)

## 0.34.4 -- 2026-12-10

- feat(Types): relate the sets of Unit to Bool (#332)

## 0.34.3 -- 2026-12-10

- style: print the ordered set and the maps by their names (#330)

## 0.34.2 -- 2026-12-10

- style: write list types with their element type in brackets (#328)

## 0.34.1 -- 2026-12-10

- style: write the connectives, the quantifiers and the sorts by their words (#326)

## 0.34.0 -- 2026-12-10

- refactor!: write the gate laws in lowercase (#324)

## 0.33.0 -- 2026-12-10

- feat(Types)!: add Map and Map.Ordered beside Map.Avl, the map renamed from Map.Sorted (#322)

## 0.32.0 -- 2026-12-10

- refactor(Types)!: write the methods of Functor, Monad and Sized by their notations, and give Product and Coproduct the class Bifunctor (#320)

## 0.31.0 -- 2026-12-09

- refactor(Types)!: replace Menge.Sorted with Menge.Ordered, the ordered set, and Menge, the set over a decidable equivalence (#318)

## 0.30.1 -- 2026-12-09

- feat(Types): add Tree.Canonical, the search tree whose shape its elements fix (#316)

## 0.30.0 -- 2026-12-09

- chore: remove the tool and model line from the pull request template (#307)
- feat(Typeclass): add Hash and Hasher, and read the types of the library into a hasher (#308)
- feat(Algebra)!: build every structure from one class per axiom, and add Absorptive, the homomorphisms, Semi.Field and Field (#309)
- feat!: write the connectives, Bool and the program brackets as backslash words, and name the Bool laws by their gates (#310)
- refactor!: write Bit with words and bytes and words with && || ^^, add the remaining gates, and name every gate law by its gate (#311)
- feat: write the tests of Comparable and Ordered as ==, =/=, <=>, \less_than and kin, \max and \min, and every operation by itself in parentheses (#312)
- refactor!: add Setoid and Setoid.Decidable under Comparable, and name each class field after the full name of its class (#313)
- style: write functions by their notations outside their own files (#314)

## 0.29.0 -- 2026-12-09

- refactor!: rename Bag to Multiset (#305)

## 0.28.0 -- 2026-12-09

- refactor!: rebuild Ordered on Comparable and order every type through its instance (#303)

## 0.27.0 -- 2026-12-08

- refactor!: write products and coproducts as A \Product B, a \product b, A \Coproduct B, a \coproduct _ and _ \coproduct b (#301)

## 0.26.0 -- 2026-12-08

- refactor!: write membership as a \in c and a \notin c, with no scope (#299)

## 0.25.1 -- 2026-12-08

- feat(Tactic): let ut supra and quod est absurdum close a goal by its own premises (#297)

## 0.25.0 -- 2026-12-08

- feat(Types)!: add the relations of Allen between intervals, with Extended for their ends and notations for Menge.Sorted (#295)

## 0.24.2 -- 2026-12-08

- feat(Core): add conj, disj, sej and abj, which close a goal of a junction (#293)

## 0.24.1 -- 2026-12-08

- feat(Language): reverse a linked list in place in Imp.Pointer, derived in separation logic (#291)

## 0.24.0 -- 2026-12-08

- feat(Kleene3)!: add all and any to both logics, with Kleene3.Logic as their one interface (#286)
- feat(Collection): add position lookups, Map.Sorted.union and Map.Sorted.restrict, with Tree.Avl.link and split (#287)
- feat(Language): add Imp.Pointer with a heap and separation logic, its frame rule and soundness (#288)
- refactor!: split the largest files into a file for each member, and gather the laws of every type in a module Law (#289)

## 0.23.0 -- 2026-12-07

- refactor!: make Kleene3 an interface with a strong and a weak logic, write the list of try in brackets, and let make run the whole check chain (#284)

## 0.22.0 -- 2026-12-07

- feat(Language): add Imp with a sound and complete Hoare logic, and notations for both languages (#282)

## 0.21.1 -- 2026-12-07

- feat(Language): add the lambda calculus with the Church-Rosser theorem, simple types and strong normalization (#280)

## 0.21.0 -- 2026-12-07

- feat: add the remainder of the division toward zero, and the law that joins quotient and remainder (#275)
- feat(tactic): add per reflexionem? and sed fusius, a goal left where it is refused and the law printed (#276)
- ci: count a moved file at both of its paths when deciding to build (#277)
- refactor!: write the rotations of every word once, and give every word the laws and instances of Byte (#278)

## 0.20.0 -- 2026-12-07

- refactor: state each repeated fact of a file once as a Local Lemma (#271)
- feat(List): prove that insert, merge and both sorts keep the count of every element (#272)
- refactor!: make the fixed-width integers as the floats are, through the number their bits are read as (#273)

## 0.19.7 -- 2026-12-06

- ci: add a last revision footer to each document and check it (#266)
- perf: prove Nat0.Prime by the fast test and close impossible cases of Utf8 early (#267)
- ci: skip the build by the files a pull request changes, and name the actions by commit (#268)
- test: guard each refusal of a tactic with the message it gives (#269)

## 0.19.6 -- 2026-12-06

- feat(tactic): add exue, the outermost constructor taken off an equation (#261)
- feat(tactic): add ut supra, the goal closed by an item of the context (#262)
- feat(tactic): add quod est absurdum, the goal closed by an impossible item of the context (#263)
- feat(tactic): add per reflexionem, a statement proved by computing the test that decides it (#264)

## 0.19.5 -- 2026-12-06

- feat(tactic): let quod idem est and ex quodlibet compute before they compare (#258)
- perf(tactic): search the laws of mutatis mutandis by head (#259)

## 0.19.4 -- 2026-12-06

- docs(tactic): add a page for each tactic (#255)
- fix(match): refuse a branch with more names than its constructor takes (#256)

## 0.19.3 -- 2026-12-06

- feat(tactic): add try, the first tactic of a list that closes the goal (#253)

## 0.19.2 -- 2026-12-05

- feat(calendar): add Time and Time.Unix, with a division that rounds down (#251)

## 0.19.1 -- 2026-12-05

- feat(tactic): add euclid, a derivation written as a chain of relations (#249)

## 0.19.0 -- 2026-12-05

- refactor(tactic)!: remove the as form of the rule tactics (#247)

## 0.18.5 -- 2026-12-05

- refactor: state each repeated proof once (#245)

## 0.18.4 -- 2026-12-05

- feat(map): add the pairs of a mapped sorted map (#243)

## 0.18.3 -- 2026-12-05

- feat(map): add the weighted sum of a convolution (#241)

## 0.18.2 -- 2026-12-05

- test: have rocqchk check every proof again and what the library assumes (#239)

## 0.18.1 -- 2026-12-05

- feat(tactic): add leibniz?, which finds the direction of a rewriting itself (#237)

## 0.18.0 -- 2026-12-05

- refactor(number)!: unify the identity laws and the shape of Odd across the number types (#234)
- feat(map)!: name the operations push.forward and convolve, and add four laws of annotated maps (#235)

## 0.17.2 -- 2026-12-05

- feat(map): add order laws for the sum of an annotated map (#232)

## 0.17.1 -- 2026-12-05

- docs: restructure the README and the guides (#230)

## 0.17.0 -- 2026-12-05

From this version on the library is **Principia** and its opam package is `rocq-principia`; the package `rocq-jw` ends at 0.16.2.

- refactor!: rename the library to Principia and the opam package to rocq-principia (#228)

## 0.16.2 -- 2026-12-04

- feat(ascii): write a decimal numeral as an Ascii.String (#226)

## 0.16.1 -- 2026-12-04

- feat(option): adjoin an identity to a semigroup with Option.adjoin (#224)

## 0.16.0 -- 2026-12-04

- feat(map)!: prove the congruence of accumulate, and ask only a Monoid of sum and pushforward laws (#222)

## 0.15.6 -- 2026-12-04

- feat(graph): add Graph.Directed with reachability, topological sort, distances and paths (#220)

## 0.15.5 -- 2026-12-04

- feat: add a Bool membership test with its reflection law to every collection that has Contains (#218)

## 0.15.4 -- 2026-12-04

- feat(float): add the IEEE 754 floating-point numbers F32 and F64 (#216)

## 0.15.3 -- 2026-12-04

- feat(menge): add Menge.Sorted.Equivalent, the equality of two sets by their elements (#214)

## 0.15.2 -- 2026-12-04

- feat(map): add Map.Sorted.Equivalent, the equality of two maps as mappings (#212)

## 0.15.1 -- 2026-12-04

- feat: order List and Product lexicographically by Ordered instances (#210)

## 0.15.0 -- 2026-12-04

- refactor!: state the Bin.Signed laws once on Integer through mutatis mutandis, and give Bin.Signed the key %b (#204)
- feat(collection): add Iterator and Iterable, intervals and ranges, and walk every listable collection through its list (#205)
- feat(rational): add Rational.Fast, a fraction in lowest terms on the binary numbers, with its arithmetic, laws through mutatis mutandis, and decimal literals (#206)
- refactor!: name the comparison of every collection compare, as the parameter of Ordered is (#207)
- docs: write every path comment as the full path from the outermost module of its file (#208)

## 0.14.0 -- 2026-12-03

- refactor!: state every law once on the unary numbers through mutatis mutandis, and compute on the fast numbers (#202)

## 0.13.0 -- 2026-12-03

- refactor!: name every Bool test of a type <Type>.test.x instead of is_x (#197)
- feat!: add Bag.Sorted over Map.Sorted.Annotated, one membership notation on Container, and increment for inc (#198)
- refactor!: name every operation in layers by what it is, its family and its siblings (#200)
- feat(lattice)!: add lattices over a preorder, with bounded, distributive and complete lattices and the Knaster-Tarski theorem (#199)
- refactor(container)!: take the collection's own type in Container and Sized, name each membership Contains, and give every collection both instances (#201)

## 0.12.1 -- 2026-12-03

- feat: add the leftist heap Tree.Heap, Stack and the queues, List.reverse.fast, and the Equivalence instance of Map.Annotated.Coincident (#196)

## 0.12.0 -- 2026-12-03

- feat!: add classical logic to the Axioms layer and rename the constructive dne to tnr (#192)
- refactor!: give every tactic its own file, name the layers Tactic and Core.Tactic, and let ipso and the modi take an equation flipped (#193)
- refactor!: write the magnitude of an integer as abs and remove the bar notation (#194)
- feat!: add List.Heterogeneous and List.Fixed with Tuple and Array under Coding.Structure, name the folds List.fold.left and List.fold.right, and annotate every path (#195)

## 0.11.0 -- 2026-12-03

- refactor!: spell out the constructors of Comparison and Bin and name the operations of Bin (#190)
- refactor!: move Bin and Bin0 into Nat and Nat0 as Nat.Fast and Nat0.Fast, and name SignedBin Bin.Signed (#191)

## 0.10.0 -- 2026-12-03

- refactor!: write length l in place of (|| l ||) (#185)
- refactor!: name the De Morgan laws De.Morgan and make the strings Ascii.String and Utf8.String (#186)
- refactor!: name the layer Tactic, name the algebra variants Monoid.Abelian, Group.Abelian and Ring.Semi, and add Magma and Ring.Semi.Idempotent (#187)
- refactor!: name the byte of a string literal Literal.Byte, move the general helpers of Json to Utf8 and List, and shorten decimal and hexadecimal to dec and hex (#188)
- refactor!: name the semigroup and the semiring Semi.Group and Semi.Ring, split Positive into Conical and Integral, and add Tropical.Semi.Ring (#189)

## 0.9.1 -- 2026-12-03

- feat: add Assignment, written [k := v], with the store and select of McCarthy (#183)
- docs: rewrite the comments in plain words (#184)

## 0.9.0 -- 2026-12-03

- refactor!: name the words by their width, take the byte order out of them and prove their laws once (#179)
- refactor!: read number literals into Literal.DEC and Literal.HEX in place of Numeral (#180)
- refactor!: name the class of containers Container in place of Membership (#181)
- refactor!: move the non-empty list into List.v as List.Plus, after the Kleene plus (#182)

## 0.8.1 -- 2026-12-03

- refactor: write the orders of one type as symbols and of two types by name (#178)

## 0.8.0 -- 2026-12-03

- refactor!: derive the general order laws of Ordered from the Relation layer (#173)
- refactor: define the less-or-equal of every ordered type as the reflexive closure of its order (#174)
- refactor!: name the non-strict order LessThanOrEqual (#175)
- refactor!: spell out the Bool tests of an ordered type (#176)
- refactor!: end the equality tests and the non-strict orders in to (#177)

## 0.7.1 -- 2026-12-03

- feat(relation): prove the order laws of the reflexive closure and of induced relations (#172)

## 0.7.0 -- 2026-12-02

### Changed

- The order class `Comparable` is `Ordered`, in `Types.Typeclass.Ordered`, with every law under it: `Ordered.eq`, `Ordered.comparison.*`, `Ordered.minimum.*`, and so on (#168).
- `Discernible test` is `Comparable A`, in `Types.Typeclass.Comparable`: a class on the type with the fields `Comparable.equal` and `Comparable.reflection`; `Comparable.equal a b` finds the instance from the type of `a` and `b`, and `Ordered_comparable` gives it to every ordered type (#168).

  | 0.6.0 | 0.7.0 |
  |---|---|
  | `Discernible.reflection`, `Discernible.equivalence.reflection` | `Comparable.reflection` |
  | `Discernible.equivalence.reflexivity`, `.refutation`, `.symmetry` | `Comparable.equality.reflexivity`, `.refutation`, `.symmetry` |
  | `Discernible.equivalent a b`, `<Type>.equivalent a b` | `Comparable.equal a b` |
  | `Discernible.discern a b`, `<Type>.discern a b` | `Bool.negate (Comparable.equal a b)` |
  | `<Type>.test`, `<Type>.test.reflection`, `<Type>.test.local.reflection` | `<Type>.equal`, `<Type>.equality.reflection`, `<Type>.equality.local.reflection` |

  A container's law, as `Option.equality.reflection`, takes the instance of its elements, `{C : Comparable A}`, where it took a tester and a `Discernible` proof of it; `Support.test`, `Support.indicator`, `Map.Annotated.normalize` and `Map.Annotated.coincides` take `{C : Comparable A}` too.
- Every instance is named `<Source>_<class>`: `Nat0.comparable` is `Nat0.Nat0_ordered`, `Option.discernible` is `Option.Option_comparable`, and the generic `strict_partial_order`, `strict_total_order`, `total_order`, `min_idempotent`, `max_idempotent` and `discernible` of `Ordered` are `Ordered_strict_partial_order`, ..., `Ordered_comparable` (#168).
- The four order classes are a family read under `Order`, in one file `Relation.Order` (#169):

  | 0.6.0 | 0.7.0 |
  |---|---|
  | `PartialOrder R` | `Order.Partial R` |
  | `TotalOrder R` | `Order.Total R` |
  | `StrictPartialOrder R` | `Order.Partial.Strict R` |
  | `StrictTotalOrder R` | `Order.Total.Strict R` |
  | `TotalOrder.partial_order`, `StrictTotalOrder.strict_partial_order` | `Order.Total.partial`, `Order.Total.Strict.partial` |
  | `Relation.Order.All` and the four files under `Relation/Order/` | `Relation.Order` |

- `WellFounded` is `WF`, in `Relation.WF`, with `WF.accessibility`, `WF.recursion`, `WF.recursion.unfolding` and `WF.induced` (#170).
- `Descent` is `Induction`, in `Relation.Induction`: `Descent.Step` is `Induction.Step`, and `Descent.Extensional` is `Induction.Step.Extensional` (#170).

### Removed

- `Discernible.discernment.complement`, `.reflection` and `.refutation`, `Bool.equivalent` and `Bool.discern`; `Comparable.equality.refutation` and `Comparable.reflection` state the same of `equal` (#168).

## 0.6.0 -- 2026-12-01

### Changed

- The layer `Data` is split into two layers, `Types` and `Coding`, and the modules that lay loose in it are grouped into folders (#165, #166). A dune file lists `JW.Types` and `JW.Coding` where it listed `JW.Data`. The paths of 0.5.2 become:

  | 0.5.2 | 0.6.0 |
  |---|---|
  | `Data.Base.*` | `Types.Base.*` |
  | `Data.Option`, `Data.Product`, `Data.Coproduct`, `Data.Result`, `Data.Sigma`, `Data.Assert` | `Types.Former.Option`, ... |
  | `Data.Comparable`, `Data.Discernible`, `Data.Functor`, `Data.Monad` | `Types.Typeclass.Comparable`, ... |
  | `Data.Collection.Membership`, `Data.Collection.Sized` | `Types.Typeclass.Membership`, `Types.Typeclass.Sized` |
  | `Data.Power`, `Data.Support` | `Types.Derived.Power`, `Types.Derived.Support` |
  | `Data.Number.*` | `Types.Number.*` |
  | `Data.Literal`, `Data.Number.Numeral` | `Types.Literal.Literal`, `Types.Literal.Numeral` |
  | `Data.Collection.*` | `Types.Collection.*` |
  | `Data.Machine.*`, `Data.Text.*`, `Data.Calendar.*` | `Coding.Machine.*`, `Coding.Text.*`, `Coding.Calendar.*` |
  | `Data.Json` | `Coding.Serialization.Json` |
  | `Data.All` | `Types.All`, or `Coding.All` for both layers |

  Each new folder has its umbrella (`Types.Former.All`, `Coding.Serialization.All`, ...); `Types.Collection.All` still exports `Membership` and `Sized`, and `Types.Number.All` still exports `Numeral`.
- The layer `Assumption` is `Axioms`: `JW.Assumption` and `Assumption.All` are `JW.Axioms` and `Axioms.All` (#166).
- `Core.Logic` is `Core.Deduction`, with every module under it (#166).
- `Bin.conversion.power` is `Bin.conversion.exponentiation`, and `Bin0.conversion.power` is `Bin0.conversion.exponentiation` (#164).

### Removed

- `subtraction.annihilation` (`x - x = 0`) of `Integer`, `Rational`, `SignedBin` and `Modular`, and so of `U8` to `I64`: it is `subtraction.specification` followed by `addition.right.inverse`, or by the right half of `addition.inverse` in the machine integers (#164).
- The modules `Nat.power` and `Nat0.power`, whose laws `Power` states for any operation, reached through `Power.n.specialization` and `Power.n0.specialization` (#164):

  | removed | instead |
  |---|---|
  | `Nat.power.identity`, `Nat0.power.exponent.absence` | computation |
  | `Nat.power.annihilation` | `Power.n.identity` |
  | `Nat.power.exponent.addition`, `Nat.power.exponent.multiplication` | `Power.n.exponent.addition`, `Power.n.exponent.multiplication` |
  | `Nat.power.distributivity.over.multiplication` | `Power.n.distributivity` |
  | `Nat0.power.exponent.addition`, `Nat0.power.exponent.multiplication` | `Power.n0.exponent.addition`, `Power.n0.exponent.multiplication` |
  | `Nat0.power.distributivity.over.multiplication` | `Power.n0.distributivity` |

- `Core.Class`: `Core.All` creates the hint database `typeclass_instances` itself (#166).

## 0.5.2 -- 2026-12-01

### Added

- `List.summation.catamorphism`, `List.summation.specialization.sum` and `List.summation.specialization.product`, which state `List.sum` and `List.product` as summations (#160).
- `Power.b.idempotence`, `Power.b0.idempotence` and `Power.b0.support`, the binary powers under an idempotent operation (#161).
- `Map.Annotated.normalize` and `Map.Annotated.coincides`, with `normalize.coincidence`, `normalize.support`, `normalize.canonicity`, `normalize.idempotence`, `normalize.membership`, `normalize.presence`, `normalize.absence` and `coincides.reflection` (#162).
- `List.sortedness.filtering`, `List.sortedness.uniqueness`, `Map.Sorted.insertion.iteration.absence` and `Map.Sorted.insertion.iteration.presence` (#162).

### Changed

- Fifteen proofs in `Rational.v` are shorter; no statement, name or instance changes (#159).

## 0.5.1 -- 2026-12-01

Tagged on `6cfd9c6`, whose `dune-project` still declares `0.4.4`.

### Added

- `Semiring.Positive`, a semiring with no zero sums and no zero divisors, with the fields `conicality` and `integrality`, and the instances `Nat0_positive_semiring`, `Bin0_positive_semiring` and `Bool_or_and_positive_semiring`, from `Nat0.addition.conicality`, `Nat0.multiplication.integrality`, `Bin0.addition.conicality`, `Bin0.multiplication.integrality`, `Bool.disjunction.conicality` and `Bool.conjunction.integrality` (#157).
- `Support`: `Support.test`, `Support.iverson`, `Support.indicator` and `Support.complement.indicator`, with `test.reflection`, `test.refutation`, `test.homomorphism`, `indicator.specification`, `indicator.idempotence` and `indicator.complementarity`; and `Power.n0.support` (#157).
- `Map.Annotated`, a map read as a function into a semiring: `annotation`, `Coincident`, `singleton`, `add`, `scale`, `map`, `sum`, `pushforward`, `convolution` and `accumulate`, each with its `specification` and `congruence`, and `sum.additivity`, `sum.homogeneity`, `sum.splitting`, `sum.invariance`, `sum.multiplicativity`, `sum.congruence`, `pushforward.composition` and `map.homomorphism` (#158).
- `List.summation`, with `folding`, `vanishing`, `additivity`, `homogeneity.left`, `homogeneity.right`, `extensionality`, `interchange`, `homomorphism`, `mapping`, `selection` and `rejection` (#158).

### Changed

- `Data.Collection.All` exports `Data.Support` (#158).

## 0.5.0 -- 2026-12-01

Tagged on `0e19ea4`, whose `dune-project` still declares `0.4.4`.

### Added

- `Power`, the power of an element under an operation: `Power.n`, `Power.n0`, `Power.b` and `Power.b0` with their counts in `Nat`, `Nat0`, `Bin` and `Bin0`, and `Power.square`; with `exponent.addition`, `exponent.multiplication`, `identity`, `distributivity`, `idempotence`, `replication`, `conversion` and `specialization` (#156).

### Changed

- The nine instances of `SignedBin.v` are named after `SignedBin` (#156): `Bin_magnitude_well_founded` is `SignedBin_magnitude_well_founded`, `Bin_comparable` is `SignedBin_comparable`, `Bin_add_monoid` is `SignedBin_add_monoid`, `Bin_add_commutative` is `SignedBin_add_commutative`, `Bin_add_group` is `SignedBin_add_group`, `Bin_add_abelian_group` is `SignedBin_add_abelian_group`, `Bin_mul_monoid` is `SignedBin_mul_monoid`, `Bin_mul_commutative` is `SignedBin_mul_commutative`, and `Bin_ring` is `SignedBin_ring`. The instances of `Bin.v` keep their names.

## 0.4.5 -- 2026-12-01

Tagged on `e4fb9e1`, whose `dune-project` still declares `0.4.4`.

### Added

- `Idempotent`, a class with the field `idempotence` (#155).
- The instances `min_idempotent` and `max_idempotent` for every type with a `Comparable` instance, and `Bool_and_idempotent`, `Bool_or_idempotent`, `Bit_and_idempotent`, `Bit_or_idempotent`, `Byte_and_idempotent`, `Byte_or_idempotent`, `Bin0_and_idempotent`, `Bin0_or_idempotent`, `Kleene3_and_idempotent` and `Kleene3_or_idempotent` (#155).
- `conjunction.idempotence` and `disjunction.idempotence` of `Bool`, `Bit` and `Byte` (#155).
- `Semiring.Homomorphism`, with the fields `additivity` and `multiplicativity` and the laws `identity` and `composition` (#155).
- `Bool_or_and_semiring`, `Bool` as a semiring of `||` and `&&`, with `Bool.conjunction.distributivity.over.disjunction` and `Bool.conjunction.annihilation` (#155).

### Changed

- `Data.Calendar.Gregorian.All` exports `Data.Comparable` (#154).

## 0.4.4 -- 2026-11-30

### Added

- `Nat0.fibonacci`, the Fibonacci numbers from `fibonacci 0 = 0` and `fibonacci 1 = 1`, computed in linear steps through `Nat0.fibonacci_pair` (#152).
- `Nat0.fibonacci.zero`, `Nat0.fibonacci.one`, `Nat0.fibonacci.recurrence`, `Nat0.fibonacci.monotonicity` and `Nat0.fibonacci.coprimality` (#152).
- `Nat0.fibonacci.addition`, `Nat0.fibonacci.divisibility` and `Nat0.fibonacci.distributivity.over.gcd` (#152).

## 0.4.3 -- 2026-11-30

### Added

- `Nat0.divides`, `Nat0.is_even`, `Nat0.is_odd` and `Nat0.coprime`, the tests of `Nat0.Divides`, `Nat0.Even`, `Nat0.Odd` and the new `Nat0.Coprime`, with `Nat0.divisibility.reflection`, `Nat0.parity.even.reflection`, `Nat0.parity.odd.reflection` and `Nat0.coprimality.reflection` (#149).
- `Nat0.divisibility.remainder` and `Nat0.parity.exclusion` (#149).
- The same tests for `Integer`, deciding on the magnitudes, with `Integer.Coprime`, `Integer.divisibility.magnitude`, `Integer.parity.even.magnitude`, `Integer.parity.odd.magnitude`, `Integer.parity.exclusion` and the four reflection laws (#149).
- `Nat0.Prime` and `Nat0.Composite`, with the tests `Nat0.is_prime` and `Nat0.is_composite` by trial division (`Nat0.trial`), and `Nat0.primality.reflection` and `Nat0.compositeness.reflection` (#150).
- `Nat0.divisibility.bound`, `Nat0.trial.specification`, `Nat0.primality.dichotomy`, `Nat0.primality.parity` and `Nat0.primality.coprimality` (#150).
- `Nat.order.discreteness` (#150).

## 0.4.2 -- 2026-11-30

### Added

- `Option.is_some` and `Option.is_none`, with `Option.classification.some.specification` and `Option.classification.none.specification` (#147).
- `List.convert.from.option`, with `List.conversion.option.membership` (#147).
