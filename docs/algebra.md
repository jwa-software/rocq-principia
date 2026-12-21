<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Algebra

`Principia.Algebra` holds the classes of algebra, such as `Monoid`, `Group` and `Ring`, and one type built on them, `Tropical.Semi.Ring`. Each class names the laws an operation obeys, so that a proof asks for a law by one name whatever the type.

- **A class is about an operation, not about a type.** `Monoid (\add) Nat0.Zero` and `Monoid (\mul) Nat.One` are two instances on the one type `Nat0`.
- **A class is a proposition, and its fields are its laws.** A field is written behind the name of its class and gives the law for the operation of the goal: `Monoid.identity x`, `Group.inverse x`.
- **A class gives the fields of the classes it holds.** With a `Group` in hand, `Monoid.identity` and `Associative.associativity` are found without being asked for.
- **The laws that follow from the fields stand in the file of the class**, in its module `Law`: those of `Monoid` in `theories/Algebra/Monoid.v`. `Search _ inside Monoid.Law.` lists them.
- **An instance is named after its type, its operation and its class**, and comes with the file of its type: `Nat0_add_monoid` with `Nat0`. `Print Instances Monoid.` lists the instances of a class.
- **The library declares an instance for an operation written by a word**: `\add`, `\mul`, `\min`, `\max`, `\and`, `\or`, etc., of which a type has one each. A function a type has by name, such as `Ascii.String.concat` or `Menge.union`, gets none: a type has many, its laws are public, and a file that wants the structure of one declares the instance from them, as the example below does. A function that exists to carry a structure from its arguments has its instances: `Option.adjoin op`, `Product.direct opA opB`, the operations of `Tropical.Semi.Ring`.

`From Principia Require Import Algebra.All` brings the classes. Each section below gives the problem a class answers, its fields, and what it does not give. The examples are written under the key of their number type, `%n0` for `Nat0` and `%z` for `Integer`.

---

## Using a class in a proof

At a concrete operation, the instance is found from the goal. A law stated over a class is proved once and holds at every instance:

```
From Principia Require Import Algebra.All.
From Principia Require Import Coding.All.

Definition zero_changes_nothing
  : \forall (n : \Nat0), (0 \add n = n \Conjunction n \add 0 = n)%n0
  := \fun (n : \Nat0) . Monoid.identity n.

Theorem neutrality
  : \forall {A : \Universe} {op : A -> A -> A} {e : A} {M : Monoid op e} (x : A),
      op e (op x e) = x.
Proof.
  intros A op e M x.
  match (Monoid.identity x) with | left right end.
  leibniz right in |- *.
  ipso left.
Qed.

Definition neutrality_of_addition
  : \forall (n : \Nat0), (0 \add (n \add 0) = n)%n0
  := \fun (n : \Nat0) . neutrality n.

#[export]
Instance Ascii_String_concat_monoid
  : Monoid Ascii.String.concat Ascii.String.empty :=
  {| Monoid.semi_group :=
      {| Semi.Group.associativity :=
        {| Associative.associativity := Ascii.String.Law.concatenation.associativity |} |}
   ; Monoid.identity := Ascii.String.Law.concatenation.identity |}.

Definition neutrality_of_strings
  : \forall (s : Ascii.String), ("" ++ (s ++ ""))%a = s
  := \fun (s : Ascii.String) . neutrality s.
```

`neutrality` names no type. `neutrality_of_addition` is that one proof at `Nat0_add_monoid`, which the library declares. `neutrality_of_strings` is the same proof at `Ascii_String_concat_monoid`, which this file declares from two laws of `Ascii.String`, since the join of strings is a function of that type by name. Each instance is found from the operation in the statement.

---

## Associative

- **The problem.** A sum of three numbers needs no parentheses: `(2 \add 3) \add 4` and `2 \add (3 \add 4)` are both `9`. A proof that regroups a sum, a product or a concatenation needs that fact, under one name for every operation. Not every operation allows it: `((8 \sub 4) \sub 2)%z` is `2`, and `(8 \sub (4 \sub 2))%z` is `6`.
- **The class.** `Associative op` has one field, `Associative.associativity x y z`: `op (op x y) z = op x (op y z)`.
- **What it does not say.** Anything else. It holds no other class.

---

## Semi.Group

- **The problem.** Most operations that regroup freely are studied together with nothing more than that: a semigroup is an operation with only associativity asked of it.
- **The class.** `Semi.Group op` holds `Magma op` and `Associative op`, and adds no field of its own. `Magma op` states no law: every operation is a magma, by the instance `Operation_magma`.
- **What it does not say.** That some value changes nothing. `Nat` starts at `1`, so no `Nat` added to `5` gives `5`, and an identity of `Ordered.min` would have to be at least every number. These two operations are semigroups and not monoids.

### Semi.Group.Homomorphism

`Semi.Group.Homomorphism op op' f` says that `f` carries one operation to another: its field `Semi.Group.Homomorphism.preservation x y` is `f (op x y) = op' (f x) (f y)`. Like `Commutative`, it names the operations only. `Semi.Group.Homomorphism.Law.identity` and `Law.composition` say that the identity function is one, and that two compose to one; every homomorphism below has the same two laws.

### The projections

- **The problem.** Joining two maps, or two values of an `Option`, must say which value stays when both sides have one: the left or the right. Written as a function each time, `\fun (v1 : \Integer) (v2 : \Integer) . v1`, the choice is read off a lambda.
- **The operations.** `a \left b` is `a` and `a \right b` is `b` (`Projection.left`, `Projection.right`, in `theories/Algebra/Projection.v`), and `(\left)`, `(\right)` are the projections by themselves: `Map.Avl.union (\left) h1 h2` keeps the value of `h1`.
- **A semigroup on every type.** Both are associative and idempotent (`Projection.Law.left.associativity`, `.idempotence`), so `Projection.Law.left.semi.group` and `Projection.Law.right.semi.group` give the left-zero and the right-zero semigroup of any type. They are no instances, since one that holds for every type would be taken for any semigroup whose operation is not given; a proof names the one it uses: `Option.Law.adjoining.associativity (S := Projection.Law.left.semi.group)`.

---

## Monoid

- **The problem.** An operation over a whole list needs an answer for the empty list: the sum of no numbers is `0`, the product of none is `1`, the join of no strings is `""`. Each of these values changes nothing where it is used: `0 \add 5` and `5 \add 0` are both `5`.
- **The class.** `Monoid op e` holds `Semi.Group op` and adds the field `Monoid.identity x`: `op e x = x \Conjunction op x e = x`, both sides in one conjunction.
- **An identity for every semigroup.** `Option_adjoin_monoid` makes a monoid of any semigroup: `Option.adjoin op` combines two `Some` values by `op`, and `None` leaves the other side as it is. `Option.adjoin (Ordered.min compare)` is thus a minimum that has a value, `None`, over no element at all.
- **What it does not say.** That the operands change places: `("ab" ++ "c")%a` is `"abc"` and `("c" ++ "ab")%a` is `"cab"`. Nor that an operation can be undone: no `Nat0` added to `3` gives `0`.

### Monoid.Homomorphism

`Monoid.Homomorphism op e op' e' f` holds `Semi.Group.Homomorphism op op' f` and adds `Monoid.Homomorphism.unitality`, `f e = e'`. A semigroup homomorphism between monoids need not keep the identity: the function that sends every `Nat0` to `0` keeps `*`, and sends `1` to `0`. The length of a list keeps both, from concatenation and the empty list to `+` and `0`: `List.Law.length.additivity.over.concatenation` states `\cardinality (l1 ++ l2) = \cardinality l1 \add \cardinality l2`, and the length of `[]` is `0`.

---

## Group

- **The problem.** To solve `x \add 3 = 5`, take `3` away on both sides. That needs a value that undoes `3`: `(\negate 3) \add 3` is `0`. `Nat0` has no such value, and `Integer` has one for every number.
- **The class.** `Group op e inv` holds `Monoid op e` and adds the field `Group.inverse x`: `op (inv x) x = e \Conjunction op x (inv x) = e`.
- **What it does not say.** That the operands change places; that is `Group.Abelian`. Nor anything of a second operation: `*` on `Integer` is a monoid, `Integer_mul_monoid`, and no group, since no `Integer` multiplied by `2` gives `1`.

### Group.Homomorphism

`Group.Homomorphism op e inv op' e' inv' f` holds `Monoid.Homomorphism op e op' e' f` and adds no field: between groups the inverses follow, as `Group.Homomorphism.Law.inversion`, `f (inv x) = inv' (f x)`.

---

## Commutative

- **The problem.** `2 \add 3` and `3 \add 2` are both `5`: the operands change places. Not every operation allows it: `(5 \sub 3)%z` is `2`, and `(3 \sub 5)%z` is `-2`.
- **The class.** `Commutative op` has one field, `Commutative.commutativity x y`: `op x y = op y x`.
- **What it does not say.** Anything else. It holds no other class, so it gives neither associativity nor an identity.

---

## Idempotent

- **The problem.** `\max 3 3` is `3`, and `true \or true` is `true`: an operand combined with itself comes back unchanged. `3 \add 3` is `6`, so not every operation allows it.
- **The class.** `Idempotent op` has one field, `Idempotent.idempotence x`: `op x x = x`.
- **What it does not say.** Anything else. It holds no other class: an idempotent monoid is a `Monoid op e` together with an `Idempotent op`, as a commutative one is a `Monoid op e` together with a `Commutative op`.

---

## Monoid.Abelian and Group.Abelian

- **The problem.** To reorder a sum of several numbers, a proof regroups and swaps, so it needs associativity and commutativity together. "Abelian" is the name for a monoid or a group whose operands change places.
- **The class.** `Monoid.Abelian op e` holds `Monoid op e` and `Commutative op`, and `Group.Abelian op e inv` holds `Group op e inv` and `Commutative op`. Neither adds a field: from the one instance a proof reads `Monoid.identity`, `Commutative.commutativity`, and `Group.inverse` for a group.
- **An instance is declared, not composed.** Instance search builds no `Monoid.Abelian` from a `Monoid` and a `Commutative`, so each one is declared by itself. A `Group.Abelian op e inv` does give a `Monoid.Abelian op e`, by the instance `Group_Abelian_abelian_monoid`.
- **What it does not say.** That a second operation exists; that is `Semi.Ring` and `Ring`.

---

## Cancellative

- **The problem.** From `3 \add y = 3 \add z`, a proof concludes `y = z`. That step is not free: `0 \mul 1` and `0 \mul 2` are both `0`, and `1` is not `2`.
- **The class.** `Cancellative op` has one field, `Cancellative.cancellativity x y z`: `(op x y = op x z -> y = z) \Conjunction (op x y = op z y -> x = z)`, an operand cancelled on the left and on the right.
- **Every group is cancellative**, by the instance `Group_cancellative`.
- **What it does not say.** That a value undoes another: `+` on `Nat0` cancels with no negative numbers.

---

## Distributive

- **The problem.** `2 \mul (3 \add 4)` and `2 \mul 3 \add 2 \mul 4` are both `14`: a product spreads over a sum. Not every pair of operations allows it: `2 \add (3 \mul 4)` is `14`, and `(2 \add 3) \mul (2 \add 4)` is `30`.
- **The class.** `Distributive mul add` has one field, `Distributive.distributivity x y z`: `mul x (add y z) = add (mul x y) (mul x z) \Conjunction mul (add y z) x = add (mul y x) (mul z x)`, from the left and from the right.
- **What it does not say.** Anything about either operation alone: `Nat0.add` distributes over `Ordered.min`, by the instance `Nat0_add_min_distributive`, though `min` has no identity in `Nat0`.

---

## Annihilative

- **The problem.** `0 \mul 5` is `0`, and so is `5 \mul 0`: a value that, on either side, gives back itself whatever the other operand. Not every operation has one: no `n` makes `n \add 5` equal `n`.
- **The class.** `Annihilative op zero` has one field, `Annihilative.annihilativity x`: `op zero x = zero \Conjunction op x zero = zero`, from the left and from the right.
- **One side only is not annihilativity.** A law that states one side keeps the name `left.annihilation` or `right.annihilation`, such as `Integer.Law.multiplication.left.annihilation`.
- **Not only arithmetic.** On `Extended A`, `\ninf` annihilates under `Ordered.min` and `\pinf` under `Ordered.max`, by the instances `Extended_min_annihilative` and `Extended_max_annihilative`.

---

## Absorptive

- **The problem.** `\min 3 (\max 3 5)` is `3`, and `\max 3 (\min 3 5)` is `3`: each of two operations, applied to a value and to the other operation's result with that value, gives the value back. `+` and `*` do not: `2 \mul (2 \add 5)` is `14`.
- **The class.** `Absorptive meet join` has one field, `Absorptive.absorptivity a b`: `meet a (join a b) = a \Conjunction join a (meet a b) = a`, each operation absorbing the other.
- **Not annihilativity.** `Annihilative` speaks of one value that swallows every operand of one operation; `Absorptive` of two operations that undo each other on a shared operand. A law of another kind that the library calls `absorption`, such as `Nat0.Law.modulo.sum.left.absorption`, keeps its name.
- **Where it comes from.** Every lattice over a partial order, by `Lattice_meet_join_absorptive` (see [Lattice](lattice.md)), so `Ordered.min` and `Ordered.max` of every ordered type; and `Kleene3.Strong.and` with `Kleene3.Strong.or`, by `Kleene3_strong_and_or_absorptive`.

---

## Additive and Multiplicative

- **The problem.** A function from one number system to another often keeps the arithmetic: the value of a binary `Nat0.Fast` as a `Nat0` turns a sum into a sum and `0` into `0`, and a product into a product and `1` into `1`.
- **The classes.** `Additive add zero add' zero' f` has one field, `Additive.additivity`: `(\forall x y, f (add x y) = add' (f x) (f y)) \Conjunction f zero = zero'`. `Multiplicative mul one mul' one' f` has `Multiplicative.multiplicativity`, the same for `mul` and `one`.
- **The same equation, another concept.** `Additive` states what `Monoid.Homomorphism` states, for an operation read as a sum; the two are separate classes, so that a proof says which it means.

---

## Semi.Ring

- **The problem.** Arithmetic has two operations that work together: `2 \mul (3 \add 4)` and `2 \mul 3 \add 2 \mul 4` are both `14`, and `0 \mul 5` is `0`. Neither fact is about `+` alone or about `*` alone.
- **The class.** `Semi.Ring add zero mul one` holds `Monoid.Abelian add zero`, `Monoid mul one`, `Distributive mul add` and `Annihilative mul zero`, and adds no field of its own.
- **One field, two operations.** `Monoid.identity` serves both the sum and the product: the goal decides whether it is `0 \add n = n` or `1 \mul n = n`.
- **What it does not say.** That a sum can be undone; that is `Ring`. Nor that the factors change places: `Nat0_mul_commutative` is an instance of its own.

### Semi.Ring.Conical

`Semi.Ring.Conical add zero mul one` holds a `Semi.Ring add zero mul one` and adds `Semi.Ring.Conical.conicality`, `add x y = zero -> x = zero \Conjunction y = zero`: a sum is `0` only when both terms are. No ring is conical unless it is trivial, since `add x (negate x)` is `zero` for every `x`.

### Semi.Ring.Integral

`Semi.Ring.Integral add zero mul one` holds a `Semi.Ring add zero mul one` and adds `Semi.Ring.Integral.integrality`, `mul x y = zero -> x = zero \Disjunction y = zero`: a product is `0` only when a factor is. It is a class apart from `Semi.Ring.Conical`, because either holds without the other: `Integer` with `+` and `*` is integral and not conical.

### Semi.Ring.Idempotent

`Semi.Ring.Idempotent add zero mul one` holds a `Semi.Ring add zero mul one` and an `Idempotent add`: `add x x = x`. `min` with `+`, `max` with `*`, and `\or` with `\and` are such semirings. No ring is one unless it is trivial: an inverse `y` of `x` under `add` gives `x = add x (add x y) = add x y = zero`.

### Semi.Ring.Homomorphism

`Semi.Ring.Homomorphism add zero mul one add' zero' mul' one' f` says that `f` carries one semiring's operations to another's. Like `Commutative`, it names the operations only, and it holds no `Semi.Ring` of either side.

- **It holds** `Additive add zero add' zero' f` and `Multiplicative mul one mul' one' f`, and adds no field of its own.
- **The library declares no instance of it**: a semiring homomorphism is stated where it is proved, as `Support.Law.testing.homomorphism`.

---

## Ring

- **The problem.** With negative numbers, every sum can be undone, and the two operations still work together: `Integer` adds, negates and multiplies.
- **The class.** `Ring add zero negate mul one` holds `Group.Abelian add zero negate`, `Monoid mul one` and `Distributive mul add`, and adds no field of its own.
- **Every ring is a semiring**, by the instance `Ring_semiring`, so the laws of `Semi.Ring` hold in every ring. That zero annihilates is not a field of `Ring`: it is proved, as `Ring.Law.annihilativity`, and `Annihilative mul zero` reaches every ring through `Ring_semiring`.
- **What it does not say.** That a product can be undone: no `Integer` is half of `1`. That the factors change places.

### Ring.Homomorphism

`Ring.Homomorphism add zero negate mul one add' zero' negate' mul' one' f` holds `Semi.Ring.Homomorphism add zero mul one add' zero' mul' one' f` and adds no field: between rings the negatives follow, as `Ring.Homomorphism.Law.negation`, `f (negate x) = negate' (f x)`.

---

## Semi.Field and Field

- **The problem.** In `Rational`, every value but `0` can be divided by: `(2/3) \mul (3/2)` is `1`. `Integer` cannot, since no `Integer` times `2` is `1`; and in the tropical semiring on `Integer`, where the product is `+`, every finite value has an inverse, `\negate a`.
- **The classes.** `Semi.Field add zero mul one inverse` holds `Semi.Ring add zero mul one` and `Commutative mul`, and adds `Semi.Field.inversion x`, `\neg (x = zero) -> mul x (inverse x) = one`, and `Semi.Field.nontriviality`, `\neg (zero = one)`. `Field add zero negate mul one inverse` is the same over a `Ring`. Every field is a semifield, by `Field_semifield`.
- **Why `inverse` is total.** `inverse : A -> A` is defined everywhere, and no law speaks of its value at `zero`. A partial inverse, `A -> Option A`, cannot be named here: `Option` is a type of the layer above, and the classes of algebra mention no type of their own. `Rational.inverse` keeps returning `None` at zero; `Rational.reciprocal` is it made total, sending `Rational.Zero` to itself, and that is the inverse of `Rational_field`.
- **The instances.** `Rational_field` and `Rational_Fast_field`; `Bool_or_and_semifield`, where `true` is its own inverse; and `Tropical_Semi_Ring_semifield`.
- **Integral.** `Semi.Field.Law.integrality` says that a product is `zero` only when a factor is, given a way to tell a value from `zero`. With `Comparable`, the instance `Semi_Field_integral` gives a `Semi.Ring.Integral` for every semifield, so `Rational` is integral by search.

---

## Tropical.Semi.Ring

- **The problem.** The shortest route through a graph adds the lengths along a path and keeps the smaller of two paths. `min` and `+` follow the laws of a semiring, with `min` as the sum and `+` as the product, except that the sum has no zero: no number is larger than every other.
- **The type.** `Tropical.Semi.Ring A` is `A` and one more value, `Tropical.Semi.Ring.Infinity`, beside `Tropical.Semi.Ring.Finite a`. It is a type, not a class, and it is built for any `A`.
- **The operations.** `Tropical.Semi.Ring.add min x y` is `min` on two finite values, and `Infinity` changes nothing: `add (\min) (Finite 3) (Finite 5)` is `Finite 3`. `Tropical.Semi.Ring.mul plus x y` is `plus` on two finite values, and `Infinity` when either is: `mul (\add) (Finite 3) (Finite 5)` is `Finite 8`.
- **When it is a semiring.** The instance `Tropical_Semi_Ring_semiring` gives `Semi.Ring (add min) Infinity (mul plus) (Finite zero)` from a `Semi.Group min`, a `Commutative min`, a `Monoid.Abelian plus zero` and a `Distributive plus min`. The idempotent, the conical and the integral semiring come the same way, as `Tropical_Semi_Ring_idempotent_semiring`, etc. A type gives `Distributive plus min`, as `Nat0` and `Integer` do, and its tropical semirings are found.
- **When it is a semifield.** Where `plus` is also a `Group plus zero negate`, as `+` on `Integer` is, `Tropical_Semi_Ring_semifield` gives a `Semi.Field` whose inverse, `Tropical.Semi.Ring.inverse negate`, negates a finite value and sends `Infinity` to itself.
- **In a file.** Inside `Module Tropical`, the name `Semi.Ring` is `Tropical.Semi.Ring`, so the instances are declared after it. A file that writes `Import Tropical` loses the short name of the class the same way.

---

## Power

**`x` combined with itself `n` times.** It lives in `Types.Derived.Power`, not in `Algebra`, since its count is a number and `Algebra` sees no numbers.

| Operation | Counts with | Needs |
|:---|:---|:---|
| `Power.nat0 op e n x` | A `Nat0`; it is `e` at `0` | A `Monoid` |
| `Power.nat0.fast op e n x` | A `Nat0.Fast`; it squares once per bit | A `Monoid` |
| `Power.nat op n x` | A `Nat`, from one | A `Semi.Group` |
| `Power.nat.fast op n x` | A `Nat.Fast`, from one | A `Semi.Group` |

`Power.nat0 (\add) 0 3 4` is `12`. The laws stand under each operation, in `theories/Types/Derived/Power.v`.

---

## Support

**Whether a value of a semiring is `zero`.** It lives in `Types.Derived.Support`, not in `Algebra`, since the answer is a `Bool`. The constants are arguments, and the test of equality comes from a `Comparable` instance.

| Operation | Gives |
|:---|:---|
| `Support.test zero x` | `true` when `x` is not `zero` |
| `Support.iverson zero one b` | `one` for `true` and `zero` for `false` |
| `Support.indicator zero one x` | `one` where `x` is not `zero`, and `zero` where it is: `Support.indicator 0 1 7` is `1` |
| `Support.complement.indicator zero one x` | The other way round |

The laws stand in `theories/Types/Derived/Support.v`. A map whose values lie in a semiring is read through `Map.Avl.Annotated`, in [Collections](collections.md).

---

*Last revision: 2026-12-21*
