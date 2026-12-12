<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Hash

A hash gives each value a code: a short value, such as a number, from which equal values never differ. Two classes share the work. `Hash A` says how a value of `A` is read, bit by bit; `Hasher S Code` reads the bits and gives the code. They stand in `theories/Types/Typeclass/Hash.v` and `theories/Types/Typeclass/Hasher.v`, and `From Principia Require Import Types.All` brings them.

- **The problem.** A collection that finds a value by comparing it with the values it holds needs an order to search in fewer than all of them. A type that can only tell its values apart has no order to search by. A code for each value gives one: the values with one code are few, and the codes are ordered.
- **Why two classes.** A type knows its own parts; it does not know how they are to be mixed into a code, and should not have to, since the same value may be wanted by a polynomial modulo 2^64 and by a cryptographic digest. So each type says once how its parts are read, and the reader of the code chooses the hasher.

---

## The classes

- **`Hasher S Code`** is a machine over a state of type `S`: `Hasher.initial`, the state it starts from; `Hasher.absorb b s`, the state after reading the bit `b`, written as a `Bool`; and `Hasher.squeeze s`, the code of a state. Each hasher has a state type of its own, and its instance is found by that type.
- **`Hash A`** has one field, `Hash.absorb a s`: the state after reading the bits of `a`, for any hasher.
- **`Hash.digest S a`** is the code the hasher of state `S` gives `a`: the bits of `a` read from `Hasher.initial`, then squeezed.

```
From Principia Require Import Types.All.

Compute Hash.digest Hasher.Polynomial true.                    (* 1000004 *)
Compute Hash.digest Hasher.Polynomial (1%n0 :: 2%n0 :: [])%list.
```

---

## How each type is read

Each type reads itself by `X.hash.absorb`, and its instance of `Hash` refers to it. The bits of a value never begin those of another value of its type, so that a pair or a list of them is read without ambiguity.

| Type | Its bits | Where |
|:---|:---|:---|
| `Bool` | the bit itself | `Hash.v` |
| `Unit` | none | `Unit.v` |
| `Void` | none: there is no value | `Void.v` |
| `Comparison` | `00`, `01` or `10` | `Comparison.v` |
| `Nat` | a `1` for each `Successor`, then a `0` | `Nat.v` |
| `Nat0` | `0` for zero; `1`, then the `Nat` | `Nat0.v` |
| `Nat.Fast` | each digit below the leading one after a `1`, then a `0` | `Nat/Fast.v` |
| `Nat0.Fast` | `0` for zero; `1`, then the `Nat.Fast` | `Nat0/Fast.v` |
| `Integer` | `0` for zero; `10` or `11` for the sign, then the `Nat` | `Integer.v` |
| `Product` | the first component, then the second | `Product.v` |
| `Option` | `0` for `None`; `1`, then the value | `Option.v` |
| `Coproduct`, `Result` | a bit for the side, then the value | `Coproduct.v`, `Result.v` |
| `List` | each element after a `1`, then a `0` | `List.v` |
| `Kleene3` | `00`, `01` or `10` | `Kleene3.v` |
| `Interval.Allen` | its place among the constructors, as a `Nat0` | `Interval/Allen.v` |
| `Extended` | `00` for `\ninf`, `10` for `\pinf`; `01`, then the value | `Extended.v` |
| `Assignment` | the key, then the value | `Assignment.v` |
| `Literal.DEC.Unsigned`, `Literal.HEX.Unsigned` | each digit as a `1` and four bits, then a `0` | `Literal/DEC.v`, `Literal/HEX.v` |
| `Literal.DEC.Signed`, `Literal.HEX.Signed` | a bit for the sign, then the digits | `Literal/DEC.v`, `Literal/HEX.v` |
| `Literal.DEC.Fractional`, `Literal.HEX.Fractional` | a bit for the form, then its parts | `Literal/DEC.v`, `Literal/HEX.v` |
| `Literal.Unsigned`, `Literal.Signed`, `Literal.Fractional` | a bit for the base, then the literal | `Literal/Literal.v` |
| `Literal.Byte` | its two hexadecimal digits | `Literal/Literal.v` |
| `Bin.Signed` | `0` for zero; `10` or `11` for the sign, then the `Nat.Fast` | `Binary/Bin.v` |
| `Rational`, `Rational.Fast` | the numerator, then the denominator | `Rational.v`, `Rational/Fast.v` |
| `List.Plus` | as `List` reads the same elements | `List/Plus.v` |
| `List.Fixed` | as `List` reads its elements | `List/Fixed.v` |
| `Tree.Binary` | `0` for a leaf; `1`, then the left subtree, the element and the right subtree | `Tree.v` |
| `Tree.Avl` | as `Tree.Binary`, each node followed by its height | `Tree/Avl.v` |
| `Bit`, `Endian` | one bit | `Machine/Bit.v`, `Machine/Endian.v` |
| `Byte` | its eight bits, the most significant first | `Machine/Byte.v` |
| `Word.W16` to `Word.W128` | its bytes, the most significant first | `Machine/Word/` |
| `U8` to `U64`, `I8` to `I64` | the bits of its word | `Machine/Unsigned/`, `Machine/Signed/` |
| `F32`, `F64` | its bits, as the `U32` or `U64` that holds them | `Machine/Float/IEEE754/` |
| `Month`, `Weekday` | its place, as a `Nat.Fast` | `Calendar/Month.v`, `Calendar/Weekday.v` |
| `Time`, `Time.Unix` | its nanoseconds, as a `Nat0.Fast` or a `Bin.Signed` | `Calendar/Time.v` |
| `Date` | the year, the month, then the day | `Calendar/Gregorian/Date.v` |
| `IsoWeekDate` | the `Date` it stands for | `Calendar/Gregorian/IsoWeekDate.v` |
| `Ascii`, `Utf8` | its code, as a `U8` or a `U32` | `Text/Ascii.v`, `Text/Utf8.v` |
| `Ascii.String`, `Utf8.String` | the list of its characters | `Text/Ascii.v`, `Text/Utf8.v` |
| `Json` | three bits for the constructor, then its contents; an array as a list of values, an object as a list of pairs | `Serialization/Json.v` |

A type whose values all have the same number of bits, such as `Byte` or `U32`, needs no bit to say where a value ends, so it is read without one. Read alone by `Hasher.Polynomial.Octet`, each of its bytes is then one step of Horner's rule.

`Bool` is read in `Hash.v`, beside the class, as `Bool_comparable` stands in `Comparable.v`: `Hasher.v` reads bits, so it comes after `Bool`.

---

## The polynomial hasher

`Hasher.Polynomial`, in `theories/Types/Typeclass/Hasher/Polynomial.v`, reads the bits as the coefficients of a polynomial, the first the highest, and evaluates it at `Hasher.Polynomial.radix`, 1000003, a prime, modulo `Hasher.Polynomial.modulus`, 2^64. Its state is `Hasher.Polynomial.introduction h`, the value so far.

- **`Hasher.Polynomial.hasher.initial`** is `1`, the leading coefficient, so that bits `0` read first still count.
- **`Hasher.Polynomial.hasher.absorb b`** is one step of Horner's rule: `h \mul 1000003 \add b`, modulo 2^64. The remainder is taken as `\and Hasher.Polynomial.Power.mersenne`, which keeps the 64 low bits, in place of a division; `Nat0.Fast.Law.bitwise.and.remainder` proves the two equal.
- **`Hasher.Polynomial.hasher.squeeze`** gives `h` modulo 2^64.

The hashers are built by the functor `Hasher.Polynomial.Model` from a `Hasher.Polynomial.Ring`: a `radix`, a `modulus`, and a `reduce` that gives the remainder modulo `modulus` by a way of its own, with the law `Ring.Law.reduction.specification` saying so. `Hasher.Polynomial` is `Model` over `Hasher.Polynomial.Power`, the numbers modulo 2^64; its laws are proved once in `Model`, for every ring.

A type that implements `Hash` keeps its reading under `X.hash`, and a type that implements `Hasher` keeps its three operations under `X.hasher`, since `absorb` alone would not say which of the two it belongs to.

---

## The octet hasher

`Hasher.Polynomial.Octet`, in `theories/Types/Typeclass/Hasher/Polynomial/Octet.v`, is built by its own functor, `Hasher.Polynomial.Octet.Model`, over the same `Ring`. It takes the coefficients eight bits at a time: one step of Horner's rule for each octet in place of one for each bit, with the same `radix` and `modulus`. It gives other codes than `Hasher.Polynomial`, and computes them several times faster.

- **Its state**, `Hasher.Polynomial.Octet.introduction h buffer`, holds the value so far and the bits read since the last octet, after a leading `1` that tells how many there are.
- **`Hasher.Polynomial.Octet.hasher.absorb b`** puts `b` after those bits; when they make an octet, the octet is one step of Horner's rule and the bits start again from `1`.
- **`Hasher.Polynomial.Octet.hasher.squeeze`** takes the bits short of an octet, with their leading `1`, as one more coefficient.

```
Compute Hash.digest Hasher.Polynomial.Octet true.    (* 1000006 *)
```

---

## The Mersenne hasher

`Hasher.Polynomial.Mersenne` is `Model` over `Hasher.Polynomial.Prime`, the numbers modulo the Mersenne prime 2^61 - 1, with the same `radix`; `Hasher.Polynomial.Mersenne.Octet` is its octet hasher. Modulo 2^64 the low bits of a code depend only on the low bits read; modulo a prime every bit of a code depends on every bit read, so the codes spread evenly in their low bits too, at 61 bits each.

- **`Hasher.Polynomial.Prime.reduce n`** folds the bits of `n` above the lowest 61 onto them, `(n \and (2^61 - 1)) \add (n >> 61)`, and takes the remainder of that shorter number. `Nat0.Fast.Law.bitwise.and.folding` proves the remainder the same: since 2^61 is one more than the modulus, the high bits count once each.
- **It is several times slower than `Hasher.Polynomial`**, which takes its remainder by `\and` alone; the folding leaves a division, though a shorter one.

---

## The laws

- **`Hash.Law.digest.congruence`**: equal values have equal codes, `a = b -> Hash.digest S a = Hash.digest S b`, whatever the hasher.
- **`Hash.Law.digest.separation`**: values with different codes are different. A search may pass over every value whose code is not the one sought.
- **`Hasher.Polynomial.Law.absorbing.specification`**: reading the bit `b` from `introduction h` gives `introduction ((h \mul radix \add digit b) \modulo modulus)`, where `Hasher.Polynomial.digit b` is `0` or `1`.
- **`Hasher.Polynomial.Law.squeezing.boundedness`**: every code of the polynomial hasher is below 2^64. It follows from `Nat0.Fast.Law.division.remainder.boundedness`, a remainder below its divisor.
- **`Hasher.Polynomial.Octet.Law.absorbing.completion`** and **`accumulation`**: a bit that completes an octet makes one step of Horner's rule, written with remainders, and any other bit is only kept. **`Hasher.Polynomial.Octet.Law.squeezing.boundedness`**: every code of the octet hasher is below 2^64.
- **The same laws hold of `Hasher.Polynomial.Mersenne`** and its octet hasher, with 2^61 - 1 for 2^64, from **`Hasher.Polynomial.Prime.Law.reduction.specification`**: `Prime.reduce n` is `n \modulo (2^61 - 1)`.

---

*Last revision: 2026-12-12*
