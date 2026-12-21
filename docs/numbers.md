<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Numbers

The number types stand in `theories/Types/Number/`, and `From Principia Require Import Types.All` brings them. Each is written under a key of its own:

| Type | Values | Key |
|:---|:---|:---|
| `Nat` | From 1 | `%n` |
| `Nat0` | From 0 | `%n0` |
| `Integer` | Every integer | `%z` |
| `Rational` | Every fraction | `%q` |
| `Nat.Fast` | From 1, in binary | `%nat_fast` |
| `Nat0.Fast` | From 0, in binary | `%nat0_fast` |
| `Bin.Signed` | Every integer, in binary | `%b` |
| `Rational.Fast` | Every fraction, on the binary numbers | `%q_fast` |

- **The problem.** A number that counts by one constructor per unit is easy to prove about and slow to compute with: a million takes a million constructors. A number written in bits computes at once and is hard to prove about. One type cannot do both well.
- **Two families.** `Nat`, `Nat0`, `Integer` and `Rational` are unary and carry the laws. The binary types compute, and a statement about one of them is moved into its unary counterpart, where the laws are, by the tactic `mutatis mutandis`: see [The tactic language](tactic.md).
- **The laws of a type stand in its file**, in its module `Law`, under the noun of each operation: `Nat0.Law.addition.commutativity` in `theories/Types/Number/Nat0.v`. `Search _ inside Nat0.Law.addition.` lists the laws of one operation.

```
From Principia Require Import Types.All.

Compute (2 \add 3)%n0.                      (* 5%n0 *)
Compute 0x1F%n0.                            (* 31%n0 *)
Compute (3 \sub 5)%z.                       (* -2 *)
Compute (2 \pow 10)%n0.                     (* 1024%n0 *)
Compute (3 \sub 5)%n0.                      (* None *)
Compute (-3)%z \into Option \Nat0.          (* None *)
Compute Nat0.test.prime 13.                 (* true *)
Compute (1011 \add 1)%nat0_fast.            (* 1100%nat0_fast *)
Compute (0.5 \add 0.25)%q_fast.             (* 0.75%q_fast *)
```

---

## Writing a number

- **The unary types are written in decimal or hexadecimal**: `3%n`, `0x1F%n0`, `(-5)%z`. `0%n` is refused, since `Nat` has no zero.
- **The key can go where the type is expected**: `Nat0.test.prime 13`.
- **A numeral with no key is an `Integer`** under `Types.All`: `2 \add 3` is the `Integer` 5.
- **A large unary literal is not built at once.** These types spend one constructor per unit, so a `Nat0` or `Integer` literal of 5000 or more stays a call to its reading function until something computes it.
- **A goal prints an operation by its symbol**, whatever the type: `m + n`.

---

## Arithmetic

- **Every type shares the symbols**: `+`, `-`, `*`, `/.`, `%.`, `^` and the prefix `- x` stand for the classes `Add`, `Sub`, `Mul`, `Div`, `Modulo`, `Pow` and `Negate`, and the types of the operands choose the operation: `m + n` adds two `Nat0`s when `m` and `n` are `Nat0`s, two `Integer`s when they are `Integer`s. The key only types the numerals: `(2 + 3)%n0`, `(p /. q)%n0`, `(x * y)%q`.
- **Every operand needs a known type.** An operand of another type is not converted by itself: `m \add p` with `m : Nat0` and `p : Nat` is refused, and `m \add (p : \Nat0)` converts `p` first. `\fun m n . m \add n`, whose operands have no type, is refused too.
- **The source of the library writes each operation by its word**, `m \add n`, `m \sub n`, `m \mul n`, `m \div n`, `m \modulo n`, `m \pow n`, `\negate x`, which reads as the symbol and prints as it: see [Notation](notation.md).
- **Subtraction answers in the type where it is total**, on `Integer`, `Rational` and `Bin.Signed`: `(3 \sub 5)%z` is `-2`. A chain is written grouped, `((1 \sub 2) \sub 3)%z`.
- **On the natural numbers it answers an `Option`**, since there may be no answer: `(3 \sub 5)%n0` is `None`, and `(5 \sub 3)%n0` is `Some 2`. The subtraction that stops at zero is written by name: `Nat0.sub.saturating 3 5` is `0`.
- **`m \pow n` is the power** on the types of natural numbers: `(2 \pow 10)%n0` is `1024`.
- **`\increment n` and `\decrement n` are one more and one less**, whatever the type of natural numbers. `\decrement` answers an `Option`, since nothing stands below the least value: `\decrement 5%n0` is `Some 4`, and `\decrement 0%n0` and `\decrement 1%n` are `None`. The decrement that stops there is written by name: `Nat0.decrement.saturating 0%n0` is `0`.
- **`/.` and `%.` are the quotient and the remainder.** They carry a dot because `x % y` is the syntax of a key.
- **On the numbers with a sign, `\div` rounds toward zero, and `\modulo` takes the sign of the dividend**: `((-7) \div 3%n)%z` is `-2` and `((-7) \modulo 3%n)%z` is `-1`. The division that rounds down is written by name, and its remainder is never negative: `Integer.divide.floored (-7)%z 3%n` is `-3` and `Integer.modulo.floored (-7)%z 3%n` is `2`. `Bin.Signed` has the same operations under the same names.

---

## Conversions

A value of one type becomes a value of another by `x \into B`, the class `Into` of `Types/Typeclass/Into.v`. A conversion that follows a convention the two types do not show -- a numeral, a base, a wrap-around -- is a function of the type instead: `<Type>.represent.x` writes a value of the type as `x`, and `<Type>.interpret.x` reads it back. The same holds of every type of the library that converts, not only the numbers.

- **Upward, always written.** `n \into \Nat0` makes a `Nat0` of a `Nat`, and so on up to `Integer` and `Rational`; `p \into \Nat0.Fast` and `p \into Bin.Signed` do the same for a `Nat.Fast`. The library declares no coercion, so no conversion happens unwritten.
- **Downward, into an `Option`**, since there may be no answer: `(-3)%z \into Option \Nat0` is `None`. The laws of such a conversion stand under `narrowing`. See [Option](option.md) for how to take the value out.

---

## Propositions and their tests

A property of a number is stated as a proposition and decided by a `Bool` test of the same word. The test computes, so it can drive a `match`, and a law named `reflection` states that its answer is the proposition:

| Proposition | Test | Example |
|:---|:---|:---|
| `Nat0.Proposition.Divides d n` | `Nat0.divides d n` | `Nat0.divides 3 12` is `true` |
| `Nat0.Proposition.Even n` | `Nat0.test.even n` | `Nat0.test.even 7` is `false` |
| `Nat0.Proposition.Prime p` | `Nat0.test.prime p` | `Nat0.test.prime 13` is `true` |

- **Others follow the same pattern**: `Odd`, `Coprime`, `Composite`, etc., on `Nat0` and, where they make sense, on `Integer`.
- **`Nat0.gcd` and `Nat0.lcm`** are the greatest common divisor and the least common multiple: `Nat0.gcd 12 18` is `6`, and `Nat0.lcm 4 6` is `12`. Divisibility with these two is a lattice: see [Lattice](lattice.md).
- **`Nat0.fibonacci n`** is the Fibonacci number `n`: `Nat0.fibonacci 10` is `55`.
- **The unary tests are slow on large numbers.** `Nat0.test.prime` divides by trial, one constructor at a time; a large number is tested on `Nat0.Fast`.

---

## Binary numbers

- **They compute.** Their arithmetic works bit by bit, so a power or a quotient of numbers of many digits reduces in the kernel at once.
- **They are written in binary digits**: `1011%nat_fast`, `1011%nat0_fast` and `1011%b` are eleven, and `(-1011)%b` is minus eleven. A closed value prints the same way.
- **`Nat.Fast` and `Nat0.Fast` also read decimal digits**, under a key of their own: `2024%nat_fast_decimal` is the same term as `11111101000%nat_fast`.
- **Division takes a `Nat.Fast` divisor, which is never zero**: `(1011 \div 11%nat_fast)%nat0_fast` is three, `11%nat0_fast`.
- **Their operations go past those of the unary types**: the bitwise `\and`, `\or` and `\xor`, the shifts, the square root `Nat0.Fast.root.square`, etc. `Nat0.Fast.Law.bitwise.and.remainder` joins `\and` to the remainder: when `m \add 1` is `2 \pow k`, `n \and m` is `n \modulo 2 \pow k`, so keeping the low bits takes the place of a division. It is proved once on `Nat0`, as `Nat0.Law.bitwise.and.remainder`, and moved by `mutatis mutandis`. `Nat0.Fast.Law.bitwise.and.folding` does the like for a Mersenne number: when `d \add 1` is `2 \pow k`, `n \modulo d` is `((n \and d) \add shift.right n k) \modulo d`, a remainder of a number about `k` bits shorter.
- **Their laws are those of the unary types.** `x \into \Nat0` converts a value, and a law per operation says what the operation becomes in `Nat0`, such as `Nat0.Fast.Law.conversion.addition`. The tactic `mutatis mutandis` uses those laws to move a whole statement.

---

## Rational.Fast

- **A fraction on the binary numbers, always in lowest terms.** `Rational.Fast.make n d` takes a `Bin.Signed` numerator and a `Nat.Fast` denominator, never zero by its type, and divides both by their greatest common divisor. Two fractions of one value are therefore one term.
- **It is written in decimal digits**: `1.5%q_fast`, `(-0.25)%q_fast`, `15e-1%q_fast`. A closed value whose denominator has no prime factor but 2 and 5 prints back as a decimal: `(0.5 \add 0.25)%q_fast` prints as `0.75%q_fast`.
- **Its arithmetic and order are those of `Rational`**, written `-`, `+`, `*`, and `<` and `<=` under `%q_fast`, and its laws are `Rational`'s, through `mutatis mutandis`.
- **Both are fields.** `Rational.inverse` and `Rational.Fast.inverse` return `None` at zero; `Rational.reciprocal` and `Rational.Fast.reciprocal` send zero to zero, and are the inverses of `Rational_field` and `Rational_Fast_field`. See [Algebra](algebra.md).

---

*Last revision: 2026-12-21*
