<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Machine units

A machine stores a value in a fixed number of bits. `theories/Coding/Machine/` holds those units, and `From Principia Require Import Coding.All` brings them:

| Types | What they are | Written as |
|:---|:---|:---|
| `Bit` | One binary digit | `0%bit`, `1%bit` |
| `Byte` | Eight bits | Hexadecimal: `0xFF%byte` |
| `Word.W8` to `Word.W128` | Bits, named by their width | Hexadecimal: `0x1234%w16` |
| `U8` to `U64` | A word read as a number from 0 up | `200%u8`, `0xFF%u8` |
| `I8` to `I64` | A word read in two's complement | `(-100)%i8` |
| `F32`, `F64` | The floating-point numbers of IEEE 754 | Read from their bits |

- **The problem.** A number in a proof has no largest value, and a number in a machine does: `200 + 100` does not fit in a byte. A statement about a program has to say what happens at that edge.
- **Bits or number.** A `Byte` and a word are bits and have no arithmetic. A fixed-width integer is the same bits read as a number, and its arithmetic wraps.
- **A literal too wide for its type is refused** when the file is compiled.
- **The laws of a type stand under its name**, in its module `Law`, under the noun of each operation: `U8.Law.addition.associativity`. `Search _ inside U8.Law.addition.` lists the laws of one operation. The laws are proved once for every width, in `theories/Coding/Machine/Unsigned.v`, `Signed.v` and `Word.v`, and each width states them with its own names.

```
From Principia Require Import Coding.All.

Compute (200 + 100)%u8.                          (* 44%u8 *)
Compute (3 - 5)%u8.                              (* 254%u8 *)
Compute (127 + 1)%i8.                            (* (-128)%i8 *)
Compute (200 /. 7)%u8.                           (* Some 28%u8 *)
Compute (200 /. 0)%u8.                           (* None *)
Compute U8.add.with'.carry 0%bit 200%u8 100%u8.  (* 1%bit \product 44%u8 *)
Compute (0x00FF \and 0x0F0F)%w16.                 (* 0x000f%w16 *)
Compute Word.W16.convert.into.bytes Endian.Little 0x1234%w16.
                                                 (* (0x34%byte :: 0x12%byte :: [])%list *)
```

---

## Bits, bytes and words

- **A bit is a datum, not a truth value.** `Bit` and `Bool` are two types, crossed by `Bit.convert.from.bool` and `Bit.convert.into.bool`.
- **A bit is written with words**, as `Bool` is: `\and` is its and as every type's, and `\bnot`, `\bor`, `\bxor`, `\bnand`, `\bnor`, `\bxnor`, `\bimplies` and `\bnimplies` stand for `Bit.bnot`, `Bit.bor` and the rest, in every file, and `(\bor)` is `Bit.bor` by itself, as `(\bnot)` is `Bit.bnot`. The `b` keeps them apart from the words of `Bool`. Their laws are under the gate names, `Bit.Law.and.commutativity`.
- **Bytes and words are written with symbols**, in their own scopes: `~.` for `not`, and `||` and `^^` for `or` and `xor`, as for a collection of bits, while their `and` is `\and`, as every type's; `~.` keeps its dot, since `~` is the negation of propositions. They group as in C. `nand`, `nor`, `xnor`, `implies` and `nimplies` are functions, `Byte.nand` and `Word.W16.nand`, with no symbol. The laws are under the gate names, `Byte.Law.and.commutativity`, `Word.W16.Law.nand.specification`.
- **A word is its bytes, the most significant first**: `0x1234%w16` is `Word.W16.introduction 0x12 0x34`. A decimal literal is refused, since a word is bits and not a number. `Word.W8` is the word of one byte: its values are those of `Byte`.
- **A shift moves the bits and fills with zeros**: `Word.W16.shift.left` and `Word.W16.shift.right`. `Word.W16.shift.right.signed` fills with copies of the highest bit, which `Word.W16.bit.highest` gives.
- **A word can be read as a number.** `Word.W16.convert.into.nat0.fast` reads the bits in base two and `Word.W16.convert.from.nat0.fast` writes the lowest bits of a number. The laws under `Word.W16.conversion.nat0.fast` state the shifts against that number.
- **A byte order belongs to memory, not to a word.** `Word.W16.convert.into.bytes e` lays a word out as a list of bytes in the order `e`, `Endian.Little` or `Endian.Big`, and `convert.from.bytes e` reads such a list back, or answers `None` when its length is wrong.
- **An architecture's names are aliases.** How wide a "word" is depends on the architecture, so `Word.ARM`, `Word.X86`, etc., give each width the name that architecture uses: `Word.X86.D`, the doubleword, is `Word.W32`.
- **What they do not have.** Arithmetic. Adding and multiplying the numbers that words are read as is what the fixed-width integers do.

---

## Fixed-width integers

What this section says of `U8` holds of every unsigned width, and what it says of `I8` of every signed one.

- **An integer holds a word.** `U16.convert.into.bits` gives the `Word.W16` of a `U16`, and `U16.convert.from.bits` reads a word as one; `I16` has the same pair. A `U8` and an `I8` hold a `Word.W8`, so `I8.convert.from.bits (U8.convert.into.bits 255)` is `-1`.
- **The arithmetic wraps.** `+`, `-` and `*` are taken modulo `U8.modulus`: `(200 + 100)%u8` is `44`, and `(127 + 1)%i8` is `-128`.
- **A flag says when the result is exact.** `U8.add.with'.carry` returns the carry with the sum, and `I8.add.with'.overflow` the overflow, so a program that must not wrap can test it. A law named `specification`, under `overflow`, states when the flag is clear.
- **Division and remainder answer an `Option`**, `None` for a divisor of `0`: `(200 /. 7)%u8` is `Some 28` and `(200 %. 7)%u8` is `Some 4`. The signed division rounds toward zero, and its remainder takes the sign of the dividend: `((-7) /. 2)%i8` is `Some (-3)` and `((-7) %. 2)%i8` is `Some (-1)`.
- **The bounds have names.** `U8.Zero` and `U8.Max` for an unsigned type, `I8.Min` and `I8.Max` for a signed one.
- **The value is a binary number.** `U8.convert.into.nat0.fast` reads an unsigned value as a `Nat0.Fast`, and `I8.convert.into.bin.signed` a signed one as a `Bin.Signed`. Every operation has a law, under `conversion`, that states it against that value, which is how a proof about the bits becomes a proof about numbers.
- **It widens without being written.** An unsigned value stands wherever a `Nat0.Fast` is expected, and a signed one wherever a `Bin.Signed` is: with `x` and `y` of type `U8`, `(x + y)%nat0_fast` adds their values without wrapping, where `(x + y)%u8` wraps.
- **Two widths meet through the value.** `U16.convert.from.nat0.fast x` reads an `x : U8` as a `U16`, and the same function keeps the low bits of a wider `x`.
- **What they do not say.** That a result is the result of the numbers. `(200 + 100)%u8` is not `300`, and each law that relates the two has the missing condition as a premise or states the wrapping.

---

## Floating-point numbers

`F32` and `F64` are the binary32 and the binary64 of IEEE 754. What this section says of `F32` holds of `F64`.

- **A float is its bits.** `F32.convert.from.bits` and `F32.convert.into.bits` cross to and from the `U32` that holds them: `F32.convert.from.bits 0x3F800000%u32` is 1. There are no float literals.
- **The arithmetic takes its rounding mode first**: `F32.add IEEE754.Rounding.TiesToEven x y`. Each operation rounds the exact result once.
- **There are two comparisons.** `F32.totalOrder.less_than` tests the `totalOrder` of IEEE 754: it orders every value, -0 before +0 and each NaN past the infinity of its sign. The `Ordered` instance of a float is this order, so `<=>` answers by it. `F32.numeric.compare` compares the values, and answers an `Option`: `None` when either side is a NaN, and `Some Comparison.Equal` for -0 against +0.
- **Equality is equality of the bits.** `==` finds -0 and +0 different, and a NaN equal to itself.
- **The exact value is a `Rational`.** `F32.convert.into.rational` gives it for a zero or a finite number, and `None` for an infinity or a NaN. It is for stating laws, not for computing.
- **What they do not have.** A class of [Algebra](algebra.md). A sum of floats is rounded, so the library declares none for their arithmetic; the instances of a float are `Comparable`, by its bits, and `Ordered`, by `totalOrder`.

---

*Last revision: 2026-12-11*
