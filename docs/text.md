<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Text

`theories/Coding/Text/` holds the characters and the strings, in two encodings. `From Principia Require Import Coding.All` brings them:

| Type | What it is | Written as |
|:---|:---|:---|
| `Ascii` | A character of one byte: ASCII, and Latin-1 above it | `"A"%ac` |
| `Ascii.String` | A string of `Ascii` characters | `"abc"%a` |
| `Utf8` | A Unicode character, held as the bytes UTF-8 spells it with | `"A"%utf8c` |
| `Utf8.String` | A string of `Utf8` characters | `"abc"%utf8` |

- **The problem.** A text is bytes, and which bytes are a character depends on the encoding. A string type that is only a list of bytes can hold a sequence that spells no character, and every law about text then has to rule it out.
- **Two strings, one set of names.** `Ascii.String` and `Utf8.String` have the same operations under the same names. The examples below use `Ascii.String`; with `Utf8` for `Ascii` and `%utf8` for `%a` they hold of the other.
- **The key can go where the type is expected**: `Ascii.String.length "four"`. A quote inside a literal is written twice, and a backslash escapes nothing.
- **The laws of a type stand in its file**, in its module `Law`, under the noun of each operation: `Ascii.String.Law.concatenation.associativity` in `theories/Coding/Text/Ascii.v`. `Search _ inside Ascii.String.Law.` lists them.

```
From Principia Require Import Coding.All.

Compute ("ab" ++ "c")%a.                                      (* "abc"%a *)
Compute Ascii.String.get "abc" 1%nat0_fast_decimal.           (* Some "b"%ac *)
Compute Ascii.String.substring "Hello, World" 7%nat0_fast_decimal 5%nat0_fast_decimal.
                                                              (* "World"%a *)
Compute Ascii.String.case.en.upper "Hello, World".            (* "HELLO, WORLD"%a *)
Compute Ascii.String.compare "Apple" "apple".                 (* Comparison.Less *)
Compute Ascii.String.test.member "b"%ac "abc"%a.              (* true *)
Compute Ascii.String.convert.from.dec (Nat0.Fast.convert.into.dec 1100%nat0_fast).
                                                              (* "12"%a *)
Compute Utf8.String.convert.into.ascii.string "ab"%utf8.      (* Some "ab"%a *)
```

---

## Strings

- **Joining and measuring.** `(s ++ t)%a` joins two strings, and `Ascii.String.length s` counts the characters, as a `Nat0.Fast`. The strings with `++` are a monoid.
- **Taking a part.** `Ascii.String.get s i` is `Some` of the character at position `i`, counted from 0, and `None` past the end. `Ascii.String.substring s start len` takes `len` characters from `start`, fewer near the end.
- **Comparing.** The strings are ordered lexicographically by the codes of their characters, a proper prefix first: `"Apple" < "apple"`, and `"app" < "apple"`.
- **Case.** `Ascii.String.case.en.upper` and `Ascii.String.case.en.lower` change the letters of the English alphabet and leave every other character as it is.
- **A number as text.** `Ascii.String.convert.from.dec` writes the decimal digits of a number as the characters `0` to `9`.
- **A string is a container of its characters**, so the membership and the size of [Collections](collections.md) serve it.
- **A string wraps a list.** `Ascii.String.convert.into.list` and `Ascii.String.convert.from.list` cross between a string and the `List` of its characters.

---

## Characters

- **`Ascii` wraps a `Byte` and is not one.** `Ascii.convert.into.byte` and `Ascii.convert.from.byte` cross between the two. The codes 0 to 127 are ASCII, and 128 to 255 are Latin-1.
- **The classes are those of ASCII.** `Ascii.test.digit`, `Ascii.test.en.letter`, `Ascii.test.whitespace`, etc., answer a `Bool`, and a Latin-1 letter is no letter for them.
- **`Utf8` holds only a character.** Each constructor takes the bytes and a proof that they spell a character by the rules of UTF-8, so an overlong spelling, a surrogate or a code past U+10FFFF cannot be built.
- **A code point.** `Utf8.convert.into.u32` gives the code of a character as a `U32`, and `Utf8.convert.from.u32` goes back, with `None` for a code that is no character.

---

## Between the two encodings, and bytes

- **Latin-1 joins them.** `Utf8.String.convert.from.ascii.string` reads an `Ascii.String` as a `Utf8.String`, and `Utf8.String.convert.into.ascii.string` goes back, with `None` when a character is past U+00FF.
- **To and from bytes.** `Utf8.String.convert.into.bytes` gives the bytes of a string, and `Utf8.String.convert.from.bytes` reads a list of bytes as characters, with `None` when any part of it spells none.
- **What the two strings do not share.** A `Utf8.String` counts characters, not bytes: the bytes `C3 A9` are one character, of `length` one. Its position `i` is the character `i`, which is not the byte `i`.

---

## How a literal is read

1. **Rocq reads the literal as the UTF-8 bytes it is written in**, and hands them to the type as a list.
2. **The type reads the list**, and refuses the file where the bytes are no value of it: `"ab"%ac` is two characters where one is expected, and `Ascii` refuses a character past U+00FF.
3. **A closed value prints back** as the same literal.

---

*Last revision: 2026-12-08*
