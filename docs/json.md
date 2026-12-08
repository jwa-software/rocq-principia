<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# JSON

`theories/Coding/Serialization/Json.v` holds `Json`, a value of JSON as [RFC 8259](https://www.rfc-editor.org/rfc/rfc8259) describes it, the generator that writes it as JSON text, and the parser that reads it back. `From Principia Require Import Coding.All` brings it.

- **The problem.** A program exchanges its values as text. A proof about such a program has to know that the text it writes is read back as the same value, and what a reader does with a text that is no JSON at all.
- **The laws stand in that file**, in `Json.Law`. `Search _ inside Json.Law.` lists them.

```
From Principia Require Import Coding.All.

Definition value : Json := Json.Array (Json.Null :: Json.Boolean true :: [])%list.

Compute Json.convert.into.utf8.string value.             (* "[null,true]"%utf8 *)
Compute Json.convert.from.utf8.string "[null,true]"%utf8.
  (* Result.Ok (Json.Array (Json.Null :: Json.Boolean true :: [])%list) *)
Compute Json.convert.from.utf8.string "[1,]"%utf8.
  (* Result.Error (Json.Error.UnexpectedCharacter, 11%nat0_fast)%prod: refused at position three *)
```

---

## The value

| Constructor | Holds | JSON text |
|:---|:---|:---|
| `Json.Null` | Nothing | `null` |
| `Json.Boolean b` | A `Bool` | `true`, `false` |
| `Json.Number m x` | A significand and an exponent of ten, both `Bin.Signed` | `15e-1`, `42` |
| `Json.String s` | A `Utf8.String` | `"text"` |
| `Json.Array l` | A `List Json` | `[1,2]` |
| `Json.Object l` | A list of members, each a name and a value | `{"a":null}` |

- **A number is an exact decimal.** `Json.Number m x` is `m` times ten to the power `x`, so every number the grammar can write is held without loss: `1.5` is `Json.Number 15 (-1)`.
- **An object keeps what its text says.** Its members are a list, in their order, and a name may occur twice, as the RFC allows.
- **The operations.** `Json.member name j` looks a member up by its name, and answers an `Option`. `Json.test.null`, `Json.boolean`, etc., test a constructor or give what it holds. A part deep inside a value is selected by a `Json.Path`.
- **What it does not say.** That two values that mean the same are equal. Equality compares terms: `15e-1` and `150e-2` are two values, and so is an object with its members in another order.

---

## The generator

`Json.convert.into.utf8.string j` is the JSON text of `j`, with no whitespace.

- **A number** is its significand in decimal, then `e` and the exponent when the exponent is not zero: `42`, `-7e3`, `15e-1`.
- **A string** stands between quotation marks, with the quotation mark, the reverse solidus and the control characters escaped.
- **An array and an object** list their elements and members in order.

---

## The parser

`Json.convert.from.utf8.string s` is `Result.Ok` of the value that the JSON text `s` holds, or `Result.Error` of the reason `s` is no JSON text and the position where the reading stopped.

- **Strict to the grammar.** A text that the grammar of RFC 8259 does not produce is refused: an empty text, a comma before a closing bracket, a leading zero, etc.
- **A number is read exactly as written.** `1.50` is `Json.Number 150 (-2)`, not `Json.Number 15 (-1)`.
- **A refusal says why and where.** The reason is a `Json.Error`, such as `Json.Error.UnexpectedEnd` or `Json.Error.UnexpectedCharacter`, and the position is the number of characters before the point where the reading stopped.
- **Two parsers, one answer.** `Json.convert.from.utf8.string` reads by a well-founded descent on the text, and `Json.convert.from.utf8.string.fast` runs on fuel, which computes faster in Rocq. `Json.Law.conversion.utf8.string.agreement` states that they give every text the same answer.
- **What is written is read back.** `Json.Law.conversion.utf8.string.section` states `convert.from.utf8.string (convert.into.utf8.string v) = Result.Ok v` for every value `v`.
- **What it does not say.** That the text of a value read from a text is that text. A parser drops whitespace, so reading and then writing gives a text that may differ from the first.

---

*Last revision: 2026-12-08*
