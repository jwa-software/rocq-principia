<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Language

`Principia.Language` holds languages as data: the terms of a language as values of a type, the substitution of terms for their variables, how the terms compute or the programs run, and their types. `From Principia Require Import Language.All` brings the layer, with the layers below it.

- **The problem.** A proof about a language, about what its programs mean and how they compute, needs the programs themselves as values, and the replacing of a variable by a term as a function with laws.
- **A variable is a number.** In the lambda calculus a variable is written as the number of binders between it and the one that binds it, so two terms that differ only in the names of their bound variables are one value, and no law has to rename. In Imp a variable is a location, named by a number.
- **Each part is a file** of `theories/Language/`, with a guide:

| File | Holds | Guide |
|:---|:---|:---|
| `Language/Imp.v` | `Imp`: the small imperative language of the textbooks, its state, its big-step and small-step semantics, shown to agree, and Hoare logic, shown sound and complete, with a verification condition generator | [Imp](languages/imp.md) |
| `Language/Imp/Pointer.v` | `Imp.Pointer`: Imp with a heap, the commands that read, write, allocate and free its cells, the runs of a program, which may fault, and separation logic with the frame rule, shown sound | [Imp with pointers](languages/pointer.md) |
| `Language/Memory.v` | `Memory.Heap`: the heap of a program, finitely many cells over `Map.Sorted` | [Imp with pointers](languages/pointer.md) |
| `Language/Binding.v` | `Binding.De.Bruijn`: the variables as numbers, and the functions on those numbers that no one language owns | [The lambda calculus](languages/lambda.md) |
| `Language/Lambda.v` | `Lambda`: the terms of the lambda calculus without types, their renaming and their substitution, how they compute, the Church-Rosser theorem, and the simple types with preservation, progress and strong normalization | [The lambda calculus](languages/lambda.md) |

---

*Last revision: 2026-12-07*
