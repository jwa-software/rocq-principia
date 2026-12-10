(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [-noinit] keeps [Corelib.Init.Prelude] out, so every notation, [->]
  included, is declared by this tree: the scope and the levels here, each
  meaning beside the thing it denotes. *)

(* The scope name carries no mechanism; [Bind] below is what makes it apply
  where a type is expected. *)
Declare Scope principia_type_scope.
Delimit Scope principia_type_scope with principia_type.

(* [Bind] covers type positions, [Open] the ones Rocq cannot classify. *)
Bind Scope principia_type_scope with Sortclass.
Open Scope principia_type_scope.

(* The list notations, delimited but not opened: [ [] ] is
  the empty list and [++] is [List.concat] only where a file opens the
  scope or writes [(...)%list], so the same spellings stay free for other
  containers in scopes of their own. *)
Declare Scope principia_list_scope.
Delimit Scope principia_list_scope with list.

(* The same spellings again for the non-empty list, in a scope of its own:
  [a :: x] and [x ++ y] read there as the ctor and the join of that type,
  and a file picks which by opening one scope or by writing [(...)%list]
  or [(...)%list_plus]. The level of each token is reserved once
  below, so the two readings agree on how they parse and differ only in
  what they mean. *)
Declare Scope principia_list_plus_scope.
Delimit Scope principia_list_plus_scope with list_plus.

(* The same [::] and [ [] ] for the heterogeneous list, whose places each have
 * a type of their own.
 *)
Declare Scope principia_list_heterogeneous_scope.
Delimit Scope principia_list_heterogeneous_scope with list_heterogeneous.

(* The notations of [Menge], delimited but not opened: [({ a, b } ++ s)%menge]. *)
Declare Scope principia_menge_scope.
Delimit Scope principia_menge_scope with menge.

(* The notations of [Menge.Ordered], delimited but not opened: [({ a, b } ++ s)%menge_ordered]. *)
Declare Scope principia_menge_ordered_scope.
Delimit Scope principia_menge_ordered_scope with menge_ordered.

(* The notations of [Map], delimited but not opened: [{ 1 \mapsto true }%map]. *)
Declare Scope principia_map_scope.
Delimit Scope principia_map_scope with map.

(* The notations of [Map.Avl], delimited but not opened: [{ 1 \mapsto true }%map_avl]. *)
Declare Scope principia_map_avl_scope.
Delimit Scope principia_map_avl_scope with map_avl.

(* The notations of [Map.Ordered], delimited but not opened:
 * [{ 1 \mapsto true }%map_ordered].
 *)
Declare Scope principia_map_ordered_scope.
Delimit Scope principia_map_ordered_scope with map_ordered.

(* The assignment [ [k := v] ], delimited but not opened; [Assignment] binds
 * it to its type, so an argument that takes an assignment needs no
 * delimiter. The brackets keep [:=] apart from the [: T :=] of a typed
 * definition, which a bare [k := v] would capture.
 *)
Declare Scope principia_assignment_scope.
Delimit Scope principia_assignment_scope with assignment.

(* The [Kleene3] negation and orders, delimited but not opened, under the
 * symbols [!], [&&] and [||]: a [Kleene3] is a truth value too, with one more
 * value between. [Bool] itself is written with words, [\not], [\and], [\or].
 *)
Declare Scope principia_kleene3_scope.
Delimit Scope principia_kleene3_scope with k3.

(* The connectives of [Kleene3.Strong], with the negation and the orders. *)
Declare Scope principia_kleene3_strong_scope.
Delimit Scope principia_kleene3_strong_scope with k3_strong.

(* The connectives of [Kleene3.Weak], with the negation and the orders. *)
Declare Scope principia_kleene3_weak_scope.
Delimit Scope principia_kleene3_weak_scope with k3_weak.

(* The [Bit] operations, delimited but not opened, each spelled with a dot
 * ([~.], [&.], [|.], [^.]) apart from the [Bool] ones: a bit is a binary
 * digit and a [Bool] a truth value.
 *)
Declare Scope principia_bit_scope.
Delimit Scope principia_bit_scope with bit.

(* The [Byte] operations, the [Bit] ones taken field by field, delimited but
 * not opened under the same spellings.
 *)
Declare Scope principia_byte_scope.
Delimit Scope principia_byte_scope with byte.

(* The bytes of a string literal, delimited but not opened:
 * [0x41%literal_byte].
 *)
Declare Scope principia_literal_byte_scope.
Delimit Scope principia_literal_byte_scope with literal_byte.

(* The [U8] arithmetic, delimited but not opened. *)
Declare Scope principia_u8_scope.
Delimit Scope principia_u8_scope with u8.

(* The [I8] arithmetic, delimited but not opened. *)
Declare Scope principia_i8_scope.
Delimit Scope principia_i8_scope with i8.

(* The [U16] arithmetic, delimited but not opened. *)
Declare Scope principia_u16_scope.
Delimit Scope principia_u16_scope with u16.

(* The [I16] arithmetic, delimited but not opened. *)
Declare Scope principia_i16_scope.
Delimit Scope principia_i16_scope with i16.

(* The [U32] arithmetic, delimited but not opened. *)
Declare Scope principia_u32_scope.
Delimit Scope principia_u32_scope with u32.

(* The [I32] arithmetic, delimited but not opened. *)
Declare Scope principia_i32_scope.
Delimit Scope principia_i32_scope with i32.

(* The [U64] arithmetic, delimited but not opened. *)
Declare Scope principia_u64_scope.
Delimit Scope principia_u64_scope with u64.

(* The [I64] arithmetic, delimited but not opened. *)
Declare Scope principia_i64_scope.
Delimit Scope principia_i64_scope with i64.

(* The arithmetic of the width that [Signed.Model] takes, delimited but not
 * opened.
 *)
Declare Scope principia_signed_scope.
Delimit Scope principia_signed_scope with signed.

(* The arithmetic of the width that [Modular.Theory] takes, delimited but not
 * opened.
 *)
Declare Scope principia_modular_scope.
Delimit Scope principia_modular_scope with modular.

(* The arithmetic of the width that [Unsigned.Model] takes, delimited but not
 * opened.
 *)
Declare Scope principia_unsigned_scope.
Delimit Scope principia_unsigned_scope with unsigned.

(* The bitwise operations of the width that [Word.Model] takes, delimited but
 * not opened.
 *)
Declare Scope principia_word_scope.
Delimit Scope principia_word_scope with word.

(* The [Word.W16] operations, the [Byte] ones taken byte by byte, delimited but
 * not opened under the same spellings, and its hexadecimal literals.
 *)
Declare Scope principia_w16_scope.
Delimit Scope principia_w16_scope with w16.

(* The [Word.W32] operations, the [Byte] ones taken byte by byte, delimited but
 * not opened under the same spellings, and its hexadecimal literals.
 *)
Declare Scope principia_w32_scope.
Delimit Scope principia_w32_scope with w32.

(* The [Word.W64] operations, the [Byte] ones taken byte by byte, delimited but
 * not opened under the same spellings, and its hexadecimal literals.
 *)
Declare Scope principia_w64_scope.
Delimit Scope principia_w64_scope with w64.

(* The [Word.W128] operations, the [Byte] ones taken byte by byte, delimited but
 * not opened under the same spellings, and its hexadecimal literals.
 *)
Declare Scope principia_w128_scope.
Delimit Scope principia_w128_scope with w128.

(* [Ascii] characters, delimited but not opened: ["A"%ac]. *)
Declare Scope principia_ascii_scope.
Delimit Scope principia_ascii_scope with ac.

(* [Ascii.String] strings and their operations, delimited but not opened:
 * [("ab" ++ "c")%a].
 *)
Declare Scope principia_ascii_string_scope.
Delimit Scope principia_ascii_string_scope with a.

(* [Utf8] characters, delimited but not opened: ["A"%utf8c]. *)
Declare Scope principia_utf8_scope.
Delimit Scope principia_utf8_scope with utf8c.

(* [Utf8.String] strings and their operations, delimited but not opened:
 * [("ab" ++ "c")%utf8].
 *)
Declare Scope principia_utf8_string_scope.
Delimit Scope principia_utf8_string_scope with utf8.

(* One scope per numeral type, delimited but not opened, so that [+] and [*]
  name that type's operations only under its delimiter: [(m + n)%n],
  [(m + n)%n0]. Two types cannot share a scope, since one spelling would
  then have two meanings.

  A key is short where it is written often: the scope name says which type
  it is for, so the key only has to be unambiguous. The scope name itself
  is never abbreviated, being named for the context it disambiguates. *)
Declare Scope principia_nat_scope.
Delimit Scope principia_nat_scope with n.
Declare Scope principia_nat0_scope.
Delimit Scope principia_nat0_scope with n0.
Declare Scope principia_integer_scope.
Delimit Scope principia_integer_scope with z.
Declare Scope principia_rational_scope.
Delimit Scope principia_rational_scope with q.
Declare Scope principia_nat_fast_scope.
Delimit Scope principia_nat_fast_scope with nat_fast.
Declare Scope principia_nat0_fast_scope.
Delimit Scope principia_nat0_fast_scope with nat0_fast.
Declare Scope principia_nat_fast_decimal_scope.
Delimit Scope principia_nat_fast_decimal_scope with nat_fast_decimal.
Declare Scope principia_nat0_fast_decimal_scope.
Delimit Scope principia_nat0_fast_decimal_scope with nat0_fast_decimal.

Declare Scope principia_bin_signed_scope.
Delimit Scope principia_bin_signed_scope with b.

Declare Scope principia_rational_fast_scope.
Delimit Scope principia_rational_fast_scope with q_fast.

(* The order of [Date], delimited but not opened, so that its [<] and the
  numbers' [<] can share a file: [(x1 < x2)%date]. *)
Declare Scope principia_date_scope.
Delimit Scope principia_date_scope with date.

(* The order of [Time], delimited but not opened, as [Date]'s is:
  [(x1 < x2)%time]. *)
Declare Scope principia_time_scope.
Delimit Scope principia_time_scope with time.

(* The order of [Time.Unix], delimited but not opened: [(u1 < u2)%unix]. *)
Declare Scope principia_unix_scope.
Delimit Scope principia_unix_scope with unix.

(* The order of any [Lattice], delimited but not opened: [(a [= b)%lattice]. *)
Declare Scope principia_lattice_scope.
Delimit Scope principia_lattice_scope with lattice.

(* The Hoare triples of [Imp]: [({{ p }} c {{ q }})%imp]. *)
Declare Scope principia_imp_scope.
Delimit Scope principia_imp_scope with imp.

(* The triples and assertions of [Imp.Pointer]: [({{ p }} c {{ q }})%imp_pointer],
 * [(p ** q)%imp_pointer].
 *)
Declare Scope principia_imp_pointer_scope.
Delimit Scope principia_imp_pointer_scope with imp_pointer.

(* Precedence follows the textbook order, [~] tightest and [->] loosest with
  [forsome] beyond them, so a formula reads without parentheses; [_\/_] sits
  between [/\] and [\/] as [^^] sits between [&&] and [||], and [!] is to
  that boolean row what [~] is to this one, below all of it. *)
Reserved Notation "x -> y"
  (at level 99, right associativity, y at level 200).
Reserved Notation "x = y"
  (at level 70, no associativity).
Reserved Notation "x < y"
  (at level 70, no associativity).
Reserved Notation "x <= y"
  (at level 70, no associativity).
Reserved Notation "x > y"
  (at level 70, no associativity).
Reserved Notation "x >= y"
  (at level 70, no associativity).
(* The tests of [Comparable] and [Ordered], answering a [Bool] or a
 * [Comparison], beside the propositions [=], [<] and [<=].
 *)
Reserved Notation "x == y"
  (at level 70, no associativity).
Reserved Notation "x =/= y"
  (at level 70, no associativity).
Reserved Notation "x <=> y"
  (at level 70, no associativity).
Reserved Notation "x \less_than y"
  (at level 70, no associativity).
Reserved Notation "x \less_than_or_equal_to y"
  (at level 70, no associativity).
Reserved Notation "x \greater_than y"
  (at level 70, no associativity).
Reserved Notation "x \greater_than_or_equal_to y"
  (at level 70, no associativity).
(* The ASCII spelling of the information order's square [<=]. *)
Reserved Notation "x [= y"
  (at level 70, no associativity).
(* The ASCII spelling of the strict square order, the square [<]. *)
Reserved Notation "x [[ y"
  (at level 70, no associativity).
Reserved Notation "x /\ y"
  (at level 80, right associativity).
Reserved Notation "x _\/_ y"
  (at level 82, right associativity).
Reserved Notation "x \/ y"
  (at level 85, right associativity).
Reserved Notation "x -/> y"
  (at level 90, no associativity).
(* The four junctions spelled by name, each at the level of its symbol. *)
Reserved Notation "x \Conjunction y"
  (at level 80, right associativity).
Reserved Notation "x \Sejunction y"
  (at level 82, right associativity).
Reserved Notation "x \Disjunction y"
  (at level 85, right associativity).
Reserved Notation "x \Abjunction y"
  (at level 90, no associativity).
Reserved Notation "x <-> y"
  (at level 95, no associativity).
Reserved Notation "x \Biconditional y"
  (at level 95, no associativity).
Reserved Notation "~ x"
  (at level 75, right associativity).
(* [~] spelled by the name of its connective, as the junctions are, and by its start. *)
Reserved Notation "\Negation x"
  (at level 75, right associativity).
Reserved Notation "\neg x"
  (at level 75, right associativity).
Reserved Notation "x ^ y"
  (at level 30, right associativity).
Reserved Notation "! b"
  (at level 35, right associativity).
(* The operations of [Bool] written as words, each at the level of its
 * symbol: [\not] as [!], [\and] and [\nand] as [&&], [\xor] and [\xnor] as
 * [^^], [\or] and [\nor] as [||].
 *)
Reserved Notation "\not b"
  (at level 35, right associativity).
Reserved Notation "x \and y"
  (at level 40, left associativity).
Reserved Notation "x \nand y"
  (at level 40, left associativity).
Reserved Notation "x \xor y"
  (at level 45, left associativity).
Reserved Notation "x \xnor y"
  (at level 45, left associativity).
Reserved Notation "x \or y"
  (at level 50, left associativity).
Reserved Notation "x \nor y"
  (at level 50, left associativity).
(* The two implications of [Bool] stand below [\or] and above [=], as [-/>] and
 * [->] stand below [\/] for propositions: [a \and b \implies c = true] is
 * [((a \and b) \implies c) = true].
 *)
Reserved Notation "x \nimplies y"
  (at level 56, no associativity).
Reserved Notation "x \implies y"
  (at level 58, right associativity).
(* The operations of [Bit], each at the level of the word of [Bool]. *)
Reserved Notation "\bnot b"
  (at level 35, right associativity).
Reserved Notation "x \band y"
  (at level 40, left associativity).
Reserved Notation "x \bnand y"
  (at level 40, left associativity).
Reserved Notation "x \bxor y"
  (at level 45, left associativity).
Reserved Notation "x \bxnor y"
  (at level 45, left associativity).
Reserved Notation "x \bor y"
  (at level 50, left associativity).
Reserved Notation "x \bnor y"
  (at level 50, left associativity).
Reserved Notation "x \bnimplies y"
  (at level 56, no associativity).
Reserved Notation "x \bimplies y"
  (at level 58, right associativity).
(* [~] is reserved below [=] for propositions, so the bit complement takes a
 * token of its own at the level of [!].
 *)
Reserved Notation "~. b"
  (at level 35, right associativity).
Reserved Notation "x && y"
  (at level 40, left associativity).
Reserved Notation "x * y"
  (at level 40, left associativity).
(* [x % y] is the scope delimiter's own syntax, so the quotient and the
 * remainder both carry a dot.
 *)
Reserved Notation "x /. y"
  (at level 40, left associativity).
Reserved Notation "x %. y"
  (at level 40, left associativity).
Reserved Notation "x ^^ y"
  (at level 45, left associativity).
Reserved Notation "x || y"
  (at level 50, left associativity).
Reserved Notation "x + y"
  (at level 50, left associativity).
(* The infix [-] shares its symbol with the prefix [- x] at level 35, which
 * binds tighter than the infix.
 *)
Reserved Notation "x - y"
  (at level 50, left associativity).
Reserved Notation "x ++ y"
  (at level 60, right associativity).
Reserved Notation "++ n"
  (at level 35, right associativity).
Reserved Notation "a :: l"
  (at level 60, right associativity).
Reserved Notation "a \in c"
  (at level 70, no associativity).
Reserved Notation "c \ni a"
  (at level 70, no associativity).
Reserved Notation "a \notin c"
  (at level 70, no associativity).
Reserved Notation "c \notni a"
  (at level 70, no associativity).
Reserved Notation "a \product b"
  (at level 55, left associativity).
Reserved Notation "k \mapsto v"
  (at level 55, left associativity).
#[warnings="-postfix-notation-not-level-1"]
Reserved Notation "a \coproduct '_'"
  (at level 55, left associativity).
Reserved Notation "'_' \coproduct b"
  (at level 55, left associativity).
Reserved Notation "A \Product B"
  (at level 40, left associativity).
Reserved Notation "A \Coproduct B"
  (at level 50, left associativity).

(* The syllogisms written as terms, so that one may stand where its
 * conclusion is wanted and nest inside another. Their meanings belong to
 * [Core.Tactic.Syllogism], beside the tactics that carry the same names; only
 * the levels are fixed here, as every other level is.
 *)
Reserved Notation "'hs' Hab , Hbc"
  (at level 10, Hab at next level, Hbc at next level).
Reserved Notation "'hypothetical' 'syllogism' Hab , Hbc"
  (at level 10, Hab at next level, Hbc at next level).
Reserved Notation "'barbara' Hmp , Hsm"
  (at level 10, Hmp at next level, Hsm at next level).

(* The modi written as terms, for the same reason and at the same level.
 * Their meanings belong to [Core.Tactic.Modus].
 *)
Reserved Notation "'modus' 'ponens' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
Reserved Notation "'modus' 'ponendo' 'ponens' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
Reserved Notation "'modus' 'tollens' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
Reserved Notation "'modus' 'tollendo' 'tollens' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
Reserved Notation "'modus' 'tollendo' 'ponens' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
Reserved Notation "'modus' 'ponendo' 'tollens' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
Reserved Notation "'modus' 'aequans' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).

(* Double and triple negation written as terms, for the same reason and at the
 * same level. [dni] and [tnr] mean what [Core.Tactic.DNI] and [Core.Tactic.TNR] say,
 * [dne] what [Axioms.DNE] says.
 *)
Reserved Notation "'dni' H"
  (at level 10, H at next level).
Reserved Notation "'tnr' H"
  (at level 10, H at next level).
Reserved Notation "'dne' H"
  (at level 10, H at next level).

(* De Morgan written as a term, for the same reason and at the same level.
 * Its meaning belongs to [Core.Tactic.DE_MORGAN].
 *)
Reserved Notation "'de' 'morgan' H"
  (at level 10, H at next level).

(* The reflexivity, the symmetry, the transitivity and the congruence of [=]
 * written as terms, for the same reason and at the same level. Their meanings
 * belong to [Core.Tactic.REFL], [Core.Tactic.SYMM], [Core.Tactic.TRANS] and [Core.Tactic.CONGRU].
 *)
Reserved Notation "'refl' X"
  (at level 10, X at next level).
Reserved Notation "'symm' H"
  (at level 10, H at next level).
Reserved Notation "'trans' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
Reserved Notation "'congru' F , H"
  (at level 10, F at next level, H at next level).

(* The introduction of each junction written between its two proofs, at the
 * level of the junction's symbol, so that a proof groups as its type does:
 * [a \conj b \conj c] proves [A \Conjunction B \Conjunction C]. The meanings belong beside each
 * connective in [Core.Deduction], and the tactics [conj], [disj], [sej] and
 * [abj] to [Core.Tactic.Join]. [_] marks the side of a disjunction that comes
 * from the expected type.
 *)
Reserved Notation "a \conj b"
  (at level 80, right associativity).
Reserved Notation "a \sej b"
  (at level 82, right associativity).
#[warnings="-postfix-notation-not-level-1"]
Reserved Notation "a \disj '_'"
  (at level 85, right associativity).
Reserved Notation "'_' \disj b"
  (at level 85, right associativity).
Reserved Notation "a \abj b"
  (at level 90, no associativity).
(* The introduction of [\Biconditional] in the same way, between its two directions. *)
Reserved Notation "f \iff g"
  (at level 95, no associativity).

(* A chain of relations, each step with its reason, [euclid a = b per j = c
 * per k]. The first step stands beside the relation it opens with and takes
 * that relation's level; what follows its [per] is read by entries of its
 * own, the reasons of a step and then the steps after it. The meanings
 * belong to [Core.Tactic.EUCLID].
 *)
Declare Custom Entry euclid_reason.
Declare Custom Entry euclid_tail.
Reserved Notation "'euclid' c"
  (at level 10, c at level 200).
Reserved Notation "x = y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
Reserved Notation "x < y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
Reserved Notation "x <= y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
Reserved Notation "x > y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
Reserved Notation "x >= y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
Reserved Notation "x [= y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
Reserved Notation "x [[ y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
Reserved Notation "x -> y 'per' t"
  (at level 99, right associativity, y at level 200, t custom euclid_tail at level 100).
Reserved Notation "x <-> y 'per' t"
  (at level 95, no associativity, t custom euclid_tail at level 100).

(* [x binder] is what lets [x] be written with or without its type, and the
  [..] is what lets one [forsome] carry several of them. *)
Reserved Notation "'forsome' x .. y , p"
  (at level 10, x binder, y binder, p at level 200).
(* [forall] and [forsome] spelled as words. *)
Reserved Notation "\forall x .. y , p"
  (at level 10, x binder, y binder, p at level 200).
Reserved Notation "\forsome x .. y , p"
  (at level 10, x binder, y binder, p at level 200).

(* The lambda as it is written on paper, [fun x . body], beside the
 * kernel's [fun x => body], which keeps working. It is declared here and
 * not beside a definition of its own, since the term it denotes is the
 * kernel's and belongs to no file of this tree. The [.] is what ends a
 * sentence for the lexer, but inside this rule the parser reads it as the
 * separator. It prints as well, so a goal shows what the source says.
 *)
Notation "'fun' x .. y '.' body" := (fun x => .. (fun y => body) ..)
  (at level 10, x binder, y binder, body at level 200).

(* [forall], [Type] and [Prop] spelled as words; a goal still shows the kernel's forms. *)
Notation "\forall x .. y , p" := (forall x, .. (forall y, p) ..) (only parsing)
  : principia_type_scope.
Notation "\Universe" := Type (only parsing)
  : principia_type_scope.
Notation "\Prop" := Prop (only parsing)
  : principia_type_scope.
