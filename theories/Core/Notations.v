(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [-noinit] keeps [Corelib.Init.Prelude] out, so every notation, [->]
  included, is declared by this tree: the scope and the levels here, each
  meaning beside the thing it denotes. *)

(* The scope name carries no mechanism; [Bind] below is what makes it apply
  where a type is expected. *)
Declare Scope principia_type_scope.
#[global]
Delimit Scope principia_type_scope with principia_type.

(* [Bind] covers type positions, [Open] the ones Rocq cannot classify. *)
#[global]
Bind Scope principia_type_scope with Sortclass.
#[global]
Open Scope principia_type_scope.

(* The list notations, delimited but not opened: [ [] ] is
  the empty list and [++] is [List.concat] only where a file opens the
  scope or writes [(...)%list], so the same spellings stay free for other
  containers in scopes of their own. *)
Declare Scope principia_list_scope.
#[global]
Delimit Scope principia_list_scope with list.

(* The same spellings again for the non-empty list, in a scope of its own:
  [a :: x] and [x ++ y] read there as the ctor and the join of that type,
  and a file picks which by opening one scope or by writing [(...)%list]
  or [(...)%list_plus]. The level of each token is reserved once
  below, so the two readings agree on how they parse and differ only in
  what they mean. *)
Declare Scope principia_list_plus_scope.
#[global]
Delimit Scope principia_list_plus_scope with list_plus.

(* The values of the heterogeneous list, whose places each have a type of their own,
 * written as tuples: [(a, b)], [(a, )], [( )], and [a :: x].
 *)
Declare Scope principia_list_heterogeneous_scope.
#[global]
Delimit Scope principia_list_heterogeneous_scope with list_heterogeneous.

(* The lists of types a heterogeneous list is written with, [\List.Heterogeneous[types]]:
 * [A :: types], [ [] ] and [types1 ++ types2].
 *)
Declare Scope principia_list_heterogeneous_types_scope.
#[global]
Delimit Scope principia_list_heterogeneous_types_scope with list_heterogeneous_types.

(* The values of the list of a fixed length, written as tuples: [(a, b)], [(a, )], [( )]. *)
Declare Scope principia_list_fixed_scope.
#[global]
Delimit Scope principia_list_fixed_scope with list_fixed.

(* The notations of [Menge], delimited but not opened: [({ a, b } ++ s)%menge]. *)
Declare Scope principia_menge_scope.
#[global]
Delimit Scope principia_menge_scope with menge.

(* The notations of [Menge.Avl], delimited but not opened: [({ a, b } ++ s)%menge_avl]. *)
Declare Scope principia_menge_avl_scope.
#[global]
Delimit Scope principia_menge_avl_scope with menge_avl.

(* The notations of [Menge.Ordered], delimited but not opened: [({ a, b } ++ s)%menge_ordered]. *)
Declare Scope principia_menge_ordered_scope.
#[global]
Delimit Scope principia_menge_ordered_scope with menge_ordered.

(* The notations of [Map], delimited but not opened: [{ 1 \mapsto true }%map]. *)
Declare Scope principia_map_scope.
#[global]
Delimit Scope principia_map_scope with map.

(* The notations of [Map.Avl], delimited but not opened: [{ 1 \mapsto true }%map_avl]. *)
Declare Scope principia_map_avl_scope.
#[global]
Delimit Scope principia_map_avl_scope with map_avl.

(* The notations of [Map.Ordered], delimited but not opened:
 * [{ 1 \mapsto true }%map_ordered].
 *)
Declare Scope principia_map_ordered_scope.
#[global]
Delimit Scope principia_map_ordered_scope with map_ordered.

(* The notations of [Multiset], delimited but not opened: [{ a, a, b }%multiset]. *)
Declare Scope principia_multiset_scope.
#[global]
Delimit Scope principia_multiset_scope with multiset.

(* The notations of [Multiset.Avl], delimited but not opened: [{ a, a, b }%multiset_avl]. *)
Declare Scope principia_multiset_avl_scope.
#[global]
Delimit Scope principia_multiset_avl_scope with multiset_avl.

(* The notations of [Multiset.Ordered], delimited but not opened:
 * [{ a, a, b }%multiset_ordered].
 *)
Declare Scope principia_multiset_ordered_scope.
#[global]
Delimit Scope principia_multiset_ordered_scope with multiset_ordered.

(* The orders of [Kleene3], delimited but not opened: a [Kleene3] is a truth value too, with
 * one more value between.
 *)
Declare Scope principia_kleene3_scope.
#[global]
Delimit Scope principia_kleene3_scope with k3.

(* The orders once more, for the formulas of [Kleene3.Strong]. *)
Declare Scope principia_kleene3_strong_scope.
#[global]
Delimit Scope principia_kleene3_strong_scope with k3_strong.

(* The connectives of [Kleene3.Weak], with the orders. *)
Declare Scope principia_kleene3_weak_scope.
#[global]
Delimit Scope principia_kleene3_weak_scope with k3_weak.

(* The [Bit] literals, [0%bit] and [1%bit], delimited but not opened. *)
Declare Scope principia_bit_scope.
#[global]
Delimit Scope principia_bit_scope with bit.

(* The hexadecimal literals of [Byte], delimited but not opened. *)
Declare Scope principia_byte_scope.
#[global]
Delimit Scope principia_byte_scope with byte.

(* The bytes of a string literal, delimited but not opened:
 * [0x41%literal_byte].
 *)
Declare Scope principia_literal_byte_scope.
#[global]
Delimit Scope principia_literal_byte_scope with literal_byte.

(* The notations of [U8], delimited but not opened. *)
Declare Scope principia_u8_scope.
#[global]
Delimit Scope principia_u8_scope with u8.

(* The notations of [I8], delimited but not opened. *)
Declare Scope principia_i8_scope.
#[global]
Delimit Scope principia_i8_scope with i8.

(* The notations of [U16], delimited but not opened. *)
Declare Scope principia_u16_scope.
#[global]
Delimit Scope principia_u16_scope with u16.

(* The notations of [I16], delimited but not opened. *)
Declare Scope principia_i16_scope.
#[global]
Delimit Scope principia_i16_scope with i16.

(* The notations of [U32], delimited but not opened. *)
Declare Scope principia_u32_scope.
#[global]
Delimit Scope principia_u32_scope with u32.

(* The notations of [I32], delimited but not opened. *)
Declare Scope principia_i32_scope.
#[global]
Delimit Scope principia_i32_scope with i32.

(* The notations of [U64], delimited but not opened. *)
Declare Scope principia_u64_scope.
#[global]
Delimit Scope principia_u64_scope with u64.

(* The notations of [I64], delimited but not opened. *)
Declare Scope principia_i64_scope.
#[global]
Delimit Scope principia_i64_scope with i64.

(* The notations of the width that [Signed.Model] takes, delimited but not
 * opened.
 *)
Declare Scope principia_signed_scope.
#[global]
Delimit Scope principia_signed_scope with signed.

(* The notations of the width that [Unsigned.Model] takes, delimited but not
 * opened.
 *)
Declare Scope principia_unsigned_scope.
#[global]
Delimit Scope principia_unsigned_scope with unsigned.

(* The hexadecimal literals of [Word.W16], delimited but not opened. *)
Declare Scope principia_w16_scope.
#[global]
Delimit Scope principia_w16_scope with w16.

(* The hexadecimal literals of [Word.W32], delimited but not opened. *)
Declare Scope principia_w32_scope.
#[global]
Delimit Scope principia_w32_scope with w32.

(* The hexadecimal literals of [Word.W64], delimited but not opened. *)
Declare Scope principia_w64_scope.
#[global]
Delimit Scope principia_w64_scope with w64.

(* The hexadecimal literals of [Word.W128], delimited but not opened. *)
Declare Scope principia_w128_scope.
#[global]
Delimit Scope principia_w128_scope with w128.

(* [Ascii] characters, delimited but not opened: ["A"%ac]. *)
Declare Scope principia_ascii_scope.
#[global]
Delimit Scope principia_ascii_scope with ac.

(* [Ascii.String] strings and their operations, delimited but not opened:
 * [("ab" ++ "c")%a].
 *)
Declare Scope principia_ascii_string_scope.
#[global]
Delimit Scope principia_ascii_string_scope with a.

(* [Utf8] characters, delimited but not opened: ["A"%utf8c]. *)
Declare Scope principia_utf8_scope.
#[global]
Delimit Scope principia_utf8_scope with utf8c.

(* [Utf8.String] strings and their operations, delimited but not opened:
 * [("ab" ++ "c")%utf8].
 *)
Declare Scope principia_utf8_string_scope.
#[global]
Delimit Scope principia_utf8_string_scope with utf8.

(* One scope per numeral type, delimited but not opened, so that a numeral and
  the type's own notations read that type only under its delimiter: [1%n],
  [(m \add 1)%n0]. Two types cannot share a scope, since one spelling would
  then have two meanings.

  A key is short where it is written often: the scope name says which type
  it is for, so the key only has to be unambiguous. The scope name itself
  is never abbreviated, being named for the context it disambiguates. *)
Declare Scope principia_nat_scope.
#[global]
Delimit Scope principia_nat_scope with n.
Declare Scope principia_nat0_scope.
#[global]
Delimit Scope principia_nat0_scope with n0.
Declare Scope principia_integer_scope.
#[global]
Delimit Scope principia_integer_scope with z.
Declare Scope principia_rational_scope.
#[global]
Delimit Scope principia_rational_scope with q.
Declare Scope principia_nat_fast_scope.
#[global]
Delimit Scope principia_nat_fast_scope with nat_fast.
Declare Scope principia_nat0_fast_scope.
#[global]
Delimit Scope principia_nat0_fast_scope with nat0_fast.
Declare Scope principia_nat_fast_decimal_scope.
#[global]
Delimit Scope principia_nat_fast_decimal_scope with nat_fast_decimal.
Declare Scope principia_nat0_fast_decimal_scope.
#[global]
Delimit Scope principia_nat0_fast_decimal_scope with nat0_fast_decimal.

Declare Scope principia_bin_signed_scope.
#[global]
Delimit Scope principia_bin_signed_scope with b.

Declare Scope principia_rational_fast_scope.
#[global]
Delimit Scope principia_rational_fast_scope with q_fast.

(* The order of [Date], delimited but not opened, so that its [<] and the
  numbers' [<] can share a file: [(x1 < x2)%date]. *)
Declare Scope principia_date_scope.
#[global]
Delimit Scope principia_date_scope with date.

(* The order of [Time], delimited but not opened, as [Date]'s is:
  [(x1 < x2)%time]. *)
Declare Scope principia_time_scope.
#[global]
Delimit Scope principia_time_scope with time.

(* The order of [Time.Unix], delimited but not opened: [(u1 < u2)%unix]. *)
Declare Scope principia_unix_scope.
#[global]
Delimit Scope principia_unix_scope with unix.

(* The order of any [Lattice], delimited but not opened: [(a [= b)%lattice]. *)
Declare Scope principia_lattice_scope.
#[global]
Delimit Scope principia_lattice_scope with lattice.

(* The Hoare triples of [Imp]: [({{ p }} c {{ q }})%imp]. *)
Declare Scope principia_imp_scope.
#[global]
Delimit Scope principia_imp_scope with imp.

(* The triples and assertions of [Imp.Pointer]: [({{ p }} c {{ q }})%imp_pointer],
 * [(p ** q)%imp_pointer].
 *)
Declare Scope principia_imp_pointer_scope.
#[global]
Delimit Scope principia_imp_pointer_scope with imp_pointer.

(* Precedence follows the textbook order, [~] tightest and [->] loosest with
  [forsome] beyond them, so a formula reads without parentheses; [_\/_] sits
  between [/\] and [\/] as [\xor] sits between [\and] and [\or], and [\not] is to
  that boolean row what [~] is to this one, below all of it. *)
#[global]
Reserved Notation "x -> y"
  (at level 99, right associativity, y at level 200).
#[global]
Reserved Notation "x = y"
  (at level 70, no associativity).
#[global]
Reserved Notation "x < y"
  (at level 70, no associativity).
#[global]
Reserved Notation "x <= y"
  (at level 70, no associativity).
#[global]
Reserved Notation "x > y"
  (at level 70, no associativity).
#[global]
Reserved Notation "x >= y"
  (at level 70, no associativity).
(* The tests of [Comparable] and [Ordered], answering a [Bool] or a
 * [Comparison], beside the propositions [=], [<] and [<=].
 *)
#[global]
Reserved Notation "x == y"
  (at level 70, no associativity).
#[global]
Reserved Notation "x =/= y"
  (at level 70, no associativity).
#[global]
Reserved Notation "x <=> y"
  (at level 70, no associativity).
#[global]
Reserved Notation "x \precedes y"
  (at level 70, no associativity).
#[global]
Reserved Notation "x \precedes_or_equal_to y"
  (at level 70, no associativity).
#[global]
Reserved Notation "x \succeeds y"
  (at level 70, no associativity).
#[global]
Reserved Notation "x \succeeds_or_equal_to y"
  (at level 70, no associativity).
(* The ASCII spelling of the information order's square [<=]. *)
#[global]
Reserved Notation "x [= y"
  (at level 70, no associativity).
(* The ASCII spelling of the strict square order, the square [<]. *)
#[global]
Reserved Notation "x [[ y"
  (at level 70, no associativity).
#[global]
Reserved Notation "x /\ y"
  (at level 80, right associativity).
#[global]
Reserved Notation "x _\/_ y"
  (at level 82, right associativity).
#[global]
Reserved Notation "x \/ y"
  (at level 85, right associativity).
#[global]
Reserved Notation "x -/> y"
  (at level 90, no associativity).
(* The four junctions spelled by name, each at the level of its symbol. *)
#[global]
Reserved Notation "x \Conjunction y"
  (at level 80, right associativity).
#[global]
Reserved Notation "x \Sejunction y"
  (at level 82, right associativity).
#[global]
Reserved Notation "x \Disjunction y"
  (at level 85, right associativity).
#[global]
Reserved Notation "x \Abjunction y"
  (at level 90, no associativity).
#[global]
Reserved Notation "x <-> y"
  (at level 95, no associativity).
#[global]
Reserved Notation "x \Biconditional y"
  (at level 95, no associativity).
#[global]
Reserved Notation "~ x"
  (at level 75, right associativity).
(* [~] spelled by the name of its connective, as the junctions are, and by its start. *)
#[global]
Reserved Notation "\Negation x"
  (at level 75, right associativity).
#[global]
Reserved Notation "\neg x"
  (at level 75, right associativity).
#[global]
Reserved Notation "x ^ y"
  (at level 30, right associativity).
(* Each word of the arithmetic stands at the level of its symbol. *)
#[global]
Reserved Notation "x \pow y"
  (at level 30, right associativity).
(* The words of the gates, from the one that binds tightest: [\not]; [\and] and [\nand];
 * [\xor] and [\xnor]; [\or] and [\nor].
 *)
#[global]
Reserved Notation "\not b"
  (at level 35, right associativity).
#[global]
Reserved Notation "x \and y"
  (at level 40, left associativity).
#[global]
Reserved Notation "x \nand y"
  (at level 40, left associativity).
#[global]
Reserved Notation "x \xor y"
  (at level 45, left associativity).
#[global]
Reserved Notation "x \xnor y"
  (at level 45, left associativity).
#[global]
Reserved Notation "x \or y"
  (at level 50, left associativity).
#[global]
Reserved Notation "x \nor y"
  (at level 50, left associativity).
(* The two implications stand below [\or] and above [=], as [-/>] and
 * [->] stand below [\/] for propositions: [a \and b \implies c = true] is
 * [((a \and b) \implies c) = true].
 *)
#[global]
Reserved Notation "x \nimplies y"
  (at level 56, no associativity).
#[global]
Reserved Notation "x \implies y"
  (at level 58, right associativity).
#[global]
Reserved Notation "x * y"
  (at level 40, left associativity).
#[global]
Reserved Notation "x \mul y"
  (at level 40, left associativity).
(* [x % y] is the scope delimiter's own syntax, so the quotient and the
 * remainder both carry a dot.
 *)
#[global]
Reserved Notation "x /. y"
  (at level 40, left associativity).
#[global]
Reserved Notation "x \div y"
  (at level 40, left associativity).
#[global]
Reserved Notation "x %. y"
  (at level 40, left associativity).
#[global]
Reserved Notation "x \modulo y"
  (at level 40, left associativity).
#[global]
Reserved Notation "x + y"
  (at level 50, left associativity).
#[global]
Reserved Notation "x \add y"
  (at level 50, left associativity).
(* The infix [-] shares its symbol with the prefix [- x] at level 35, which
 * binds tighter than the infix.
 *)
#[global]
Reserved Notation "x - y"
  (at level 50, left associativity).
#[global]
Reserved Notation "x \sub y"
  (at level 50, left associativity).
#[global]
Reserved Notation "- x"
  (at level 35, right associativity).
#[global]
Reserved Notation "\negate x"
  (at level 35, right associativity).
#[global]
Reserved Notation "x ++ y"
  (at level 60, right associativity).
(* One more and one less, binding as [\not] does. *)
#[global]
Reserved Notation "\increment n"
  (at level 35, right associativity).
#[global]
Reserved Notation "\decrement n"
  (at level 35, right associativity).
#[global]
Reserved Notation "a :: l"
  (at level 60, right associativity).
#[global]
Reserved Notation "a \in c"
  (at level 70, no associativity).
#[global]
Reserved Notation "c \ni a"
  (at level 70, no associativity).
#[global]
Reserved Notation "a \notin c"
  (at level 70, no associativity).
#[global]
Reserved Notation "c \notni a"
  (at level 70, no associativity).
#[global]
Reserved Notation "s \included_in t"
  (at level 70, no associativity).
#[global]
Reserved Notation "t \includes s"
  (at level 70, no associativity).
#[global]
Reserved Notation "a \product b"
  (at level 55, left associativity).
#[global]
Reserved Notation "k \mapsto v"
  (at level 55, left associativity).
#[global]
Reserved Notation "k \assignment v"
  (at level 55, left associativity).
#[warnings="-postfix-notation-not-level-1"]
#[global]
Reserved Notation "a \coproduct '_'"
  (at level 55, left associativity).
#[global]
Reserved Notation "'_' \coproduct b"
  (at level 55, left associativity).
#[global]
Reserved Notation "A \Product B"
  (at level 40, left associativity).
#[global]
Reserved Notation "K \Assignment V"
  (at level 40, left associativity).
#[global]
Reserved Notation "A \Coproduct B"
  (at level 50, left associativity).

(* The syllogisms written as terms, so that one may stand where its
 * conclusion is wanted and nest inside another. Their meanings belong to
 * [Core.Tactic.Syllogism], beside the tactics that carry the same names; only
 * the levels are fixed here, as every other level is.
 *)
#[global]
Reserved Notation "'hs' Hab , Hbc"
  (at level 10, Hab at next level, Hbc at next level).
#[global]
Reserved Notation "'hypothetical' 'syllogism' Hab , Hbc"
  (at level 10, Hab at next level, Hbc at next level).
#[global]
Reserved Notation "'barbara' Hmp , Hsm"
  (at level 10, Hmp at next level, Hsm at next level).

(* The modi written as terms, for the same reason and at the same level.
 * Their meanings belong to [Core.Tactic.Modus].
 *)
#[global]
Reserved Notation "'modus' 'ponens' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
#[global]
Reserved Notation "'modus' 'ponendo' 'ponens' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
#[global]
Reserved Notation "'modus' 'tollens' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
#[global]
Reserved Notation "'modus' 'tollendo' 'tollens' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
#[global]
Reserved Notation "'modus' 'tollendo' 'ponens' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
#[global]
Reserved Notation "'modus' 'ponendo' 'tollens' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
#[global]
Reserved Notation "'modus' 'aequans' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).

(* Double and triple negation written as terms, for the same reason and at the
 * same level. [dni] and [tnr] mean what [Core.Tactic.DNI] and [Core.Tactic.TNR] say,
 * [dne] what [Axioms.DNE] says.
 *)
#[global]
Reserved Notation "'dni' H"
  (at level 10, H at next level).
#[global]
Reserved Notation "'tnr' H"
  (at level 10, H at next level).
#[global]
Reserved Notation "'dne' H"
  (at level 10, H at next level).

(* De Morgan written as a term, for the same reason and at the same level.
 * Its meaning belongs to [Core.Tactic.DE_MORGAN].
 *)
#[global]
Reserved Notation "'de' 'morgan' H"
  (at level 10, H at next level).

(* The reflexivity, the symmetry, the transitivity and the congruence of [=]
 * written as terms, for the same reason and at the same level. Their meanings
 * belong to [Core.Tactic.REFL], [Core.Tactic.SYMM], [Core.Tactic.TRANS] and [Core.Tactic.CONGRU].
 *)
#[global]
Reserved Notation "'refl' X"
  (at level 10, X at next level).
#[global]
Reserved Notation "'symm' H"
  (at level 10, H at next level).
#[global]
Reserved Notation "'trans' H1 , H2"
  (at level 10, H1 at next level, H2 at next level).
#[global]
Reserved Notation "'congru' F , H"
  (at level 10, F at next level, H at next level).

(* The introduction of each junction written between its two proofs, at the
 * level of the junction's symbol, so that a proof groups as its type does:
 * [a \conj b \conj c] proves [A \Conjunction B \Conjunction C]. The meanings belong beside each
 * connective in [Core.Deduction], and the tactics [conj], [disj], [sej] and
 * [abj] to [Core.Tactic.Join]. [_] marks the side of a disjunction that comes
 * from the expected type.
 *)
#[global]
Reserved Notation "a \conj b"
  (at level 80, right associativity).
#[global]
Reserved Notation "a \sej b"
  (at level 82, right associativity).
#[warnings="-postfix-notation-not-level-1"]
#[global]
Reserved Notation "a \disj '_'"
  (at level 85, right associativity).
#[global]
Reserved Notation "'_' \disj b"
  (at level 85, right associativity).
#[global]
Reserved Notation "a \abj b"
  (at level 90, no associativity).
(* The introduction of [\Biconditional] in the same way, between its two directions. *)
#[global]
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
#[global]
Reserved Notation "'euclid' c"
  (at level 10, c at level 200).
#[global]
Reserved Notation "x = y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
#[global]
Reserved Notation "x < y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
#[global]
Reserved Notation "x <= y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
#[global]
Reserved Notation "x > y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
#[global]
Reserved Notation "x >= y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
#[global]
Reserved Notation "x [= y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
#[global]
Reserved Notation "x [[ y 'per' t"
  (at level 70, no associativity, t custom euclid_tail at level 100).
#[global]
Reserved Notation "x -> y 'per' t"
  (at level 99, right associativity, y at level 200, t custom euclid_tail at level 100).
#[global]
Reserved Notation "x <-> y 'per' t"
  (at level 95, no associativity, t custom euclid_tail at level 100).

(* [x binder] is what lets [x] be written with or without its type, and the
  [..] is what lets one [forsome] carry several of them. *)
#[global]
Reserved Notation "'forsome' x .. y , p"
  (at level 10, x binder, y binder, p at level 200).
(* [forall] and [forsome] spelled as words. *)
#[global]
Reserved Notation "\forall x .. y , p"
  (at level 10, x binder, y binder, p at level 200).
#[global]
Reserved Notation "\forsome x .. y , p"
  (at level 10, x binder, y binder, p at level 200).

(* The lambda as it is written on paper, [fun x . body], beside the
 * kernel's [fun x => body], which keeps working. It is declared here and
 * not beside a definition of its own, since the term it denotes is the
 * kernel's and belongs to no file of this tree. The [.] is what ends a
 * sentence for the lexer, but inside this rule the parser reads it as the
 * separator. It prints as well, so a goal shows what the source says.
 *)
#[global]
Notation "'fun' x .. y '.' body" := (fun x => .. (fun y => body) ..)
  (at level 10, x binder, y binder, body at level 200).

(* The lambda spelled as a word, [\fun x . body]; a goal still shows [fun x . body]. *)
#[global]
Notation "\fun x .. y . body" := (fun x => .. (fun y => body) ..)
  (at level 10, x binder, y binder, body at level 200, only parsing).

(* [forall], [Type] and [Prop] spelled as words; a goal still shows the kernel's forms. *)
#[global]
Notation "\forall x .. y , p" := (forall x, .. (forall y, p) ..) (only parsing)
  : principia_type_scope.
#[global]
Notation "\Universe" := Type (only parsing)
  : principia_type_scope.
#[global]
Notation "\Prop" := Prop (only parsing)
  : principia_type_scope.
