(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Text.All.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

Example coding_text_all_delivers_literal_byte
  : Literal.Byte
  := Literal.Byte.x41.

Example coding_text_all_delivers_literal_byte_conversion_section
  : forall (b : Byte), Byte.convert.from.literal.byte (Byte.convert.into.literal.byte b) = b
  := Byte.Law.conversion.literal.byte.section.

Example coding_text_all_delivers_literal_byte_conversion_retraction
  : forall (s : Literal.Byte), Byte.convert.into.literal.byte (Byte.convert.from.literal.byte s) = s
  := Byte.Law.conversion.literal.byte.retraction.

Example coding_text_all_delivers_literal_byte_conversion_mapping_section
  : forall (l : List Byte),
      List.map Byte.convert.from.literal.byte
        (List.map Byte.convert.into.literal.byte l)
      = l
  := Byte.Law.conversion.literal.byte.mapping.section.

Example coding_text_all_computes_literal_byte_convert_into_byte
  : Byte.convert.from.literal.byte Literal.Byte.x41 = 0x41%byte
  := Identity.reflexivity _.

Example coding_text_all_computes_literal_byte_convert_from_byte
  : Byte.convert.into.literal.byte 0xc3%byte = Literal.Byte.xc3
  := Identity.reflexivity _.

Example coding_text_all_computes_literal_byte_ends
  : Byte.convert.from.literal.byte Literal.Byte.x00 = Byte.Zero
    /\ Byte.convert.into.literal.byte 0xff%byte = Literal.Byte.xff
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_ascii
  : Ascii
  := "A"%ac.

Example coding_text_all_delivers_ascii_conversion_retraction
  : forall (b : Byte), Ascii.convert.into.byte (Ascii.convert.from.byte b) = b
  := Ascii.Law.conversion.byte.retraction.

Example coding_text_all_delivers_ascii_conversion_section
  : forall (c : Ascii), Ascii.convert.from.byte (Ascii.convert.into.byte c) = c
  := Ascii.Law.conversion.byte.section.

Example coding_text_all_delivers_ascii_literal_bytes_section
  : forall (c : Ascii),
      Ascii.convert.from.literal.bytes (Ascii.convert.into.literal.bytes c)
      = Some c
  := Ascii.Law.conversion.literal.bytes.section.

Example coding_text_all_reads_ascii_literal
  : Ascii.convert.into.byte "A"%ac = 0x41%byte
  := Identity.reflexivity _.

Example coding_text_all_binds_ascii_scope
  : Ascii.convert.into.byte "z" = 0x7a%byte
  := Identity.reflexivity _.

Example coding_text_all_reads_ascii_literal_quote
  : Ascii.convert.into.byte """"%ac = 0x22%byte
  := Identity.reflexivity _.

Fail Example coding_text_all_refuses_ascii_literal_empty
  : Ascii
  := ""%ac.

Fail Example coding_text_all_refuses_ascii_literal_long
  : Ascii
  := "ab"%ac.

Example coding_text_all_decodes_ascii_latin1
  : Ascii.convert.from.literal.bytes (Literal.Byte.xc3 :: Literal.Byte.xa9 :: [])%list
    = Some (Ascii.convert.from.byte 0xe9%byte)
  := Identity.reflexivity _.

Example coding_text_all_encodes_ascii_latin1
  : Ascii.convert.into.literal.bytes (Ascii.convert.from.byte 0xe9%byte)
    = (Literal.Byte.xc3 :: Literal.Byte.xa9 :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_refuses_ascii_beyond_latin1
  : Ascii.convert.from.literal.bytes
    (Literal.Byte.xe2 :: Literal.Byte.x82 :: Literal.Byte.xac :: [])%list
    = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_ascii_malformed
  : Ascii.convert.from.literal.bytes (Literal.Byte.xc3 :: Literal.Byte.x41 :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_delivers_ascii_conversion_u8_injectivity
  : forall (x : Ascii) (y : Ascii), Ascii.convert.into.u8 x = Ascii.convert.into.u8 y -> x = y
  := @Ascii.Law.conversion.u8.injectivity.

Example coding_text_all_delivers_ascii_order_transitivity
  : forall (x : Ascii) (y : Ascii) (z : Ascii), (x < y)%ac -> (y < z)%ac -> (x < z)%ac
  := @Ascii.Law.order.strict.transitivity.

Example coding_text_all_delivers_ascii_order_strict_reflection
  : forall (x : Ascii) (y : Ascii), Ascii.precedes x y = true <-> (x < y)%ac
  := Ascii.Law.order.strict.reflection.

Example coding_text_all_delivers_ascii_equality_reflection
  : forall (x : Ascii) (y : Ascii), Ascii.equal_to x y = true <-> x = y
  := Ascii.Law.equality.reflection.

Example coding_text_all_delivers_ascii_ordered
  : forall (x : Ascii) (y : Ascii), (x < y)%ac \/ x = y \/ (y < x)%ac
  := Ordered.trichotomy.

Example coding_text_all_computes_ascii_convert_into_u8
  : Ascii.convert.into.u8 "A"%ac = U8.convert.from.bits 0x41%byte
  := Identity.reflexivity _.

Example coding_text_all_computes_ascii_compare
  : (<=>) "A"%ac "a"%ac = Comparison.Less
    /\ (<=>) "a"%ac "a"%ac = Comparison.Equal
    /\ (<=>) "b"%ac "a"%ac = Comparison.Greater
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example coding_text_all_computes_ascii_min
  : (\min) "z"%ac "0"%ac = "0"%ac
  := Identity.reflexivity _.

Example coding_text_all_delivers_ascii_digit_specification
  : forall (c : Ascii),
      Ascii.test.digit c = true
      <-> (Ascii.convert.from.byte 0x30%byte <= c /\ c <= Ascii.convert.from.byte 0x39%byte)%ac
  := Ascii.Law.classification.digit.specification.

Example coding_text_all_delivers_ascii_upper_specification
  : forall (c : Ascii),
      Ascii.test.en.upper c = true
      <-> (Ascii.convert.from.byte 0x41%byte <= c /\ c <= Ascii.convert.from.byte 0x5a%byte)%ac
  := Ascii.Law.classification.upper.specification.

Example coding_text_all_delivers_ascii_lower_specification
  : forall (c : Ascii),
      Ascii.test.en.lower c = true
      <-> (Ascii.convert.from.byte 0x61%byte <= c /\ c <= Ascii.convert.from.byte 0x7a%byte)%ac
  := Ascii.Law.classification.lower.specification.

Example coding_text_all_delivers_ascii_letter_specification
  : forall (c : Ascii),
      Ascii.test.en.letter c = true <-> Ascii.test.en.upper c = true \/ Ascii.test.en.lower c = true
  := Ascii.Law.classification.letter.specification.

Example coding_text_all_delivers_ascii_whitespace_specification
  : forall (c : Ascii),
      Ascii.test.whitespace c = true
      <-> c = Ascii.convert.from.byte 0x20%byte
          \/ (Ascii.convert.from.byte 0x09%byte <= c /\ c <= Ascii.convert.from.byte 0x0d%byte)%ac
  := Ascii.Law.classification.whitespace.specification.

Example coding_text_all_delivers_ascii_exclusion
  : forall (c : Ascii), (Ascii.test.en.upper c) \and (Ascii.test.en.lower c) = false
  := Ascii.Law.classification.exclusion.

Example coding_text_all_delivers_ascii_casing_en_upper_invariance
  : forall (c : Ascii), Ascii.test.en.lower c = false -> Ascii.case.en.upper c = c
  := Ascii.Law.casing.en.upper.invariance.

Example coding_text_all_delivers_ascii_casing_en_upper_idempotence
  : forall (c : Ascii), Ascii.case.en.upper (Ascii.case.en.upper c) = Ascii.case.en.upper c
  := Ascii.Law.casing.en.upper.idempotence.

Example coding_text_all_delivers_ascii_casing_en_upper_absorption
  : forall (c : Ascii), Ascii.case.en.upper (Ascii.case.en.lower c) = Ascii.case.en.upper c
  := Ascii.Law.casing.en.upper.absorption.

Example coding_text_all_delivers_ascii_casing_en_upper_inversion
  : forall (c : Ascii),
      Ascii.test.en.upper c = true
      -> Ascii.case.en.upper (Ascii.case.en.lower c) = c
  := Ascii.Law.casing.en.upper.inversion.lower.

Example coding_text_all_delivers_ascii_casing_en_lower_invariance
  : forall (c : Ascii), Ascii.test.en.upper c = false -> Ascii.case.en.lower c = c
  := Ascii.Law.casing.en.lower.invariance.

Example coding_text_all_delivers_ascii_casing_en_lower_idempotence
  : forall (c : Ascii), Ascii.case.en.lower (Ascii.case.en.lower c) = Ascii.case.en.lower c
  := Ascii.Law.casing.en.lower.idempotence.

Example coding_text_all_delivers_ascii_casing_en_lower_absorption
  : forall (c : Ascii), Ascii.case.en.lower (Ascii.case.en.upper c) = Ascii.case.en.lower c
  := Ascii.Law.casing.en.lower.absorption.

Example coding_text_all_delivers_ascii_casing_en_lower_inversion
  : forall (c : Ascii),
      Ascii.test.en.lower c = true
      -> Ascii.case.en.lower (Ascii.case.en.upper c) = c
  := Ascii.Law.casing.en.lower.inversion.upper.

Example coding_text_all_computes_ascii_classes
  : Ascii.test.digit "7"%ac = true
    /\ Ascii.test.digit "a"%ac = false
    /\ Ascii.test.whitespace " "%ac = true
    /\ Ascii.test.whitespace (Ascii.convert.from.byte 0x0a%byte) = true
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example coding_text_all_computes_ascii_latin1_letter
  : Ascii.test.en.letter (Ascii.convert.from.byte 0xe9%byte) = false
    /\ Ascii.case.en.upper (Ascii.convert.from.byte 0xe9%byte) = Ascii.convert.from.byte 0xe9%byte
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_computes_ascii_case
  : Ascii.case.en.upper "a"%ac = "A"%ac
    /\ Ascii.case.en.upper "A"%ac = "A"%ac
    /\ Ascii.case.en.upper "1"%ac = "1"%ac
    /\ Ascii.case.en.lower "Q"%ac = "q"%ac
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example coding_text_all_delivers_ascii_string
  : Ascii.String
  := "abc"%a.

Example coding_text_all_delivers_ascii_string_conversion_retraction
  : forall (l : List Ascii), Ascii.String.convert.into.list (Ascii.String.convert.from.list l) = l
  := Ascii.String.Law.conversion.list.retraction.

Example coding_text_all_delivers_ascii_string_conversion_section
  : forall (s : Ascii.String), Ascii.String.convert.from.list (Ascii.String.convert.into.list s) = s
  := Ascii.String.Law.conversion.list.section.

Example coding_text_all_delivers_ascii_string_literal_bytes_section
  : forall (s : Ascii.String),
      Ascii.String.convert.from.literal.bytes
        (Ascii.String.convert.into.literal.bytes s)
      = Some s
  := Ascii.String.Law.conversion.literal.bytes.section.

Example coding_text_all_delivers_ascii_string_literal_bytes_case_base
  : Ascii.String.list.from.literal.bytes []%list = Some []%list
  := Ascii.String.Law.conversion.literal.bytes.case.base.

Example coding_text_all_delivers_ascii_string_literal_bytes_case_recurrence
  : forall (s : Literal.Byte) (rest : List Literal.Byte),
      Ascii.String.list.from.literal.bytes (s :: rest)%list
      = match Ascii.convert.from.literal.bytes (s :: [])%list with
        | Some c => Option.map (List.Cons c) (Ascii.String.list.from.literal.bytes rest)
        | None =>
            match rest with
            | List.Nil => None
            | List.Cons s2 rest' =>
                match Ascii.convert.from.literal.bytes (s :: s2 :: [])%list with
                | Some c => Option.map (List.Cons c) (Ascii.String.list.from.literal.bytes rest')
                | None => None
                end
            end
        end
  := Ascii.String.Law.conversion.literal.bytes.case.recurrence.

Example coding_text_all_computes_ascii_string_convert_from_dec
  : Ascii.String.convert.from.dec (Nat0.Fast.convert.into.dec 1100%nat0_fast) = "12"%a
    /\ Ascii.String.convert.from.dec (Nat0.Fast.convert.into.dec 0%nat0_fast) = "0"%a
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_ascii_string_conversion_dec_injectivity
  : forall {d1 : Literal.DEC.Unsigned} {d2 : Literal.DEC.Unsigned},
      Ascii.String.convert.from.dec d1 = Ascii.String.convert.from.dec d2 -> d1 = d2
  := @Ascii.String.Law.conversion.dec.injectivity.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_base
  : Ascii.String.convert.into.list (Ascii.String.convert.from.dec Literal.DEC.Unsigned.End)
    = []%list
  := Ascii.String.Law.conversion.dec.case.base.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_zero
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.convert.into.list (Ascii.String.convert.from.dec (Literal.DEC.Unsigned.Zero d))
      = (Ascii.convert.from.byte 0x30%byte
          :: Ascii.String.convert.into.list (Ascii.String.convert.from.dec d))%list
  := Ascii.String.Law.conversion.dec.case.recurrence.zero.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_one
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.convert.into.list (Ascii.String.convert.from.dec (Literal.DEC.Unsigned.One d))
      = (Ascii.convert.from.byte 0x31%byte
          :: Ascii.String.convert.into.list (Ascii.String.convert.from.dec d))%list
  := Ascii.String.Law.conversion.dec.case.recurrence.one.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_two
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.convert.into.list (Ascii.String.convert.from.dec (Literal.DEC.Unsigned.Two d))
      = (Ascii.convert.from.byte 0x32%byte
          :: Ascii.String.convert.into.list (Ascii.String.convert.from.dec d))%list
  := Ascii.String.Law.conversion.dec.case.recurrence.two.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_three
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.convert.into.list (Ascii.String.convert.from.dec (Literal.DEC.Unsigned.Three d))
      = (Ascii.convert.from.byte 0x33%byte
          :: Ascii.String.convert.into.list (Ascii.String.convert.from.dec d))%list
  := Ascii.String.Law.conversion.dec.case.recurrence.three.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_four
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.convert.into.list (Ascii.String.convert.from.dec (Literal.DEC.Unsigned.Four d))
      = (Ascii.convert.from.byte 0x34%byte
          :: Ascii.String.convert.into.list (Ascii.String.convert.from.dec d))%list
  := Ascii.String.Law.conversion.dec.case.recurrence.four.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_five
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.convert.into.list (Ascii.String.convert.from.dec (Literal.DEC.Unsigned.Five d))
      = (Ascii.convert.from.byte 0x35%byte
          :: Ascii.String.convert.into.list (Ascii.String.convert.from.dec d))%list
  := Ascii.String.Law.conversion.dec.case.recurrence.five.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_six
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.convert.into.list (Ascii.String.convert.from.dec (Literal.DEC.Unsigned.Six d))
      = (Ascii.convert.from.byte 0x36%byte
          :: Ascii.String.convert.into.list (Ascii.String.convert.from.dec d))%list
  := Ascii.String.Law.conversion.dec.case.recurrence.six.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_seven
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.convert.into.list (Ascii.String.convert.from.dec (Literal.DEC.Unsigned.Seven d))
      = (Ascii.convert.from.byte 0x37%byte
          :: Ascii.String.convert.into.list (Ascii.String.convert.from.dec d))%list
  := Ascii.String.Law.conversion.dec.case.recurrence.seven.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_eight
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.convert.into.list (Ascii.String.convert.from.dec (Literal.DEC.Unsigned.Eight d))
      = (Ascii.convert.from.byte 0x38%byte
          :: Ascii.String.convert.into.list (Ascii.String.convert.from.dec d))%list
  := Ascii.String.Law.conversion.dec.case.recurrence.eight.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_nine
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.convert.into.list (Ascii.String.convert.from.dec (Literal.DEC.Unsigned.Nine d))
      = (Ascii.convert.from.byte 0x39%byte
          :: Ascii.String.convert.into.list (Ascii.String.convert.from.dec d))%list
  := Ascii.String.Law.conversion.dec.case.recurrence.nine.

Example coding_text_all_delivers_ascii_string_concatenation_associativity
  : forall (s : Ascii.String) (t : Ascii.String) (u : Ascii.String),
    ((s ++ t) ++ u = s ++ (t ++ u))%a
  := Ascii.String.Law.concatenation.associativity.

Example coding_text_all_delivers_ascii_string_concatenation_identity
  : forall (s : Ascii.String), ((Ascii.String.empty ++ s = s) /\ (s ++ Ascii.String.empty = s))%a
  := Ascii.String.Law.concatenation.identity.

Example coding_text_all_delivers_ascii_string_length_additivity
  : forall (s : Ascii.String) (t : Ascii.String),
      Ascii.String.length (s ++ t)%a = (Ascii.String.length s + Ascii.String.length t)%nat0_fast
  := Ascii.String.Law.length.additivity.over.concatenation.

Example coding_text_all_delivers_ascii_string_contains
  : forall (c : Ascii) (s : Ascii.String),
      Ascii.String.Contains c s = List.Contains c (Ascii.String.convert.into.list s)
  := fun (c : Ascii) (s : Ascii.String) .
      Identity.reflexivity (List.Contains c (Ascii.String.convert.into.list s)).

Example coding_text_all_delivers_ascii_string_sized
  : forall (s : Ascii.String), Sized.cardinality s = Ascii.String.length s
  := fun (s : Ascii.String) . Identity.reflexivity (Ascii.String.length s).

Example coding_text_all_delivers_ascii_string_container
  : forall (c : Ascii) (s : Ascii.String), Container.Contains c s = Ascii.String.Contains c s
  := fun (c : Ascii) (s : Ascii.String) . Identity.reflexivity (Ascii.String.Contains c s).

Example coding_text_all_computes_ascii_string_iterable
  : List.convert.from.iterator (Iterable.seed "ab"%a) = ("a"%ac :: "b"%ac :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_delivers_ascii_string_iteration_specification
  : forall (s : Ascii.String),
      List.convert.from.iterator (Iterable.seed s) = Ascii.String.convert.into.list s
  := Ascii.String.Law.iteration.specification.

Example coding_text_all_delivers_ascii_string_membership_notation
  : "b"%ac \in "abc"%a.
Proof.
  unfold Container.Contains, Ascii_String_container, Ascii.String.Contains in |- *.
  simpl.
  ipso (_ \disj ((refl "b"%ac) \disj _)).
Qed.

Example coding_text_all_delivers_ascii_string_casing_en_upper_length
  : forall (s : Ascii.String),
      Ascii.String.length (Ascii.String.case.en.upper s)
      = Ascii.String.length s
  := Ascii.String.Law.casing.en.upper.preservation.length.

Example coding_text_all_delivers_ascii_string_casing_en_upper_distributivity
  : forall (s : Ascii.String) (t : Ascii.String),
      (Ascii.String.case.en.upper (s ++ t)
      = Ascii.String.case.en.upper s ++ Ascii.String.case.en.upper t)%a
  := Ascii.String.Law.casing.en.upper.distributivity.over.concatenation.

Example coding_text_all_delivers_ascii_string_casing_en_lower_length
  : forall (s : Ascii.String),
      Ascii.String.length (Ascii.String.case.en.lower s)
      = Ascii.String.length s
  := Ascii.String.Law.casing.en.lower.preservation.length.

Example coding_text_all_delivers_ascii_string_casing_en_lower_distributivity
  : forall (s : Ascii.String) (t : Ascii.String),
      (Ascii.String.case.en.lower (s ++ t)
      = Ascii.String.case.en.lower s ++ Ascii.String.case.en.lower t)%a
  := Ascii.String.Law.casing.en.lower.distributivity.over.concatenation.

Example coding_text_all_computes_ascii_string_case
  : Ascii.String.case.en.upper "Hello, World"%a = "HELLO, WORLD"%a
    /\ Ascii.String.case.en.lower "Hello, World"%a = "hello, world"%a
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_ascii_string_indexing_specification
  : forall (s : Ascii.String) (i : Nat0.Fast),
      (forsome (c : Ascii), Ascii.String.get s i = Some c) <-> (i < Ascii.String.length s)%nat0_fast
  := Ascii.String.Law.indexing.specification.

Example coding_text_all_delivers_ascii_string_indexing_left
  : forall (s : Ascii.String) (t : Ascii.String) (i : Nat0.Fast),
      (i < Ascii.String.length s)%nat0_fast -> Ascii.String.get (s ++ t)%a i = Ascii.String.get s i
  := Ascii.String.Law.indexing.left.invariance.

Example coding_text_all_delivers_ascii_string_indexing_right
  : forall (s : Ascii.String) (t : Ascii.String) (i : Nat0.Fast),
      Ascii.String.get (s ++ t)%a (Ascii.String.length s + i)%nat0_fast = Ascii.String.get t i
  := Ascii.String.Law.indexing.right.translation.

Example coding_text_all_delivers_ascii_string_substring_identity
  : forall (s : Ascii.String), Ascii.String.substring s Nat0.Fast.Zero (Ascii.String.length s) = s
  := Ascii.String.Law.substring.identity.

Example coding_text_all_delivers_ascii_string_substring_length
  : forall (s : Ascii.String) (start : Nat0.Fast) (len : Nat0.Fast),
      Ascii.String.length (Ascii.String.substring s start len)
      = \min len (Nat0.Fast.sub.saturating (Ascii.String.length s) start)
  := Ascii.String.Law.substring.length.

Example coding_text_all_computes_ascii_string_get
  : Ascii.String.get "abc"%a 1%nat0_fast_decimal = Some "b"%ac
    /\ Ascii.String.get "abc"%a 3%nat0_fast_decimal = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_ascii_string_order_transitivity
  : forall (s : Ascii.String) (t : Ascii.String) (u : Ascii.String), (s < t -> t < u -> s < u)%a
  := @Ascii.String.Law.order.strict.transitivity.

Example coding_text_all_delivers_ascii_string_order_strict_reflection
  : forall (s : Ascii.String) (t : Ascii.String), Ascii.String.precedes s t = true <-> (s < t)%a
  := Ascii.String.Law.order.strict.reflection.

Example coding_text_all_delivers_ascii_string_equality_reflection
  : forall (s : Ascii.String) (t : Ascii.String), Ascii.String.equal_to s t = true <-> s = t
  := Ascii.String.Law.equality.reflection.

Example coding_text_all_delivers_ascii_string_ordered
  : forall (s : Ascii.String) (t : Ascii.String),
      (s < t \/ s = t \/ t < s)%a
  := Ordered.trichotomy.

Example coding_text_all_computes_ascii_string_compare
  : (<=>) "Apple"%a "apple"%a = Comparison.Less
    /\ (<=>) "apple"%a "apply"%a = Comparison.Less
    /\ (<=>) "app"%a "apple"%a = Comparison.Less
    /\ (<=>) "apple"%a "apple"%a = Comparison.Equal
    /\ (<=>) "b"%a "apple"%a = Comparison.Greater
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj
          ((Identity.reflexivity _) \conj (Identity.reflexivity _)))).

Example coding_text_all_computes_ascii_string_min
  : (\min) "pear"%a "peach"%a = "peach"%a
  := Identity.reflexivity _.

Example coding_text_all_computes_ascii_string_substring
  : Ascii.String.substring "Hello, World"%a 7%nat0_fast_decimal 5%nat0_fast_decimal = "World"%a
    /\ Ascii.String.substring "abc"%a 2%nat0_fast_decimal 5%nat0_fast_decimal = "c"%a
    /\ Ascii.String.substring "abc"%a 5%nat0_fast_decimal 1%nat0_fast_decimal = ""%a
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example coding_text_all_reads_ascii_string_literal
  : Ascii.String.convert.into.list "ab"%a = ("a"%ac :: "b"%ac :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_reads_ascii_string_literal_empty
  : ""%a = Ascii.String.empty
  := Identity.reflexivity _.

Example coding_text_all_reads_ascii_string_literal_quote
  : Ascii.String.convert.into.list "a""b"%a = ("a"%ac :: """"%ac :: "b"%ac :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_binds_ascii_string_scope
  : Ascii.String.length "four" = 4%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_text_all_computes_ascii_string_concatenation
  : ("ab" ++ "c")%a = "abc"%a
  := Identity.reflexivity _.

Example coding_text_all_decodes_ascii_string_latin1
  : Ascii.String.convert.from.literal.bytes
      (Literal.Byte.x68 :: Literal.Byte.xc3 :: Literal.Byte.xa9 :: Literal.Byte.x21 :: [])%list
    = Some
      (Ascii.String.convert.from.list
        ("h"%ac :: Ascii.convert.from.byte 0xe9%byte :: "!"%ac :: [])%list)
  := Identity.reflexivity _.

Example coding_text_all_encodes_ascii_string_latin1
  : Ascii.String.convert.into.literal.bytes
    (Ascii.String.convert.from.list ("h"%ac :: Ascii.convert.from.byte 0xe9%byte :: [])%list)
    = (Literal.Byte.x68 :: Literal.Byte.xc3 :: Literal.Byte.xa9 :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_refuses_ascii_string_beyond_latin1
  : Ascii.String.convert.from.literal.bytes
      (Literal.Byte.x61 :: Literal.Byte.xe2 :: Literal.Byte.x82 :: Literal.Byte.xac :: [])%list
    = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_ascii_string_truncated
  : Ascii.String.convert.from.literal.bytes (Literal.Byte.x61 :: Literal.Byte.xc3 :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8
  : Utf8
  := "A"%utf8c.

Example coding_text_all_delivers_utf8_bytes_section
  : forall (c : Utf8), Utf8.convert.from.bytes (Utf8.convert.into.bytes c) = Some c
  := Utf8.Law.conversion.bytes.section.

Example coding_text_all_delivers_utf8_bytes_inversion
  : forall (l : List Byte) (c : Utf8),
      Utf8.convert.from.bytes l = Some c
      -> Utf8.convert.into.bytes c = l
  := Utf8.Law.conversion.bytes.inversion.

Example coding_text_all_delivers_utf8_bytes_injectivity
  : forall (c : Utf8) (d : Utf8), Utf8.convert.into.bytes c = Utf8.convert.into.bytes d -> c = d
  := @Utf8.Law.conversion.bytes.injectivity.

Example coding_text_all_delivers_utf8_literal_bytes_section
  : forall (c : Utf8), Utf8.convert.from.literal.bytes (Utf8.convert.into.literal.bytes c) = Some c
  := Utf8.Law.conversion.literal.bytes.section.

Example coding_text_all_reads_utf8_literal
  : Utf8.convert.into.bytes "A"%utf8c = (0x41%byte :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_binds_utf8_scope
  : Utf8.convert.into.bytes "z" = (0x7a%byte :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_reads_utf8_literal_quote
  : Utf8.convert.into.bytes """"%utf8c = (0x22%byte :: [])%list
  := Identity.reflexivity _.

Fail Example coding_text_all_refuses_utf8_literal_empty
  : Utf8
  := ""%utf8c.

Fail Example coding_text_all_refuses_utf8_literal_long
  : Utf8
  := "ab"%utf8c.

Fail Example coding_text_all_refuses_utf8_overlong_value
  : Utf8
  := Utf8.TwoBytes 0xc0%byte 0x80%byte \verum.

Example coding_text_all_decodes_utf8_two_bytes
  : Utf8.convert.from.bytes (0xc3%byte :: 0xa9%byte :: [])%list
    = Some (Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum)
  := Identity.reflexivity _.

Example coding_text_all_decodes_utf8_three_bytes
  : Utf8.convert.from.bytes (0xe2%byte :: 0x82%byte :: 0xac%byte :: [])%list
    = Some (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum)
  := Identity.reflexivity _.

Example coding_text_all_decodes_utf8_four_bytes
  : Utf8.convert.from.bytes (0xf0%byte :: 0x9f%byte :: 0x98%byte :: 0x80%byte :: [])%list
    = Some (Utf8.FourBytes 0xf0%byte 0x9f%byte 0x98%byte 0x80%byte \verum)
  := Identity.reflexivity _.

Example coding_text_all_decodes_utf8_last
  : Utf8.convert.from.bytes (0xf4%byte :: 0x8f%byte :: 0xbf%byte :: 0xbf%byte :: [])%list
    = Some (Utf8.FourBytes 0xf4%byte 0x8f%byte 0xbf%byte 0xbf%byte \verum)
  := Identity.reflexivity _.

Example coding_text_all_decodes_utf8_literal_bytes
  : Utf8.convert.from.literal.bytes
    (Literal.Byte.xe2 :: Literal.Byte.x82 :: Literal.Byte.xac :: [])%list
    = Some (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum)
  := Identity.reflexivity _.

Example coding_text_all_encodes_utf8_literal_bytes
  : Utf8.convert.into.literal.bytes (Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum)
    = (Literal.Byte.xc3 :: Literal.Byte.xa9 :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_overlong_two_bytes
  : Utf8.convert.from.bytes (0xc0%byte :: 0x80%byte :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_overlong_three_bytes
  : Utf8.convert.from.bytes (0xe0%byte :: 0x9f%byte :: 0xbf%byte :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_overlong_four_bytes
  : Utf8.convert.from.bytes (0xf0%byte :: 0x8f%byte :: 0xbf%byte :: 0xbf%byte :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_surrogate
  : Utf8.convert.from.bytes (0xed%byte :: 0xa0%byte :: 0x80%byte :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_beyond_last
  : Utf8.convert.from.bytes (0xf4%byte :: 0x90%byte :: 0x80%byte :: 0x80%byte :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_malformed
  : Utf8.convert.from.bytes (0xff%byte :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_lone_tail
  : Utf8.convert.from.bytes (0x80%byte :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_truncated
  : Utf8.convert.from.bytes (0xe2%byte :: 0x82%byte :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_two_characters
  : Utf8.convert.from.bytes (0x41%byte :: 0x42%byte :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8_string
  : Utf8.String
  := "abc"%utf8.

Example coding_text_all_delivers_utf8_string_conversion_retraction
  : forall (l : List Utf8), Utf8.String.convert.into.list (Utf8.String.convert.from.list l) = l
  := Utf8.String.Law.conversion.list.retraction.

Example coding_text_all_delivers_utf8_string_conversion_section
  : forall (s : Utf8.String), Utf8.String.convert.from.list (Utf8.String.convert.into.list s) = s
  := Utf8.String.Law.conversion.list.section.

Example coding_text_all_delivers_utf8_string_bytes_section
  : forall (s : Utf8.String),
      Utf8.String.convert.from.bytes (Utf8.String.convert.into.bytes s)
      = Some s
  := Utf8.String.Law.conversion.bytes.section.

Example coding_text_all_delivers_utf8_string_bytes_injectivity
  : forall (s : Utf8.String) (t : Utf8.String),
      Utf8.String.convert.into.bytes s
      = Utf8.String.convert.into.bytes t
      -> s = t
  := @Utf8.String.Law.conversion.bytes.injectivity.

Example coding_text_all_delivers_utf8_string_bytes_case_base
  : Utf8.String.list.from.bytes []%list = Some []%list
  := Utf8.String.Law.conversion.bytes.case.base.

Example coding_text_all_delivers_utf8_string_bytes_case_recurrence
  : forall (x : Byte) (l1 : List Byte),
      Utf8.String.list.from.bytes (x :: l1)%list
      = match Utf8.convert.from.bytes (x :: [])%list with
        | Some c => Option.map (List.Cons c) (Utf8.String.list.from.bytes l1)
        | None =>
            match l1 with
            | List.Nil => None
            | List.Cons y l2 =>
                match Utf8.convert.from.bytes (x :: y :: [])%list with
                | Some c => Option.map (List.Cons c) (Utf8.String.list.from.bytes l2)
                | None =>
                    match l2 with
                    | List.Nil => None
                    | List.Cons z l3 =>
                        match Utf8.convert.from.bytes (x :: y :: z :: [])%list with
                        | Some c => Option.map (List.Cons c) (Utf8.String.list.from.bytes l3)
                        | None =>
                            match l3 with
                            | List.Nil => None
                            | List.Cons w l4 =>
                                match Utf8.convert.from.bytes (x :: y :: z :: w :: [])%list with
                                | Some c =>
                                    Option.map (List.Cons c) (Utf8.String.list.from.bytes l4)
                                | None => None
                                end
                            end
                        end
                    end
                end
            end
        end
  := Utf8.String.Law.conversion.bytes.case.recurrence.

Example coding_text_all_delivers_utf8_string_literal_bytes_section
  : forall (s : Utf8.String),
      Utf8.String.convert.from.literal.bytes
        (Utf8.String.convert.into.literal.bytes s)
      = Some s
  := Utf8.String.Law.conversion.literal.bytes.section.

Example coding_text_all_delivers_utf8_string_conversion_dec_injectivity
  : forall {d1 : Literal.DEC.Unsigned} {d2 : Literal.DEC.Unsigned},
      Utf8.String.convert.from.dec d1 = Utf8.String.convert.from.dec d2 -> d1 = d2
  := @Utf8.String.Law.conversion.dec.injectivity.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_base
  : Utf8.String.convert.into.list (Utf8.String.convert.from.dec Literal.DEC.Unsigned.End)
    = []%list
  := Utf8.String.Law.conversion.dec.case.base.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_zero
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Literal.DEC.Unsigned.Zero d))
      = ("0"%utf8c :: Utf8.String.convert.into.list (Utf8.String.convert.from.dec d))%list
  := Utf8.String.Law.conversion.dec.case.recurrence.zero.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_one
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Literal.DEC.Unsigned.One d))
      = ("1"%utf8c :: Utf8.String.convert.into.list (Utf8.String.convert.from.dec d))%list
  := Utf8.String.Law.conversion.dec.case.recurrence.one.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_two
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Literal.DEC.Unsigned.Two d))
      = ("2"%utf8c :: Utf8.String.convert.into.list (Utf8.String.convert.from.dec d))%list
  := Utf8.String.Law.conversion.dec.case.recurrence.two.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_three
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Literal.DEC.Unsigned.Three d))
      = ("3"%utf8c :: Utf8.String.convert.into.list (Utf8.String.convert.from.dec d))%list
  := Utf8.String.Law.conversion.dec.case.recurrence.three.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_four
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Literal.DEC.Unsigned.Four d))
      = ("4"%utf8c :: Utf8.String.convert.into.list (Utf8.String.convert.from.dec d))%list
  := Utf8.String.Law.conversion.dec.case.recurrence.four.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_five
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Literal.DEC.Unsigned.Five d))
      = ("5"%utf8c :: Utf8.String.convert.into.list (Utf8.String.convert.from.dec d))%list
  := Utf8.String.Law.conversion.dec.case.recurrence.five.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_six
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Literal.DEC.Unsigned.Six d))
      = ("6"%utf8c :: Utf8.String.convert.into.list (Utf8.String.convert.from.dec d))%list
  := Utf8.String.Law.conversion.dec.case.recurrence.six.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_seven
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Literal.DEC.Unsigned.Seven d))
      = ("7"%utf8c :: Utf8.String.convert.into.list (Utf8.String.convert.from.dec d))%list
  := Utf8.String.Law.conversion.dec.case.recurrence.seven.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_eight
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Literal.DEC.Unsigned.Eight d))
      = ("8"%utf8c :: Utf8.String.convert.into.list (Utf8.String.convert.from.dec d))%list
  := Utf8.String.Law.conversion.dec.case.recurrence.eight.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_nine
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Literal.DEC.Unsigned.Nine d))
      = ("9"%utf8c :: Utf8.String.convert.into.list (Utf8.String.convert.from.dec d))%list
  := Utf8.String.Law.conversion.dec.case.recurrence.nine.

Example coding_text_all_delivers_utf8_string_concatenation_associativity
  : forall (s : Utf8.String) (t : Utf8.String) (u : Utf8.String),
    ((s ++ t) ++ u = s ++ (t ++ u))%utf8
  := Utf8.String.Law.concatenation.associativity.

Example coding_text_all_delivers_utf8_string_concatenation_identity
  : forall (s : Utf8.String), ((Utf8.String.empty ++ s = s) /\ (s ++ Utf8.String.empty = s))%utf8
  := Utf8.String.Law.concatenation.identity.

Example coding_text_all_delivers_utf8_string_length_additivity
  : forall (s : Utf8.String) (t : Utf8.String),
      Utf8.String.length (s ++ t)%utf8 = (Utf8.String.length s + Utf8.String.length t)%nat0_fast
  := Utf8.String.Law.length.additivity.over.concatenation.

Example coding_text_all_delivers_utf8_string_contains
  : forall (c : Utf8) (s : Utf8.String),
      Utf8.String.Contains c s = List.Contains c (Utf8.String.convert.into.list s)
  := fun (c : Utf8) (s : Utf8.String) .
      Identity.reflexivity (List.Contains c (Utf8.String.convert.into.list s)).

Example coding_text_all_delivers_utf8_string_sized
  : forall (s : Utf8.String), Sized.cardinality s = Utf8.String.length s
  := fun (s : Utf8.String) . Identity.reflexivity (Utf8.String.length s).

Example coding_text_all_delivers_utf8_string_container
  : forall (c : Utf8) (s : Utf8.String), Container.Contains c s = Utf8.String.Contains c s
  := fun (c : Utf8) (s : Utf8.String) . Identity.reflexivity (Utf8.String.Contains c s).

Example coding_text_all_computes_utf8_string_iterable
  : List.convert.from.iterator (Iterable.seed "ab"%utf8) = ("a"%utf8c :: "b"%utf8c :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8_string_iteration_specification
  : forall (s : Utf8.String),
      List.convert.from.iterator (Iterable.seed s) = Utf8.String.convert.into.list s
  := Utf8.String.Law.iteration.specification.

Example coding_text_all_delivers_utf8_string_membership_notation
  : "b"%utf8c \in "abc"%utf8.
Proof.
  unfold Container.Contains, Utf8_String_container, Utf8.String.Contains in |- *.
  simpl.
  ipso (_ \disj ((refl "b"%utf8c) \disj _)).
Qed.

Example coding_text_all_reads_utf8_string_literal
  : Utf8.String.convert.into.list "ab"%utf8 = ("a"%utf8c :: "b"%utf8c :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_reads_utf8_string_literal_empty
  : ""%utf8 = Utf8.String.empty
  := Identity.reflexivity _.

Example coding_text_all_reads_utf8_string_literal_quote
  : Utf8.String.convert.into.list "a""b"%utf8 = ("a"%utf8c :: """"%utf8c :: "b"%utf8c :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_binds_utf8_string_scope
  : Utf8.String.length "four" = 4%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_text_all_computes_utf8_string_concatenation
  : ("ab" ++ "c")%utf8 = "abc"%utf8
  := Identity.reflexivity _.

Example coding_text_all_decodes_utf8_string
  : Utf8.String.convert.from.bytes
      (0x68%byte :: 0xc3%byte :: 0xa9%byte :: 0xe2%byte :: 0x82%byte :: 0xac%byte
        :: 0xf0%byte :: 0x9f%byte :: 0x98%byte :: 0x80%byte :: [])%list
    = Some
        (Utf8.String.convert.from.list
          ("h"%utf8c
            :: Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum
            :: Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum
            :: Utf8.FourBytes 0xf0%byte 0x9f%byte 0x98%byte 0x80%byte \verum
            :: [])%list)
  := Identity.reflexivity _.

Example coding_text_all_computes_utf8_string_length
  : Option.map Utf8.String.length
      (Utf8.String.convert.from.bytes
        (0xc3%byte :: 0xa9%byte :: 0xe2%byte :: 0x82%byte :: 0xac%byte :: [])%list)
    = Some 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_text_all_decodes_utf8_string_literal_bytes
  : Utf8.String.convert.from.literal.bytes
    (Literal.Byte.x68 :: Literal.Byte.xc3 :: Literal.Byte.xa9 :: [])%list
    = Some
      (Utf8.String.convert.from.list
        ("h"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum :: [])%list)
  := Identity.reflexivity _.

Example coding_text_all_encodes_utf8_string
  : Utf8.String.convert.into.bytes
    (Utf8.String.convert.from.list
      ("h"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum :: [])%list)
    = (0x68%byte :: 0xc3%byte :: 0xa9%byte :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_string_truncated
  : Utf8.String.convert.from.bytes (0x61%byte :: 0xe2%byte :: 0x82%byte :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_string_surrogate
  : Utf8.String.convert.from.bytes (0x61%byte :: 0xed%byte :: 0xa0%byte :: 0x80%byte :: [])%list
    = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_string_overlong
  : Utf8.String.convert.from.bytes (0xc0%byte :: 0x80%byte :: 0x61%byte :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8_ascii_retraction
  : forall (a : Ascii), Utf8.convert.into.ascii (Utf8.convert.from.ascii a) = Some a
  := Utf8.Law.conversion.ascii.retraction.

Example coding_text_all_delivers_utf8_ascii_inversion
  : forall (c : Utf8) (a : Ascii),
      Utf8.convert.into.ascii c = Some a
      -> Utf8.convert.from.ascii a = c
  := Utf8.Law.conversion.ascii.inversion.

Example coding_text_all_computes_utf8_convert_from_ascii
  : Utf8.convert.from.ascii "A"%ac = "A"%utf8c
    /\ Utf8.convert.from.ascii (Ascii.convert.from.byte 0xe9%byte)
      = Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_computes_utf8_convert_into_ascii
  : Utf8.convert.into.ascii "A"%utf8c = Some "A"%ac
    /\ Utf8.convert.into.ascii (Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum)
      = Some (Ascii.convert.from.byte 0xe9%byte)
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_refuses_utf8_convert_into_ascii_beyond_latin1
  : Utf8.convert.into.ascii (Utf8.TwoBytes 0xc4%byte 0x80%byte \verum) = None
    /\ Utf8.convert.into.ascii (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum) = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_utf8_string_ascii_string_retraction
  : forall (s : Ascii.String),
      Utf8.String.convert.into.ascii.string
        (Utf8.String.convert.from.ascii.string s)
      = Some s
  := Utf8.String.Law.conversion.ascii.string.retraction.

Example coding_text_all_delivers_utf8_string_ascii_string_inversion
  : forall (t : Utf8.String) (s : Ascii.String),
      Utf8.String.convert.into.ascii.string t = Some s
      -> Utf8.String.convert.from.ascii.string s = t
  := Utf8.String.Law.conversion.ascii.string.inversion.

Example coding_text_all_delivers_utf8_string_ascii_string_case_base
  : Utf8.String.list.into.ascii []%list = Some []%list
  := Utf8.String.Law.conversion.ascii.string.case.base.

Example coding_text_all_delivers_utf8_string_ascii_string_case_recurrence
  : forall (c : Utf8) (rest : List Utf8),
      Utf8.String.list.into.ascii (c :: rest)%list
      = match Utf8.convert.into.ascii c with
        | Some a => Option.map (List.Cons a) (Utf8.String.list.into.ascii rest)
        | None => None
        end
  := Utf8.String.Law.conversion.ascii.string.case.recurrence.

Example coding_text_all_delivers_utf8_string_ascii_string_length
  : forall (s : Ascii.String),
      Utf8.String.length (Utf8.String.convert.from.ascii.string s)
      = Ascii.String.length s
  := Utf8.String.Law.conversion.ascii.string.preservation.length.

Example coding_text_all_computes_utf8_string_convert_from_ascii_string
  : Utf8.String.convert.from.ascii.string "ab"%a = "ab"%utf8
    /\ Utf8.String.convert.from.ascii.string
      (Ascii.String.convert.from.list ("h"%ac :: Ascii.convert.from.byte 0xe9%byte :: [])%list)
        = Utf8.String.convert.from.list
            ("h"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_computes_utf8_string_convert_into_ascii_string
  : Utf8.String.convert.into.ascii.string
      (Utf8.String.convert.from.list
        ("h"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum :: [])%list)
    = Some (Ascii.String.convert.from.list ("h"%ac :: Ascii.convert.from.byte 0xe9%byte :: [])%list)
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_string_convert_into_ascii_string_beyond_latin1
  : Utf8.String.convert.into.ascii.string
      (Utf8.String.convert.from.list
        ("a"%utf8c :: Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum :: [])%list)
    = None
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8_conversion_u32_encoding
  : forall (c : Utf8), Utf8.encode (Utf8.convert.into.u32 c) = Utf8.convert.into.bytes c
  := Utf8.Law.conversion.u32.encoding.

Example coding_text_all_delivers_utf8_conversion_u32_decoding
  : forall (u : U32), ~ (Utf8.encode u = []%list) -> Utf8.decode (Utf8.encode u) = u
  := Utf8.Law.conversion.u32.decoding.

Example coding_text_all_delivers_utf8_conversion_u32_section
  : forall (c : Utf8), Utf8.convert.from.u32 (Utf8.convert.into.u32 c) = Some c
  := Utf8.Law.conversion.u32.section.

Example coding_text_all_delivers_utf8_conversion_u32_inversion
  : forall (u : U32) (c : Utf8), Utf8.convert.from.u32 u = Some c -> Utf8.convert.into.u32 c = u
  := Utf8.Law.conversion.u32.inversion.

Example coding_text_all_delivers_utf8_conversion_u32_injectivity
  : forall (c : Utf8) (d : Utf8), Utf8.convert.into.u32 c = Utf8.convert.into.u32 d -> c = d
  := @Utf8.Law.conversion.u32.injectivity.

Example coding_text_all_computes_utf8_convert_into_u32
  : Utf8.convert.into.u32 "A"%utf8c = 0x41%u32
    /\ Utf8.convert.into.u32 (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum) = 0x20ac%u32
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_computes_utf8_convert_into_u32_last
  : Utf8.convert.into.u32 (Utf8.FourBytes 0xf4%byte 0x8f%byte 0xbf%byte 0xbf%byte \verum)
    = 0x10ffff%u32
  := Identity.reflexivity _.

Example coding_text_all_computes_utf8_convert_from_u32
  : Utf8.convert.from.u32 0x41%u32 = Some "A"%utf8c
    /\ Utf8.convert.from.u32 0x20ac%u32
      = Some (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum)
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_computes_utf8_u32_round_trip_last
  : Option.map Utf8.convert.into.u32 (Utf8.convert.from.u32 0x10ffff%u32) = Some 0x10ffff%u32
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_convert_from_u32_surrogate
  : Utf8.convert.from.u32 0xd800%u32 = None /\ Utf8.convert.from.u32 0xdfff%u32 = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_refuses_utf8_convert_from_u32_beyond_last
  : Utf8.convert.from.u32 0x110000%u32 = None /\ Utf8.convert.from.u32 0xffffffff%u32 = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_utf8_order_transitivity
  : forall (x : Utf8) (y : Utf8) (z : Utf8), (x < y)%utf8c -> (y < z)%utf8c -> (x < z)%utf8c
  := @Utf8.Law.order.strict.transitivity.

Example coding_text_all_delivers_utf8_order_strict_reflection
  : forall (x : Utf8) (y : Utf8), Utf8.precedes x y = true <-> (x < y)%utf8c
  := Utf8.Law.order.strict.reflection.

Example coding_text_all_delivers_utf8_equality_reflection
  : forall (x : Utf8) (y : Utf8), Utf8.equal_to x y = true <-> x = y
  := Utf8.Law.equality.reflection.

Example coding_text_all_delivers_utf8_ordered
  : forall (x : Utf8) (y : Utf8), (x < y)%utf8c \/ x = y \/ (y < x)%utf8c
  := Ordered.trichotomy.

Example coding_text_all_computes_utf8_compare
  : (<=>) "A"%utf8c "a"%utf8c = Comparison.Less
    /\ (<=>) "a"%utf8c "a"%utf8c = Comparison.Equal
    /\ (<=>) (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum) "a"%utf8c = Comparison.Greater
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example coding_text_all_computes_utf8_min
  : (\min) "z"%utf8c "0"%utf8c = "0"%utf8c
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8_digit_specification
  : forall (c : Utf8),
      Utf8.test.digit c = true
      <-> (Utf8.OneByte 0x30%byte \verum <= c /\ c <= Utf8.OneByte 0x39%byte \verum)%utf8c
  := Utf8.Law.classification.digit.specification.

Example coding_text_all_delivers_utf8_upper_specification
  : forall (c : Utf8),
      Utf8.test.en.upper c = true
      <-> (Utf8.OneByte 0x41%byte \verum <= c /\ c <= Utf8.OneByte 0x5a%byte \verum)%utf8c
  := Utf8.Law.classification.upper.specification.

Example coding_text_all_delivers_utf8_lower_specification
  : forall (c : Utf8),
      Utf8.test.en.lower c = true
      <-> (Utf8.OneByte 0x61%byte \verum <= c /\ c <= Utf8.OneByte 0x7a%byte \verum)%utf8c
  := Utf8.Law.classification.lower.specification.

Example coding_text_all_delivers_utf8_letter_specification
  : forall (c : Utf8),
      Utf8.test.en.letter c = true <-> Utf8.test.en.upper c = true \/ Utf8.test.en.lower c = true
  := Utf8.Law.classification.letter.specification.

Example coding_text_all_delivers_utf8_whitespace_specification
  : forall (c : Utf8),
      Utf8.test.whitespace c = true
      <-> c = Utf8.OneByte 0x20%byte \verum
        \/ (Utf8.OneByte 0x09%byte \verum <= c /\ c <= Utf8.OneByte 0x0d%byte \verum)%utf8c
  := Utf8.Law.classification.whitespace.specification.

Example coding_text_all_delivers_utf8_exclusion
  : forall (c : Utf8), (Utf8.test.en.upper c) \and (Utf8.test.en.lower c) = false
  := Utf8.Law.classification.exclusion.

Example coding_text_all_delivers_utf8_ascii_classification_upper
  : forall (a : Ascii), Utf8.test.en.upper (Utf8.convert.from.ascii a) = Ascii.test.en.upper a
  := Utf8.Law.conversion.ascii.classification.upper.

Example coding_text_all_delivers_utf8_ascii_classification_lower
  : forall (a : Ascii), Utf8.test.en.lower (Utf8.convert.from.ascii a) = Ascii.test.en.lower a
  := Utf8.Law.conversion.ascii.classification.lower.

Example coding_text_all_delivers_utf8_ascii_casing_en_upper
  : forall (a : Ascii),
      Utf8.case.en.upper (Utf8.convert.from.ascii a)
      = Utf8.convert.from.ascii (Ascii.case.en.upper a)
  := Utf8.Law.conversion.ascii.casing.en.upper.

Example coding_text_all_delivers_utf8_ascii_casing_en_lower
  : forall (a : Ascii),
      Utf8.case.en.lower (Utf8.convert.from.ascii a)
      = Utf8.convert.from.ascii (Ascii.case.en.lower a)
  := Utf8.Law.conversion.ascii.casing.en.lower.

Example coding_text_all_delivers_utf8_casing_en_upper_invariance
  : forall (c : Utf8), Utf8.test.en.lower c = false -> Utf8.case.en.upper c = c
  := Utf8.Law.casing.en.upper.invariance.

Example coding_text_all_delivers_utf8_casing_en_upper_idempotence
  : forall (c : Utf8), Utf8.case.en.upper (Utf8.case.en.upper c) = Utf8.case.en.upper c
  := Utf8.Law.casing.en.upper.idempotence.

Example coding_text_all_delivers_utf8_casing_en_upper_absorption
  : forall (c : Utf8), Utf8.case.en.upper (Utf8.case.en.lower c) = Utf8.case.en.upper c
  := Utf8.Law.casing.en.upper.absorption.

Example coding_text_all_delivers_utf8_casing_en_upper_inversion
  : forall (c : Utf8), Utf8.test.en.upper c = true -> Utf8.case.en.upper (Utf8.case.en.lower c) = c
  := Utf8.Law.casing.en.upper.inversion.lower.

Example coding_text_all_delivers_utf8_casing_en_lower_invariance
  : forall (c : Utf8), Utf8.test.en.upper c = false -> Utf8.case.en.lower c = c
  := Utf8.Law.casing.en.lower.invariance.

Example coding_text_all_delivers_utf8_casing_en_lower_idempotence
  : forall (c : Utf8), Utf8.case.en.lower (Utf8.case.en.lower c) = Utf8.case.en.lower c
  := Utf8.Law.casing.en.lower.idempotence.

Example coding_text_all_delivers_utf8_casing_en_lower_absorption
  : forall (c : Utf8), Utf8.case.en.lower (Utf8.case.en.upper c) = Utf8.case.en.lower c
  := Utf8.Law.casing.en.lower.absorption.

Example coding_text_all_delivers_utf8_casing_en_lower_inversion
  : forall (c : Utf8), Utf8.test.en.lower c = true -> Utf8.case.en.lower (Utf8.case.en.upper c) = c
  := Utf8.Law.casing.en.lower.inversion.upper.

Example coding_text_all_computes_utf8_classes
  : Utf8.test.digit "7"%utf8c = true
    /\ Utf8.test.digit "a"%utf8c = false
    /\ Utf8.test.whitespace " "%utf8c = true
    /\ Utf8.test.en.letter (Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum) = false
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example coding_text_all_computes_utf8_case
  : Utf8.case.en.upper "a"%utf8c = "A"%utf8c
    /\ Utf8.case.en.upper "1"%utf8c = "1"%utf8c
    /\ Utf8.case.en.lower "Q"%utf8c = "q"%utf8c
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example coding_text_all_computes_utf8_case_beyond_ascii
  : Utf8.case.en.upper (Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum)
    = Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum
    /\ Utf8.case.en.lower (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum)
        = Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_utf8_string_casing_en_upper_length
  : forall (s : Utf8.String),
      Utf8.String.length (Utf8.String.case.en.upper s)
      = Utf8.String.length s
  := Utf8.String.Law.casing.en.upper.preservation.length.

Example coding_text_all_delivers_utf8_string_casing_en_upper_distributivity
  : forall (s : Utf8.String) (t : Utf8.String),
      (Utf8.String.case.en.upper (s ++ t)
      = Utf8.String.case.en.upper s ++ Utf8.String.case.en.upper t)%utf8
  := Utf8.String.Law.casing.en.upper.distributivity.over.concatenation.

Example coding_text_all_delivers_utf8_string_casing_en_lower_length
  : forall (s : Utf8.String),
      Utf8.String.length (Utf8.String.case.en.lower s)
      = Utf8.String.length s
  := Utf8.String.Law.casing.en.lower.preservation.length.

Example coding_text_all_delivers_utf8_string_casing_en_lower_distributivity
  : forall (s : Utf8.String) (t : Utf8.String),
      (Utf8.String.case.en.lower (s ++ t)
      = Utf8.String.case.en.lower s ++ Utf8.String.case.en.lower t)%utf8
  := Utf8.String.Law.casing.en.lower.distributivity.over.concatenation.

Example coding_text_all_computes_utf8_string_case
  : Utf8.String.case.en.upper "Hello, World"%utf8 = "HELLO, WORLD"%utf8
    /\ Utf8.String.case.en.lower "Hello, World"%utf8 = "hello, world"%utf8
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_computes_utf8_string_case_beyond_ascii
  : Utf8.String.case.en.upper
      (Utf8.String.convert.from.list
        ("a"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum :: [])%list)
    = Utf8.String.convert.from.list
      ("A"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte \verum :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8_string_indexing_specification
  : forall (s : Utf8.String) (i : Nat0.Fast),
      (forsome (c : Utf8), Utf8.String.get s i = Some c) <-> (i < Utf8.String.length s)%nat0_fast
  := Utf8.String.Law.indexing.specification.

Example coding_text_all_delivers_utf8_string_indexing_left
  : forall (s : Utf8.String) (t : Utf8.String) (i : Nat0.Fast),
      (i < Utf8.String.length s)%nat0_fast -> Utf8.String.get (s ++ t)%utf8 i = Utf8.String.get s i
  := Utf8.String.Law.indexing.left.invariance.

Example coding_text_all_delivers_utf8_string_indexing_right
  : forall (s : Utf8.String) (t : Utf8.String) (i : Nat0.Fast),
      Utf8.String.get (s ++ t)%utf8 (Utf8.String.length s + i)%nat0_fast = Utf8.String.get t i
  := Utf8.String.Law.indexing.right.translation.

Example coding_text_all_delivers_utf8_string_substring_identity
  : forall (s : Utf8.String), Utf8.String.substring s Nat0.Fast.Zero (Utf8.String.length s) = s
  := Utf8.String.Law.substring.identity.

Example coding_text_all_delivers_utf8_string_substring_length
  : forall (s : Utf8.String) (start : Nat0.Fast) (len : Nat0.Fast),
      Utf8.String.length (Utf8.String.substring s start len)
      = \min len (Nat0.Fast.sub.saturating (Utf8.String.length s) start)
  := Utf8.String.Law.substring.length.

Example coding_text_all_computes_utf8_string_get
  : Utf8.String.get
      (Utf8.String.convert.from.list
        ("a"%utf8c :: Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum :: "b"%utf8c :: [])%list)
      2%nat0_fast_decimal
    = Some "b"%utf8c
    /\ Utf8.String.get "abc"%utf8 3%nat0_fast_decimal = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_computes_utf8_string_substring
  : Utf8.String.substring "Hello, World"%utf8 7%nat0_fast_decimal 5%nat0_fast_decimal = "World"%utf8
    /\ Utf8.String.substring
        (Utf8.String.convert.from.list
          ("a"%utf8c
            :: Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum
            :: "b"%utf8c
            :: [])%list)
        1%nat0_fast_decimal 1%nat0_fast_decimal
        = Utf8.String.convert.from.list
          (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_utf8_string_order_transitivity
  : forall (s : Utf8.String) (t : Utf8.String) (u : Utf8.String), (s < t -> t < u -> s < u)%utf8
  := @Utf8.String.Law.order.strict.transitivity.

Example coding_text_all_delivers_utf8_string_order_strict_reflection
  : forall (s : Utf8.String) (t : Utf8.String), Utf8.String.precedes s t = true <-> (s < t)%utf8
  := Utf8.String.Law.order.strict.reflection.

Example coding_text_all_delivers_utf8_string_equality_reflection
  : forall (s : Utf8.String) (t : Utf8.String), Utf8.String.equal_to s t = true <-> s = t
  := Utf8.String.Law.equality.reflection.

Example coding_text_all_delivers_utf8_string_ordered
  : forall (s : Utf8.String) (t : Utf8.String), (s < t)%utf8 \/ s = t \/ (t < s)%utf8
  := Ordered.trichotomy.

Example coding_text_all_computes_utf8_string_compare
  : (<=>) "Apple"%utf8 "apple"%utf8 = Comparison.Less
    /\ (<=>) "app"%utf8 "apple"%utf8 = Comparison.Less
    /\ (<=>) "apple"%utf8 "apple"%utf8 = Comparison.Equal
    /\ (<=>)
        (Utf8.String.convert.from.list
          (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte \verum :: [])%list)
        "z"%utf8
        = Comparison.Greater
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example coding_text_all_computes_utf8_string_min
  : (\min) "pear"%utf8 "peach"%utf8 = "peach"%utf8
  := Identity.reflexivity _.

Example coding_text_all_computes_ascii_string_test_member
  : Ascii.String.test.member "b"%ac "abc"%a = true
    /\ Ascii.String.test.member "B"%ac "abc"%a = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_ascii_string_membership_reflection
  : forall (c : Ascii) (s : Ascii.String),
      Assert (Ascii.String.test.member c s) <-> Ascii.String.Contains c s
  := Ascii.String.Law.membership.reflection.

Example coding_text_all_computes_utf8_string_test_member
  : Utf8.String.test.member "b"%utf8c "abc"%utf8 = true
    /\ Utf8.String.test.member "B"%utf8c "abc"%utf8 = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_utf8_string_membership_reflection
  : forall (c : Utf8) (s : Utf8.String),
      Assert (Utf8.String.test.member c s) <-> Utf8.String.Contains c s
  := Utf8.String.Law.membership.reflection.
