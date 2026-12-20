(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Text.All.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Ordered.

Example coding_text_all_delivers_literal_byte
  : Literal.Byte
  := Literal.Byte.x41.

Example coding_text_all_delivers_literal_byte_conversion_section
  : forall (b : Byte), (b \into Literal.Byte) \into Byte = b
  := Byte.Law.conversion.literal.byte.section.

Example coding_text_all_delivers_literal_byte_conversion_retraction
  : forall (s : Literal.Byte), (s \into Byte) \into Literal.Byte = s
  := Byte.Law.conversion.literal.byte.retraction.

Example coding_text_all_delivers_literal_byte_conversion_mapping_section
  : forall (l : List Byte),
      List.map (\into Byte)
        (List.map (\into Literal.Byte) l)
      = l
  := Byte.Law.conversion.literal.byte.mapping.section.

Example coding_text_all_computes_literal_byte_into_byte
  : Literal.Byte.x41 \into Byte = 0x41%byte
  := Identity.reflexivity _.

Example coding_text_all_computes_literal_byte_from_byte
  : 0xc3%byte \into Literal.Byte = Literal.Byte.xc3
  := Identity.reflexivity _.

Example coding_text_all_computes_literal_byte_ends
  : Literal.Byte.x00 \into Byte = Byte.Zero
    /\ 0xff%byte \into Literal.Byte = Literal.Byte.xff
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_ascii
  : Ascii
  := "A"%ac.

Example coding_text_all_delivers_ascii_conversion_retraction
  : forall (b : Byte), (b \into Ascii) \into Byte = b
  := Ascii.Law.conversion.byte.retraction.

Example coding_text_all_delivers_ascii_conversion_section
  : forall (c : Ascii), (c \into Byte) \into Ascii = c
  := Ascii.Law.conversion.byte.section.

Example coding_text_all_delivers_ascii_literal_bytes_section
  : forall (c : Ascii),
      Ascii.interpret.literal.bytes (Ascii.represent.literal.bytes c)
      = Some c
  := Ascii.Law.interpretation.literal.bytes.section.

Example coding_text_all_reads_ascii_literal
  : "A"%ac \into Byte = 0x41%byte
  := Identity.reflexivity _.

Example coding_text_all_binds_ascii_scope
  : "z"%ac \into Byte = 0x7a%byte
  := Identity.reflexivity _.

Example coding_text_all_reads_ascii_literal_quote
  : """"%ac \into Byte = 0x22%byte
  := Identity.reflexivity _.

Fail Example coding_text_all_refuses_ascii_literal_empty
  : Ascii
  := ""%ac.

Fail Example coding_text_all_refuses_ascii_literal_long
  : Ascii
  := "ab"%ac.

Example coding_text_all_decodes_ascii_latin1
  : Ascii.interpret.literal.bytes (Literal.Byte.xc3 :: Literal.Byte.xa9 :: [])%list
    = Some (0xe9%byte \into Ascii)
  := Identity.reflexivity _.

Example coding_text_all_encodes_ascii_latin1
  : Ascii.represent.literal.bytes (0xe9%byte \into Ascii)
    = (Literal.Byte.xc3 :: Literal.Byte.xa9 :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_refuses_ascii_beyond_latin1
  : Ascii.interpret.literal.bytes
    (Literal.Byte.xe2 :: Literal.Byte.x82 :: Literal.Byte.xac :: [])%list
    = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_ascii_malformed
  : Ascii.interpret.literal.bytes (Literal.Byte.xc3 :: Literal.Byte.x41 :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_delivers_ascii_conversion_u8_injectivity
  : forall (x : Ascii) (y : Ascii), x \into U8 = y \into U8 -> x = y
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

Example coding_text_all_computes_ascii_into_u8
  : "A"%ac \into U8 = (0x41%byte \into U8)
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
      <-> ((0x30%byte \into Ascii) <= c /\ c <= (0x39%byte \into Ascii))%ac
  := Ascii.Law.classification.digit.specification.

Example coding_text_all_delivers_ascii_upper_specification
  : forall (c : Ascii),
      Ascii.test.en.upper c = true
      <-> ((0x41%byte \into Ascii) <= c /\ c <= (0x5a%byte \into Ascii))%ac
  := Ascii.Law.classification.upper.specification.

Example coding_text_all_delivers_ascii_lower_specification
  : forall (c : Ascii),
      Ascii.test.en.lower c = true
      <-> ((0x61%byte \into Ascii) <= c /\ c <= (0x7a%byte \into Ascii))%ac
  := Ascii.Law.classification.lower.specification.

Example coding_text_all_delivers_ascii_letter_specification
  : forall (c : Ascii),
      Ascii.test.en.letter c = true <-> Ascii.test.en.upper c = true \/ Ascii.test.en.lower c = true
  := Ascii.Law.classification.letter.specification.

Example coding_text_all_delivers_ascii_whitespace_specification
  : forall (c : Ascii),
      Ascii.test.whitespace c = true
      <-> c = (0x20%byte \into Ascii)
          \/ ((0x09%byte \into Ascii) <= c /\ c <= (0x0d%byte \into Ascii))%ac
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
    /\ Ascii.test.whitespace (0x0a%byte \into Ascii) = true
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example coding_text_all_computes_ascii_latin1_letter
  : Ascii.test.en.letter (0xe9%byte \into Ascii) = false
    /\ Ascii.case.en.upper (0xe9%byte \into Ascii) = (0xe9%byte \into Ascii)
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
  : forall (l : List Ascii), (l \into Ascii.String) \into \List[Ascii] = l
  := Ascii.String.Law.conversion.list.retraction.

Example coding_text_all_delivers_ascii_string_conversion_section
  : forall (s : Ascii.String), (s \into \List[Ascii]) \into Ascii.String = s
  := Ascii.String.Law.conversion.list.section.

Example coding_text_all_delivers_ascii_string_literal_bytes_section
  : forall (s : Ascii.String),
      Ascii.String.interpret.literal.bytes
        (Ascii.String.represent.literal.bytes s)
      = Some s
  := Ascii.String.Law.interpretation.literal.bytes.section.

Example coding_text_all_delivers_ascii_string_literal_bytes_case_base
  : Ascii.String.list.from.literal.bytes []%list = Some []%list
  := Ascii.String.Law.conversion.literal.bytes.case.base.

Example coding_text_all_delivers_ascii_string_literal_bytes_case_recurrence
  : forall (s : Literal.Byte) (rest : List Literal.Byte),
      Ascii.String.list.from.literal.bytes (s :: rest)%list
      = match Ascii.interpret.literal.bytes (s :: [])%list with
        | Some c => Option.map (List.Cons c) (Ascii.String.list.from.literal.bytes rest)
        | None =>
            match rest with
            | List.Nil => None
            | List.Cons s2 rest' =>
                match Ascii.interpret.literal.bytes (s :: s2 :: [])%list with
                | Some c => Option.map (List.Cons c) (Ascii.String.list.from.literal.bytes rest')
                | None => None
                end
            end
        end
  := Ascii.String.Law.interpretation.literal.bytes.case.recurrence.

Example coding_text_all_computes_ascii_string_interpret_dec
  : Ascii.String.interpret.dec (Nat0.Fast.represent.dec 1100%nat0_fast) = "12"%a
    /\ Ascii.String.interpret.dec (Nat0.Fast.represent.dec 0%nat0_fast) = "0"%a
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_ascii_string_conversion_dec_injectivity
  : forall {d1 : Literal.DEC.Unsigned} {d2 : Literal.DEC.Unsigned},
      Ascii.String.interpret.dec d1 = Ascii.String.interpret.dec d2 -> d1 = d2
  := @Ascii.String.Law.interpretation.dec.injectivity.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_base
  : Ascii.String.interpret.dec Literal.DEC.Unsigned.End \into \List[Ascii]
    = []%list
  := Ascii.String.Law.interpretation.dec.case.base.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_zero
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.interpret.dec (Literal.DEC.Unsigned.Zero d) \into \List[Ascii]
      = ((0x30%byte \into Ascii)
          :: (Ascii.String.interpret.dec d \into \List[Ascii]))%list
  := Ascii.String.Law.interpretation.dec.case.recurrence.zero.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_one
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.interpret.dec (Literal.DEC.Unsigned.One d) \into \List[Ascii]
      = ((0x31%byte \into Ascii)
          :: (Ascii.String.interpret.dec d \into \List[Ascii]))%list
  := Ascii.String.Law.interpretation.dec.case.recurrence.one.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_two
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.interpret.dec (Literal.DEC.Unsigned.Two d) \into \List[Ascii]
      = ((0x32%byte \into Ascii)
          :: (Ascii.String.interpret.dec d \into \List[Ascii]))%list
  := Ascii.String.Law.interpretation.dec.case.recurrence.two.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_three
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.interpret.dec (Literal.DEC.Unsigned.Three d) \into \List[Ascii]
      = ((0x33%byte \into Ascii)
          :: (Ascii.String.interpret.dec d \into \List[Ascii]))%list
  := Ascii.String.Law.interpretation.dec.case.recurrence.three.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_four
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.interpret.dec (Literal.DEC.Unsigned.Four d) \into \List[Ascii]
      = ((0x34%byte \into Ascii)
          :: (Ascii.String.interpret.dec d \into \List[Ascii]))%list
  := Ascii.String.Law.interpretation.dec.case.recurrence.four.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_five
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.interpret.dec (Literal.DEC.Unsigned.Five d) \into \List[Ascii]
      = ((0x35%byte \into Ascii)
          :: (Ascii.String.interpret.dec d \into \List[Ascii]))%list
  := Ascii.String.Law.interpretation.dec.case.recurrence.five.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_six
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.interpret.dec (Literal.DEC.Unsigned.Six d) \into \List[Ascii]
      = ((0x36%byte \into Ascii)
          :: (Ascii.String.interpret.dec d \into \List[Ascii]))%list
  := Ascii.String.Law.interpretation.dec.case.recurrence.six.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_seven
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.interpret.dec (Literal.DEC.Unsigned.Seven d) \into \List[Ascii]
      = ((0x37%byte \into Ascii)
          :: (Ascii.String.interpret.dec d \into \List[Ascii]))%list
  := Ascii.String.Law.interpretation.dec.case.recurrence.seven.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_eight
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.interpret.dec (Literal.DEC.Unsigned.Eight d) \into \List[Ascii]
      = ((0x38%byte \into Ascii)
          :: (Ascii.String.interpret.dec d \into \List[Ascii]))%list
  := Ascii.String.Law.interpretation.dec.case.recurrence.eight.

Example coding_text_all_delivers_ascii_string_conversion_dec_case_recurrence_nine
  : forall (d : Literal.DEC.Unsigned),
      Ascii.String.interpret.dec (Literal.DEC.Unsigned.Nine d) \into \List[Ascii]
      = ((0x39%byte \into Ascii)
          :: (Ascii.String.interpret.dec d \into \List[Ascii]))%list
  := Ascii.String.Law.interpretation.dec.case.recurrence.nine.

Example coding_text_all_delivers_ascii_string_concatenation_associativity
  : forall (s : Ascii.String) (t : Ascii.String) (u : Ascii.String),
    ((s ++ t) ++ u = s ++ (t ++ u))%a
  := Ascii.String.Law.concatenation.associativity.

Example coding_text_all_delivers_ascii_string_concatenation_identity
  : forall (s : Ascii.String), ((Ascii.String.empty ++ s = s) /\ (s ++ Ascii.String.empty = s))%a
  := Ascii.String.Law.concatenation.identity.

Example coding_text_all_delivers_ascii_string_length_specification
  : forall (s : Ascii.String), \cardinality s = Ascii.String.length s
  := Ascii.String.Law.length.specification.

Example coding_text_all_delivers_ascii_string_length_additivity
  : forall (s : Ascii.String) (t : Ascii.String),
      Ascii.String.length (s ++ t)%a = (Ascii.String.length s + Ascii.String.length t)%nat0_fast
  := Ascii.String.Law.length.additivity.over.concatenation.

Example coding_text_all_delivers_ascii_string_contains
  : forall (c : Ascii) (s : Ascii.String),
      (c \in s) = (c \in (s \into \List[Ascii]))
  := fun (c : Ascii) (s : Ascii.String) .
      Identity.reflexivity (c \in (s \into \List[Ascii])).

Example coding_text_all_delivers_ascii_string_sized
  : forall (s : Ascii.String), Sized.cardinality s = Ascii.String.length s
  := fun (s : Ascii.String) . Identity.reflexivity (Ascii.String.length s).

Example coding_text_all_delivers_ascii_string_membership
  : forall (c : Ascii) (s : Ascii.String), Membership.BelongsTo c s = (c \in s)
  := fun (c : Ascii) (s : Ascii.String) . Identity.reflexivity (c \in s).

Example coding_text_all_computes_ascii_string_iterable
  : List.collect (Iterable.seed "ab"%a) = ("a"%ac :: "b"%ac :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_delivers_ascii_string_iteration_specification
  : forall (s : Ascii.String),
      List.collect (Iterable.seed s) = s \into \List[Ascii]
  := Ascii.String.Law.iteration.specification.

Example coding_text_all_delivers_ascii_string_membership_notation
  : "b"%ac \in "abc"%a.
Proof.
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

Example coding_text_all_delivers_ascii_string_getting_specification
  : forall (s : Ascii.String) (i : Nat0.Fast),
      (forsome (c : Ascii), Ascii.String.get s i = Some c) <-> (i < Ascii.String.length s)%nat0_fast
  := Ascii.String.Law.getting.specification.

Example coding_text_all_delivers_ascii_string_getting_left
  : forall (s : Ascii.String) (t : Ascii.String) (i : Nat0.Fast),
      (i < Ascii.String.length s)%nat0_fast -> Ascii.String.get (s ++ t)%a i = Ascii.String.get s i
  := Ascii.String.Law.getting.left.invariance.

Example coding_text_all_delivers_ascii_string_getting_right
  : forall (s : Ascii.String) (t : Ascii.String) (i : Nat0.Fast),
      Ascii.String.get (s ++ t)%a (Ascii.String.length s + i)%nat0_fast = Ascii.String.get t i
  := Ascii.String.Law.getting.right.translation.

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
  : "ab"%a \into \List[Ascii] = ("a"%ac :: "b"%ac :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_reads_ascii_string_literal_empty
  : ""%a = Ascii.String.empty
  := Identity.reflexivity _.

Example coding_text_all_reads_ascii_string_literal_quote
  : "a""b"%a \into \List[Ascii] = ("a"%ac :: """"%ac :: "b"%ac :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_binds_ascii_string_scope
  : Ascii.String.length "four" = 4%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_text_all_computes_ascii_string_concatenation
  : ("ab" ++ "c")%a = "abc"%a
  := Identity.reflexivity _.

Example coding_text_all_decodes_ascii_string_latin1
  : Ascii.String.interpret.literal.bytes
      (Literal.Byte.x68 :: Literal.Byte.xc3 :: Literal.Byte.xa9 :: Literal.Byte.x21 :: [])%list
    = Some
      (("h"%ac :: (0xe9%byte \into Ascii) :: "!"%ac :: [])%list \into Ascii.String)
  := Identity.reflexivity _.

Example coding_text_all_encodes_ascii_string_latin1
  : Ascii.String.represent.literal.bytes
    (("h"%ac :: (0xe9%byte \into Ascii) :: [])%list \into Ascii.String)
    = (Literal.Byte.x68 :: Literal.Byte.xc3 :: Literal.Byte.xa9 :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_refuses_ascii_string_beyond_latin1
  : Ascii.String.interpret.literal.bytes
      (Literal.Byte.x61 :: Literal.Byte.xe2 :: Literal.Byte.x82 :: Literal.Byte.xac :: [])%list
    = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_ascii_string_truncated
  : Ascii.String.interpret.literal.bytes (Literal.Byte.x61 :: Literal.Byte.xc3 :: [])%list = None
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8
  : Utf8
  := "A"%utf8c.

Example coding_text_all_delivers_utf8_bytes_section
  : forall (c : Utf8), (c \into \List[Byte]) \into Option Utf8 = Some c
  := Utf8.Law.conversion.bytes.section.

Example coding_text_all_delivers_utf8_bytes_inversion
  : forall (l : List Byte) (c : Utf8),
      l \into Option Utf8 = Some c
      -> c \into \List[Byte] = l
  := Utf8.Law.conversion.bytes.inversion.

Example coding_text_all_delivers_utf8_bytes_injectivity
  : forall (c : Utf8) (d : Utf8), c \into \List[Byte] = d \into \List[Byte] -> c = d
  := @Utf8.Law.conversion.bytes.injectivity.

Example coding_text_all_delivers_utf8_literal_bytes_section
  : forall (c : Utf8), Utf8.interpret.literal.bytes (Utf8.represent.literal.bytes c) = Some c
  := Utf8.Law.interpretation.literal.bytes.section.

Example coding_text_all_reads_utf8_literal
  : "A"%utf8c \into \List[Byte] = (0x41%byte :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_binds_utf8_scope
  : "z"%utf8c \into \List[Byte] = (0x7a%byte :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_reads_utf8_literal_quote
  : """"%utf8c \into \List[Byte] = (0x22%byte :: [])%list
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
  : (0xc3%byte :: 0xa9%byte :: [])%list \into Option Utf8
    = Some (Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction)
  := Identity.reflexivity _.

Example coding_text_all_decodes_utf8_three_bytes
  : (0xe2%byte :: 0x82%byte :: 0xac%byte :: [])%list \into Option Utf8
    = Some (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction)
  := Identity.reflexivity _.

Example coding_text_all_decodes_utf8_four_bytes
  : (0xf0%byte :: 0x9f%byte :: 0x98%byte :: 0x80%byte :: [])%list \into Option Utf8
    = Some (Utf8.FourBytes 0xf0%byte 0x9f%byte 0x98%byte 0x80%byte Assert.introduction)
  := Identity.reflexivity _.

Example coding_text_all_decodes_utf8_last
  : (0xf4%byte :: 0x8f%byte :: 0xbf%byte :: 0xbf%byte :: [])%list \into Option Utf8
    = Some (Utf8.FourBytes 0xf4%byte 0x8f%byte 0xbf%byte 0xbf%byte Assert.introduction)
  := Identity.reflexivity _.

Example coding_text_all_decodes_utf8_literal_bytes
  : Utf8.interpret.literal.bytes
    (Literal.Byte.xe2 :: Literal.Byte.x82 :: Literal.Byte.xac :: [])%list
    = Some (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction)
  := Identity.reflexivity _.

Example coding_text_all_encodes_utf8_literal_bytes
  : Utf8.represent.literal.bytes (Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction)
    = (Literal.Byte.xc3 :: Literal.Byte.xa9 :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_overlong_two_bytes
  : (0xc0%byte :: 0x80%byte :: [])%list \into Option Utf8 = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_overlong_three_bytes
  : (0xe0%byte :: 0x9f%byte :: 0xbf%byte :: [])%list \into Option Utf8 = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_overlong_four_bytes
  : (0xf0%byte :: 0x8f%byte :: 0xbf%byte :: 0xbf%byte :: [])%list \into Option Utf8 = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_surrogate
  : (0xed%byte :: 0xa0%byte :: 0x80%byte :: [])%list \into Option Utf8 = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_beyond_last
  : (0xf4%byte :: 0x90%byte :: 0x80%byte :: 0x80%byte :: [])%list \into Option Utf8 = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_malformed
  : (0xff%byte :: [])%list \into Option Utf8 = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_lone_tail
  : (0x80%byte :: [])%list \into Option Utf8 = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_truncated
  : (0xe2%byte :: 0x82%byte :: [])%list \into Option Utf8 = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_two_characters
  : (0x41%byte :: 0x42%byte :: [])%list \into Option Utf8 = None
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8_string
  : Utf8.String
  := "abc"%utf8.

Example coding_text_all_delivers_utf8_string_conversion_retraction
  : forall (l : List Utf8), (l \into Utf8.String) \into \List[Utf8] = l
  := Utf8.String.Law.conversion.list.retraction.

Example coding_text_all_delivers_utf8_string_conversion_section
  : forall (s : Utf8.String), (s \into \List[Utf8]) \into Utf8.String = s
  := Utf8.String.Law.conversion.list.section.

Example coding_text_all_delivers_utf8_string_bytes_section
  : forall (s : Utf8.String),
      (s \into \List[Byte]) \into Option Utf8.String
      = Some s
  := Utf8.String.Law.conversion.bytes.section.

Example coding_text_all_delivers_utf8_string_bytes_injectivity
  : forall (s : Utf8.String) (t : Utf8.String),
      s \into \List[Byte]
      = t \into \List[Byte]
      -> s = t
  := @Utf8.String.Law.conversion.bytes.injectivity.

Example coding_text_all_delivers_utf8_string_bytes_case_base
  : Utf8.String.list.from.bytes []%list = Some []%list
  := Utf8.String.Law.conversion.bytes.case.base.

Example coding_text_all_delivers_utf8_string_bytes_case_recurrence
  : forall (x : Byte) (l1 : List Byte),
      Utf8.String.list.from.bytes (x :: l1)%list
      = match (x :: [])%list \into Option Utf8 with
        | Some c => Option.map (List.Cons c) (Utf8.String.list.from.bytes l1)
        | None =>
            match l1 with
            | List.Nil => None
            | List.Cons y l2 =>
                match (x :: y :: [])%list \into Option Utf8 with
                | Some c => Option.map (List.Cons c) (Utf8.String.list.from.bytes l2)
                | None =>
                    match l2 with
                    | List.Nil => None
                    | List.Cons z l3 =>
                        match (x :: y :: z :: [])%list \into Option Utf8 with
                        | Some c => Option.map (List.Cons c) (Utf8.String.list.from.bytes l3)
                        | None =>
                            match l3 with
                            | List.Nil => None
                            | List.Cons w l4 =>
                                match (x :: y :: z :: w :: [])%list \into Option Utf8 with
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
      Utf8.String.interpret.literal.bytes
        (Utf8.String.represent.literal.bytes s)
      = Some s
  := Utf8.String.Law.interpretation.literal.bytes.section.

Example coding_text_all_delivers_utf8_string_conversion_dec_injectivity
  : forall {d1 : Literal.DEC.Unsigned} {d2 : Literal.DEC.Unsigned},
      Utf8.String.interpret.dec d1 = Utf8.String.interpret.dec d2 -> d1 = d2
  := @Utf8.String.Law.interpretation.dec.injectivity.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_base
  : Utf8.String.interpret.dec Literal.DEC.Unsigned.End \into \List[Utf8]
    = []%list
  := Utf8.String.Law.interpretation.dec.case.base.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_zero
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.interpret.dec (Literal.DEC.Unsigned.Zero d) \into \List[Utf8]
      = ("0"%utf8c :: (Utf8.String.interpret.dec d \into \List[Utf8]))%list
  := Utf8.String.Law.interpretation.dec.case.recurrence.zero.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_one
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.interpret.dec (Literal.DEC.Unsigned.One d) \into \List[Utf8]
      = ("1"%utf8c :: (Utf8.String.interpret.dec d \into \List[Utf8]))%list
  := Utf8.String.Law.interpretation.dec.case.recurrence.one.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_two
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.interpret.dec (Literal.DEC.Unsigned.Two d) \into \List[Utf8]
      = ("2"%utf8c :: (Utf8.String.interpret.dec d \into \List[Utf8]))%list
  := Utf8.String.Law.interpretation.dec.case.recurrence.two.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_three
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.interpret.dec (Literal.DEC.Unsigned.Three d) \into \List[Utf8]
      = ("3"%utf8c :: (Utf8.String.interpret.dec d \into \List[Utf8]))%list
  := Utf8.String.Law.interpretation.dec.case.recurrence.three.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_four
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.interpret.dec (Literal.DEC.Unsigned.Four d) \into \List[Utf8]
      = ("4"%utf8c :: (Utf8.String.interpret.dec d \into \List[Utf8]))%list
  := Utf8.String.Law.interpretation.dec.case.recurrence.four.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_five
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.interpret.dec (Literal.DEC.Unsigned.Five d) \into \List[Utf8]
      = ("5"%utf8c :: (Utf8.String.interpret.dec d \into \List[Utf8]))%list
  := Utf8.String.Law.interpretation.dec.case.recurrence.five.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_six
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.interpret.dec (Literal.DEC.Unsigned.Six d) \into \List[Utf8]
      = ("6"%utf8c :: (Utf8.String.interpret.dec d \into \List[Utf8]))%list
  := Utf8.String.Law.interpretation.dec.case.recurrence.six.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_seven
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.interpret.dec (Literal.DEC.Unsigned.Seven d) \into \List[Utf8]
      = ("7"%utf8c :: (Utf8.String.interpret.dec d \into \List[Utf8]))%list
  := Utf8.String.Law.interpretation.dec.case.recurrence.seven.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_eight
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.interpret.dec (Literal.DEC.Unsigned.Eight d) \into \List[Utf8]
      = ("8"%utf8c :: (Utf8.String.interpret.dec d \into \List[Utf8]))%list
  := Utf8.String.Law.interpretation.dec.case.recurrence.eight.

Example coding_text_all_delivers_utf8_string_conversion_dec_case_recurrence_nine
  : forall (d : Literal.DEC.Unsigned),
      Utf8.String.interpret.dec (Literal.DEC.Unsigned.Nine d) \into \List[Utf8]
      = ("9"%utf8c :: (Utf8.String.interpret.dec d \into \List[Utf8]))%list
  := Utf8.String.Law.interpretation.dec.case.recurrence.nine.

Example coding_text_all_delivers_utf8_string_concatenation_associativity
  : forall (s : Utf8.String) (t : Utf8.String) (u : Utf8.String),
    ((s ++ t) ++ u = s ++ (t ++ u))%utf8
  := Utf8.String.Law.concatenation.associativity.

Example coding_text_all_delivers_utf8_string_concatenation_identity
  : forall (s : Utf8.String), ((Utf8.String.empty ++ s = s) /\ (s ++ Utf8.String.empty = s))%utf8
  := Utf8.String.Law.concatenation.identity.

Example coding_text_all_delivers_utf8_string_length_specification
  : forall (s : Utf8.String), \cardinality s = Utf8.String.length s
  := Utf8.String.Law.length.specification.

Example coding_text_all_delivers_utf8_string_length_additivity
  : forall (s : Utf8.String) (t : Utf8.String),
      Utf8.String.length (s ++ t)%utf8 = (Utf8.String.length s + Utf8.String.length t)%nat0_fast
  := Utf8.String.Law.length.additivity.over.concatenation.

Example coding_text_all_delivers_utf8_string_contains
  : forall (c : Utf8) (s : Utf8.String),
      (c \in s) = (c \in (s \into \List[Utf8]))
  := fun (c : Utf8) (s : Utf8.String) .
      Identity.reflexivity (c \in (s \into \List[Utf8])).

Example coding_text_all_delivers_utf8_string_sized
  : forall (s : Utf8.String), Sized.cardinality s = Utf8.String.length s
  := fun (s : Utf8.String) . Identity.reflexivity (Utf8.String.length s).

Example coding_text_all_delivers_utf8_string_membership
  : forall (c : Utf8) (s : Utf8.String), Membership.BelongsTo c s = (c \in s)
  := fun (c : Utf8) (s : Utf8.String) . Identity.reflexivity (c \in s).

Example coding_text_all_computes_utf8_string_iterable
  : List.collect (Iterable.seed "ab"%utf8) = ("a"%utf8c :: "b"%utf8c :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8_string_iteration_specification
  : forall (s : Utf8.String),
      List.collect (Iterable.seed s) = s \into \List[Utf8]
  := Utf8.String.Law.iteration.specification.

Example coding_text_all_delivers_utf8_string_membership_notation
  : "b"%utf8c \in "abc"%utf8.
Proof.
  ipso (_ \disj ((refl "b"%utf8c) \disj _)).
Qed.

Example coding_text_all_reads_utf8_string_literal
  : "ab"%utf8 \into \List[Utf8] = ("a"%utf8c :: "b"%utf8c :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_reads_utf8_string_literal_empty
  : ""%utf8 = Utf8.String.empty
  := Identity.reflexivity _.

Example coding_text_all_reads_utf8_string_literal_quote
  : "a""b"%utf8 \into \List[Utf8] = ("a"%utf8c :: """"%utf8c :: "b"%utf8c :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_binds_utf8_string_scope
  : Utf8.String.length "four" = 4%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_text_all_computes_utf8_string_concatenation
  : ("ab" ++ "c")%utf8 = "abc"%utf8
  := Identity.reflexivity _.

Example coding_text_all_decodes_utf8_string
  : (0x68%byte :: 0xc3%byte :: 0xa9%byte :: 0xe2%byte :: 0x82%byte :: 0xac%byte
      :: 0xf0%byte :: 0x9f%byte :: 0x98%byte :: 0x80%byte :: [])%list \into Option Utf8.String
    = Some
        (("h"%utf8c
          :: Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction
          :: Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction
          :: Utf8.FourBytes 0xf0%byte 0x9f%byte 0x98%byte 0x80%byte Assert.introduction
          :: [])%list \into Utf8.String)
  := Identity.reflexivity _.

Example coding_text_all_computes_utf8_string_length
  : Option.map Utf8.String.length
      ((0xc3%byte :: 0xa9%byte :: 0xe2%byte :: 0x82%byte :: 0xac%byte :: [])%list
        \into Option Utf8.String)
    = Some 2%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_text_all_decodes_utf8_string_literal_bytes
  : Utf8.String.interpret.literal.bytes
    (Literal.Byte.x68 :: Literal.Byte.xc3 :: Literal.Byte.xa9 :: [])%list
    = Some
      (("h"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction :: [])%list \into Utf8.String)
  := Identity.reflexivity _.

Example coding_text_all_encodes_utf8_string
  : (("h"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction :: [])%list \into Utf8.String)
      \into \List[Byte]
    = (0x68%byte :: 0xc3%byte :: 0xa9%byte :: [])%list
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_string_truncated
  : (0x61%byte :: 0xe2%byte :: 0x82%byte :: [])%list \into Option Utf8.String = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_string_surrogate
  : (0x61%byte :: 0xed%byte :: 0xa0%byte :: 0x80%byte :: [])%list \into Option Utf8.String
    = None
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_string_overlong
  : (0xc0%byte :: 0x80%byte :: 0x61%byte :: [])%list \into Option Utf8.String = None
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8_ascii_retraction
  : forall (a : Ascii), (a \into Utf8) \into Option Ascii = Some a
  := Utf8.Law.conversion.ascii.retraction.

Example coding_text_all_delivers_utf8_ascii_inversion
  : forall (c : Utf8) (a : Ascii),
      c \into Option Ascii = Some a
      -> a \into Utf8 = c
  := Utf8.Law.conversion.ascii.inversion.

Example coding_text_all_computes_utf8_from_ascii
  : "A"%ac \into Utf8 = "A"%utf8c
    /\ (0xe9%byte \into Ascii) \into Utf8
      = Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_computes_utf8_into_ascii
  : "A"%utf8c \into Option Ascii = Some "A"%ac
    /\ Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction \into Option Ascii
      = Some (0xe9%byte \into Ascii)
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_refuses_utf8_into_ascii_beyond_latin1
  : Utf8.TwoBytes 0xc4%byte 0x80%byte Assert.introduction \into Option Ascii = None
    /\ Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction \into Option Ascii = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_utf8_string_ascii_string_retraction
  : forall (s : Ascii.String),
      (s \into Utf8.String) \into Option Ascii.String
      = Some s
  := Utf8.String.Law.conversion.ascii.string.retraction.

Example coding_text_all_delivers_utf8_string_ascii_string_inversion
  : forall (t : Utf8.String) (s : Ascii.String),
      t \into Option Ascii.String = Some s
      -> s \into Utf8.String = t
  := Utf8.String.Law.conversion.ascii.string.inversion.

Example coding_text_all_delivers_utf8_string_ascii_string_case_base
  : Utf8.String.list.into.ascii []%list = Some []%list
  := Utf8.String.Law.conversion.ascii.string.case.base.

Example coding_text_all_delivers_utf8_string_ascii_string_case_recurrence
  : forall (c : Utf8) (rest : List Utf8),
      Utf8.String.list.into.ascii (c :: rest)%list
      = match c \into Option Ascii with
        | Some a => Option.map (List.Cons a) (Utf8.String.list.into.ascii rest)
        | None => None
        end
  := Utf8.String.Law.conversion.ascii.string.case.recurrence.

Example coding_text_all_delivers_utf8_string_ascii_string_length
  : forall (s : Ascii.String),
      Utf8.String.length (s \into Utf8.String)
      = Ascii.String.length s
  := Utf8.String.Law.conversion.ascii.string.preservation.length.

Example coding_text_all_computes_utf8_string_from_ascii_string
  : "ab"%a \into Utf8.String = "ab"%utf8
    /\ (("h"%ac :: (0xe9%byte \into Ascii) :: [])%list \into Ascii.String) \into Utf8.String
        = (("h"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction :: [])%list \into Utf8.String)
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_computes_utf8_string_into_ascii_string
  : (("h"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction :: [])%list \into Utf8.String)
      \into Option Ascii.String
    = Some (("h"%ac :: (0xe9%byte \into Ascii) :: [])%list \into Ascii.String)
  := Identity.reflexivity _.

Example coding_text_all_refuses_utf8_string_into_ascii_string_beyond_latin1
  : (("a"%utf8c :: Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction :: [])%list
      \into Utf8.String) \into Option Ascii.String
    = None
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8_conversion_u32_encoding
  : forall (c : Utf8), Utf8.encode (c \into U32) = c \into \List[Byte]
  := Utf8.Law.conversion.u32.encoding.

Example coding_text_all_delivers_utf8_conversion_u32_decoding
  : forall (u : U32), ~ (Utf8.encode u = []%list) -> Utf8.decode (Utf8.encode u) = u
  := Utf8.Law.conversion.u32.decoding.

Example coding_text_all_delivers_utf8_conversion_u32_section
  : forall (c : Utf8), (c \into U32) \into Option Utf8 = Some c
  := Utf8.Law.conversion.u32.section.

Example coding_text_all_delivers_utf8_conversion_u32_inversion
  : forall (u : U32) (c : Utf8), u \into Option Utf8 = Some c -> c \into U32 = u
  := Utf8.Law.conversion.u32.inversion.

Example coding_text_all_delivers_utf8_conversion_u32_injectivity
  : forall (c : Utf8) (d : Utf8), c \into U32 = d \into U32 -> c = d
  := @Utf8.Law.conversion.u32.injectivity.

Example coding_text_all_computes_utf8_into_u32
  : "A"%utf8c \into U32 = 0x41%u32
    /\ Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction \into U32 = 0x20ac%u32
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_computes_utf8_into_u32_last
  : Utf8.FourBytes 0xf4%byte 0x8f%byte 0xbf%byte 0xbf%byte Assert.introduction \into U32
    = 0x10ffff%u32
  := Identity.reflexivity _.

Example coding_text_all_computes_u32_into_option_utf8
  : 0x41%u32 \into Option Utf8 = Some "A"%utf8c
    /\ 0x20ac%u32 \into Option Utf8
      = Some (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction)
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_computes_utf8_u32_round_trip_last
  : Option.map (\into U32) (0x10ffff%u32 \into Option Utf8) = Some 0x10ffff%u32
  := Identity.reflexivity _.

Example coding_text_all_refuses_u32_into_option_utf8_surrogate
  : 0xd800%u32 \into Option Utf8 = None /\ 0xdfff%u32 \into Option Utf8 = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_refuses_u32_into_option_utf8_beyond_last
  : 0x110000%u32 \into Option Utf8 = None /\ 0xffffffff%u32 \into Option Utf8 = None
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
    /\ (<=>) (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction) "a"%utf8c = Comparison.Greater
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example coding_text_all_computes_utf8_min
  : (\min) "z"%utf8c "0"%utf8c = "0"%utf8c
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8_digit_specification
  : forall (c : Utf8),
      Utf8.test.digit c = true
      <-> (Utf8.OneByte 0x30%byte Assert.introduction <= c /\ c <= Utf8.OneByte 0x39%byte Assert.introduction)%utf8c
  := Utf8.Law.classification.digit.specification.

Example coding_text_all_delivers_utf8_upper_specification
  : forall (c : Utf8),
      Utf8.test.en.upper c = true
      <-> (Utf8.OneByte 0x41%byte Assert.introduction <= c /\ c <= Utf8.OneByte 0x5a%byte Assert.introduction)%utf8c
  := Utf8.Law.classification.upper.specification.

Example coding_text_all_delivers_utf8_lower_specification
  : forall (c : Utf8),
      Utf8.test.en.lower c = true
      <-> (Utf8.OneByte 0x61%byte Assert.introduction <= c /\ c <= Utf8.OneByte 0x7a%byte Assert.introduction)%utf8c
  := Utf8.Law.classification.lower.specification.

Example coding_text_all_delivers_utf8_letter_specification
  : forall (c : Utf8),
      Utf8.test.en.letter c = true <-> Utf8.test.en.upper c = true \/ Utf8.test.en.lower c = true
  := Utf8.Law.classification.letter.specification.

Example coding_text_all_delivers_utf8_whitespace_specification
  : forall (c : Utf8),
      Utf8.test.whitespace c = true
      <-> c = Utf8.OneByte 0x20%byte Assert.introduction
        \/ (Utf8.OneByte 0x09%byte Assert.introduction <= c /\ c <= Utf8.OneByte 0x0d%byte Assert.introduction)%utf8c
  := Utf8.Law.classification.whitespace.specification.

Example coding_text_all_delivers_utf8_exclusion
  : forall (c : Utf8), (Utf8.test.en.upper c) \and (Utf8.test.en.lower c) = false
  := Utf8.Law.classification.exclusion.

Example coding_text_all_delivers_utf8_ascii_classification_upper
  : forall (a : Ascii), Utf8.test.en.upper (a \into Utf8) = Ascii.test.en.upper a
  := Utf8.Law.conversion.ascii.classification.upper.

Example coding_text_all_delivers_utf8_ascii_classification_lower
  : forall (a : Ascii), Utf8.test.en.lower (a \into Utf8) = Ascii.test.en.lower a
  := Utf8.Law.conversion.ascii.classification.lower.

Example coding_text_all_delivers_utf8_ascii_casing_en_upper
  : forall (a : Ascii),
      Utf8.case.en.upper (a \into Utf8)
      = (Ascii.case.en.upper a) \into Utf8
  := Utf8.Law.conversion.ascii.casing.en.upper.

Example coding_text_all_delivers_utf8_ascii_casing_en_lower
  : forall (a : Ascii),
      Utf8.case.en.lower (a \into Utf8)
      = (Ascii.case.en.lower a) \into Utf8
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
    /\ Utf8.test.en.letter (Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction) = false
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example coding_text_all_computes_utf8_case
  : Utf8.case.en.upper "a"%utf8c = "A"%utf8c
    /\ Utf8.case.en.upper "1"%utf8c = "1"%utf8c
    /\ Utf8.case.en.lower "Q"%utf8c = "q"%utf8c
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example coding_text_all_computes_utf8_case_beyond_ascii
  : Utf8.case.en.upper (Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction)
    = Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction
    /\ Utf8.case.en.lower (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction)
        = Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction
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
      (("a"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction :: [])%list \into Utf8.String)
    = (("A"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte Assert.introduction :: [])%list \into Utf8.String)
  := Identity.reflexivity _.

Example coding_text_all_delivers_utf8_string_getting_specification
  : forall (s : Utf8.String) (i : Nat0.Fast),
      (forsome (c : Utf8), Utf8.String.get s i = Some c) <-> (i < Utf8.String.length s)%nat0_fast
  := Utf8.String.Law.getting.specification.

Example coding_text_all_delivers_utf8_string_getting_left
  : forall (s : Utf8.String) (t : Utf8.String) (i : Nat0.Fast),
      (i < Utf8.String.length s)%nat0_fast -> Utf8.String.get (s ++ t)%utf8 i = Utf8.String.get s i
  := Utf8.String.Law.getting.left.invariance.

Example coding_text_all_delivers_utf8_string_getting_right
  : forall (s : Utf8.String) (t : Utf8.String) (i : Nat0.Fast),
      Utf8.String.get (s ++ t)%utf8 (Utf8.String.length s + i)%nat0_fast = Utf8.String.get t i
  := Utf8.String.Law.getting.right.translation.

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
      (("a"%utf8c :: Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction :: "b"%utf8c :: [])%list
        \into Utf8.String)
      2%nat0_fast_decimal
    = Some "b"%utf8c
    /\ Utf8.String.get "abc"%utf8 3%nat0_fast_decimal = None
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_computes_utf8_string_substring
  : Utf8.String.substring "Hello, World"%utf8 7%nat0_fast_decimal 5%nat0_fast_decimal = "World"%utf8
    /\ Utf8.String.substring
        (("a"%utf8c
          :: Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction
          :: "b"%utf8c
          :: [])%list \into Utf8.String)
        1%nat0_fast_decimal 1%nat0_fast_decimal
        = ((Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction :: [])%list \into Utf8.String)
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
        ((Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte Assert.introduction :: [])%list \into Utf8.String)
        "z"%utf8
        = Comparison.Greater
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example coding_text_all_computes_utf8_string_min
  : (\min) "pear"%utf8 "peach"%utf8 = "peach"%utf8
  := Identity.reflexivity _.

Example coding_text_all_computes_ascii_string_belongs_to
  : Ascii.String.belongs_to "b"%ac "abc"%a = true
    /\ Ascii.String.belongs_to "B"%ac "abc"%a = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_ascii_string_membership_reflection
  : forall (c : Ascii) (s : Ascii.String),
      Assert (Ascii.String.belongs_to c s) <-> c \in s
  := Ascii.String.Law.membership.reflection.

Example coding_text_all_computes_utf8_string_belongs_to
  : Utf8.String.belongs_to "b"%utf8c "abc"%utf8 = true
    /\ Utf8.String.belongs_to "B"%utf8c "abc"%utf8 = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_text_all_delivers_utf8_string_membership_reflection
  : forall (c : Utf8) (s : Utf8.String),
      Assert (Utf8.String.belongs_to c s) <-> c \in s
  := Utf8.String.Law.membership.reflection.

Example coding_text_all_delivers_membership_specification
  : (forall (c : Ascii) (s : Ascii.String), c \in s <-> c \in (s \into \List[Ascii]))
    /\ (forall (c : Utf8) (s : Utf8.String), c \in s <-> c \in (s \into \List[Utf8]))
  := Ascii.String.Law.membership.specification \conj Utf8.String.Law.membership.specification.

Example coding_text_all_delivers_string_sections
  : (forall (s : Ascii.String) (t : Ascii.String), (++)%a s t = (s ++ t)%a)
    /\ (forall (s : Utf8.String) (t : Utf8.String), (++)%utf8 s t = (s ++ t)%utf8)
  := (fun (s : Ascii.String) (t : Ascii.String) . Identity.reflexivity _)
       \conj (fun (s : Utf8.String) (t : Utf8.String) . Identity.reflexivity _).
