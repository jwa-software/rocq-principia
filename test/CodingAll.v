(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.All.

Example coding_all_delivers_bit
  : forall (b : Bit), (b ^. b)%bit = 0%bit
  := Bit.Law.sejunction.irreflexivity.

Example coding_all_delivers_cancellative_from_group
  : forall (x : U8) (y : U8) (z : U8),
      (U8.add x y = U8.add x z -> y = z)
      /\ (U8.add x y = U8.add z y -> x = z)
  := Cancellative.cancellativity.

Example coding_all_delivers_bit_and_idempotent
  : forall (b : Bit), Bit.and b b = b
  := Idempotent.idempotence.

Example coding_all_delivers_bit_or_idempotent
  : forall (b : Bit), Bit.or b b = b
  := Idempotent.idempotence.

Example coding_all_delivers_byte_and_idempotent
  : forall (x : Byte), Byte.and x x = x
  := Idempotent.idempotence.

Example coding_all_delivers_byte_or_idempotent
  : forall (x : Byte), Byte.or x x = x
  := Idempotent.idempotence.

Example coding_all_delivers_u8_tests
  : forall (m : U8) (n : U8),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : U8) (n : U8) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_u16_tests
  : forall (m : U16) (n : U16),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : U16) (n : U16) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_u32_tests
  : forall (m : U32) (n : U32),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : U32) (n : U32) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_u64_tests
  : forall (m : U64) (n : U64),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : U64) (n : U64) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_i8_tests
  : forall (m : I8) (n : I8),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : I8) (n : I8) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_i16_tests
  : forall (m : I16) (n : I16),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : I16) (n : I16) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_i32_tests
  : forall (m : I32) (n : I32),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : I32) (n : I32) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_i64_tests
  : forall (m : I64) (n : I64),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : I64) (n : I64) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_ascii_tests
  : forall (m : Ascii) (n : Ascii),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : Ascii) (n : Ascii) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_ascii_string_tests
  : forall (m : Ascii.String) (n : Ascii.String),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : Ascii.String) (n : Ascii.String) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_utf8_tests
  : forall (m : Utf8) (n : Utf8),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : Utf8) (n : Utf8) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_utf8_string_tests
  : forall (m : Utf8.String) (n : Utf8.String),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : Utf8.String) (n : Utf8.String) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_month_tests
  : forall (m : Month) (n : Month),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : Month) (n : Month) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_date_tests
  : forall (m : Date) (n : Date),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : Date) (n : Date) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_weekday_tests
  : forall (m : Weekday) (n : Weekday),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : Weekday) (n : Weekday) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_iso_week_date_tests
  : forall (m : IsoWeekDate) (n : IsoWeekDate),
      Ordered.greater_than m n = Ordered.less_than n m
      /\ Ordered.greater_than_or_equal_to m n = Ordered.less_than_or_equal_to n m
  := fun (m : IsoWeekDate) (n : IsoWeekDate) .
      conjoin (Ordered.Law.order.strict.transposition m n), (Ordered.Law.order.transposition m n).

Example coding_all_delivers_month_equal_to_min_max
  : forall (m : Month) (n : Month),
      (Comparable.equal_to m n = true <-> m = n)
      /\ Ordered.min m n = Ordered.min n m /\ Ordered.max m n = Ordered.max n m
  := fun (m : Month) (n : Month) .
      conjoin (Comparable.reflection m n),
        (conjoin (Ordered.Law.minimum.commutativity m n), (Ordered.Law.maximum.commutativity m n)).

Example coding_all_delivers_date_equal_to_min_max
  : forall (m : Date) (n : Date),
      (Comparable.equal_to m n = true <-> m = n)
      /\ Ordered.min m n = Ordered.min n m /\ Ordered.max m n = Ordered.max n m
  := fun (m : Date) (n : Date) .
      conjoin (Comparable.reflection m n),
        (conjoin (Ordered.Law.minimum.commutativity m n), (Ordered.Law.maximum.commutativity m n)).

Example coding_all_delivers_weekday_equal_to_min_max
  : forall (m : Weekday) (n : Weekday),
      (Comparable.equal_to m n = true <-> m = n)
      /\ Ordered.min m n = Ordered.min n m /\ Ordered.max m n = Ordered.max n m
  := fun (m : Weekday) (n : Weekday) .
      conjoin (Comparable.reflection m n),
        (conjoin (Ordered.Law.minimum.commutativity m n), (Ordered.Law.maximum.commutativity m n)).

Example coding_all_delivers_iso_week_date_equal_to_min_max
  : forall (m : IsoWeekDate) (n : IsoWeekDate),
      (Comparable.equal_to m n = true <-> m = n)
      /\ Ordered.min m n = Ordered.min n m
      /\ Ordered.max m n = Ordered.max n m
  := fun (m : IsoWeekDate) (n : IsoWeekDate) .
      conjoin (Comparable.reflection m n),
        (conjoin (Ordered.Law.minimum.commutativity m n), (Ordered.Law.maximum.commutativity m n)).

Example coding_all_delivers_endian_comparable
  : forall (a : Endian) (b : Endian),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Endian) (b : Endian) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_bit_comparable
  : forall (a : Bit) (b : Bit),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Bit) (b : Bit) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_byte_comparable
  : forall (a : Byte) (b : Byte),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Byte) (b : Byte) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_w16_comparable
  : forall (a : Word.W16) (b : Word.W16),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Word.W16) (b : Word.W16) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_w32_comparable
  : forall (a : Word.W32) (b : Word.W32),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Word.W32) (b : Word.W32) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_w64_comparable
  : forall (a : Word.W64) (b : Word.W64),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Word.W64) (b : Word.W64) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_w128_comparable
  : forall (a : Word.W128) (b : Word.W128),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Word.W128) (b : Word.W128) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_literal_byte_comparable
  : forall (a : Literal.Byte) (b : Literal.Byte),
      (Comparable.equal_to a b = true <-> a = b)
      /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Literal.Byte) (b : Literal.Byte) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_u8_comparable
  : forall (a : U8) (b : U8),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : U8) (b : U8) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_u16_comparable
  : forall (a : U16) (b : U16),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : U16) (b : U16) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_u32_comparable
  : forall (a : U32) (b : U32),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : U32) (b : U32) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_u64_comparable
  : forall (a : U64) (b : U64),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : U64) (b : U64) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_i8_comparable
  : forall (a : I8) (b : I8),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : I8) (b : I8) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_i16_comparable
  : forall (a : I16) (b : I16),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : I16) (b : I16) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_i32_comparable
  : forall (a : I32) (b : I32),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : I32) (b : I32) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_i64_comparable
  : forall (a : I64) (b : I64),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : I64) (b : I64) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_ascii_comparable
  : forall (a : Ascii) (b : Ascii),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Ascii) (b : Ascii) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_ascii_string_comparable
  : forall (a : Ascii.String) (b : Ascii.String),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Ascii.String) (b : Ascii.String) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_utf8_comparable
  : forall (a : Utf8) (b : Utf8),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Utf8) (b : Utf8) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_utf8_string_comparable
  : forall (a : Utf8.String) (b : Utf8.String),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Utf8.String) (b : Utf8.String) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_month_comparable
  : forall (a : Month) (b : Month),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Month) (b : Month) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_weekday_comparable
  : forall (a : Weekday) (b : Weekday),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Weekday) (b : Weekday) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_date_comparable
  : forall (a : Date) (b : Date),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Date) (b : Date) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_iso_week_date_comparable
  : forall (a : IsoWeekDate) (b : IsoWeekDate),
      (Comparable.equal_to a b = true <-> a = b)
      /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : IsoWeekDate) (b : IsoWeekDate) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_delivers_json
  : Json
  := Json.Object
      (("a"%utf8 \product
        (Json.Array
          (Json.Null
            :: Json.Boolean true
            :: Json.Number 15%nat_fast_decimal (- 1%nat0_fast_decimal)%b
            :: Json.String "b"%utf8
            :: [])%list))
        :: [])%list.

Example coding_all_delivers_json_induction
  : forall (P : Json -> Prop),
      P Json.Null ->
      (forall (b : Bool), P (Json.Boolean b)) ->
      (forall (significand : Bin.Signed) (exponent : Bin.Signed),
        P (Json.Number significand exponent)) ->
      (forall (s : Utf8.String), P (Json.String s)) ->
      (forall (l : List Json), List.All P l -> P (Json.Array l)) ->
      (forall (l : List (Utf8.String \Product Json)),
        List.All (fun (p : Utf8.String \Product Json) . P (\pi_2 p)) l
        -> P (Json.Object l)) ->
      (forall (j : Json), P j)
  := Json.induction.

Example coding_all_delivers_json_error_induction
  : forall (P : Json.Error -> Prop),
      P Json.Error.UnexpectedEnd ->
      P Json.Error.UnexpectedCharacter ->
      P Json.Error.InvalidEscape ->
      P Json.Error.LoneSurrogate ->
      P Json.Error.ControlCharacter ->
      P Json.Error.TrailingInput ->
      P Json.Error.OutOfFuel ->
      forall (e : Json.Error), P e
  := Json.Error.induction.

Example coding_all_delivers_json_classification_null_specification
  : forall (j : Json), Json.test.null j = true <-> j = Json.Null
  := Json.Law.classification.null.specification.

Example coding_all_delivers_json_classification_boolean_specification
  : forall (j : Json), Json.test.boolean j = true <-> forsome (b : Bool), j = Json.Boolean b
  := Json.Law.classification.boolean.specification.

Example coding_all_delivers_json_classification_number_specification
  : forall (j : Json),
      Json.test.number j = true
      <-> forsome (significand : Bin.Signed) (exponent : Bin.Signed),
            j = Json.Number significand exponent
  := Json.Law.classification.number.specification.

Example coding_all_delivers_json_classification_string_specification
  : forall (j : Json), Json.test.string j = true <-> forsome (s : Utf8.String), j = Json.String s
  := Json.Law.classification.string.specification.

Example coding_all_delivers_json_classification_array_specification
  : forall (j : Json), Json.test.array j = true <-> forsome (l : List Json), j = Json.Array l
  := Json.Law.classification.array.specification.

Example coding_all_delivers_json_classification_object_specification
  : forall (j : Json),
      Json.test.object j = true
      <-> forsome (l : List (Utf8.String \Product Json)), j = Json.Object l
  := Json.Law.classification.object.specification.

Example coding_all_delivers_json_boolean_injectivity
  : forall (b1 : Bool) (b2 : Bool), Json.Boolean b1 = Json.Boolean b2 -> b1 = b2
  := @Json.Law.boolean.injectivity.

Example coding_all_delivers_json_boolean_specification
  : forall (j : Json) (b : Bool), Json.boolean j = Some b <-> j = Json.Boolean b
  := Json.Law.boolean.specification.

Example coding_all_delivers_json_number_injectivity
  : forall (significand1 : Bin.Signed) (exponent1 : Bin.Signed)
      (significand2 : Bin.Signed) (exponent2 : Bin.Signed),
      Json.Number significand1 exponent1 = Json.Number significand2 exponent2 ->
      significand1 = significand2 /\ exponent1 = exponent2
  := @Json.Law.number.injectivity.

Example coding_all_delivers_json_number_specification
  : forall (j : Json) (significand : Bin.Signed) (exponent : Bin.Signed),
      Json.number j = Some (significand \product exponent) <-> j = Json.Number significand exponent
  := Json.Law.number.specification.

Example coding_all_delivers_json_string_injectivity
  : forall (s1 : Utf8.String) (s2 : Utf8.String), Json.String s1 = Json.String s2 -> s1 = s2
  := @Json.Law.string.injectivity.

Example coding_all_delivers_json_string_specification
  : forall (j : Json) (s : Utf8.String), Json.string j = Some s <-> j = Json.String s
  := Json.Law.string.specification.

Example coding_all_delivers_json_array_injectivity
  : forall (l1 : List Json) (l2 : List Json), Json.Array l1 = Json.Array l2 -> l1 = l2
  := @Json.Law.array.injectivity.

Example coding_all_delivers_json_array_specification
  : forall (j : Json) (l : List Json), Json.array j = Some l <-> j = Json.Array l
  := Json.Law.array.specification.

Example coding_all_delivers_json_object_injectivity
  : forall (l1 : List (Utf8.String \Product Json)) (l2 : List (Utf8.String \Product Json)),
      Json.Object l1 = Json.Object l2 -> l1 = l2
  := @Json.Law.object.injectivity.

Example coding_all_delivers_json_object_specification
  : forall (j : Json) (l : List (Utf8.String \Product Json)),
      Json.object j = Some l <-> j = Json.Object l
  := Json.Law.object.specification.

Example coding_all_computes_json_member
  : Json.member "b"%utf8
      (Json.Object
        (("a"%utf8 \product Json.Null)
          :: ("b"%utf8 \product (Json.Boolean true))
          :: ("b"%utf8 \product (Json.Boolean false))
          :: [])%list)
    = Some (Json.Boolean false)
    /\ Json.member "c"%utf8 coding_all_delivers_json = None
    /\ Json.member "a"%utf8 (Json.Boolean true) = None
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example coding_all_delivers_json_member_absence
  : forall (name : Utf8.String) (j : Json), Json.test.object j = false -> Json.member name j = None
  := Json.Law.member.absence.

Example coding_all_delivers_json_member_projection
  : forall (name : Utf8.String) (l : List (Utf8.String \Product Json)),
      Json.member name (Json.Object l)
      = Map.Sorted.find name (Map.Sorted.convert.from.list l)
  := Json.Law.member.projection.

Example coding_all_delivers_json_member_retrieval
  : forall (name : Utf8.String) (l : List (Utf8.String \Product Json)) (v : Json),
      Json.member name (Json.Object (List.append l (name \product v))) = Some v
  := Json.Law.member.retrieval.

Example coding_all_delivers_json_member_independence
  : forall (name : Utf8.String) (l : List (Utf8.String \Product Json))
      (p : Utf8.String \Product Json),
      ~ (name = \pi_1 p) ->
      Json.member name (Json.Object (List.append l p)) = Json.member name (Json.Object l)
  := Json.Law.member.independence.

Example coding_all_computes_json_select
  : Json.select
      (Json.Selector.Name "a"%utf8 :: Json.Selector.Index 0%nat0_fast_decimal :: [])%list
      coding_all_delivers_json
    = Some Json.Null
    /\ Json.select
        (Json.Selector.Name "a"%utf8 :: Json.Selector.Index 3%nat0_fast_decimal :: [])%list
        coding_all_delivers_json
        = Some (Json.String "b"%utf8)
    /\ Json.select (Json.Selector.Index 0%nat0_fast_decimal :: [])%list coding_all_delivers_json
        = None
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Example coding_all_delivers_json_selector_induction
  : forall (P : Json.Selector -> Prop),
      (forall (name : Utf8.String), P (Json.Selector.Name name)) ->
      (forall (index : Nat0.Fast), P (Json.Selector.Index index)) ->
      forall (s : Json.Selector), P s
  := Json.Selector.induction.

Example coding_all_delivers_json_selection_identity
  : forall (j : Json), Json.select []%list j = Some j
  := Json.Law.selection.identity.

Example coding_all_delivers_json_selection_composition_over_concatenation
  : forall (p : Json.Path) (q : Json.Path) (j : Json),
      Json.select (p ++ q)%list j
      = match Json.select p j with
        | Some k => Json.select q k
        | None   => None
        end
  := Json.Law.selection.composition.over.concatenation.

Example coding_all_delivers_json_selection_name
  : forall (n : Utf8.String) (j : Json),
      Json.select (Json.Selector.Name n :: [])%list j = Json.member n j
  := Json.Law.selection.name.

Example coding_all_delivers_json_selection_index
  : forall (i : Nat0.Fast) (l : List Json),
      Json.select (Json.Selector.Index i :: [])%list (Json.Array l) = List.nth l i
  := Json.Law.selection.index.

Example coding_all_delivers_json_test_null_of_null
  : Json.test.null Json.Null = true
  := Identity.reflexivity _.

Example coding_all_delivers_json_test_null_of_a_boolean
  : Json.test.null (Json.Boolean false) = false
  := Identity.reflexivity _.

Example coding_all_delivers_json_test_boolean_of_a_boolean
  : Json.test.boolean (Json.Boolean false) = true
  := Identity.reflexivity _.

Example coding_all_delivers_json_test_boolean_of_null
  : Json.test.boolean Json.Null = false
  := Identity.reflexivity _.

Example coding_all_delivers_json_test_number_of_a_number
  : Json.test.number (Json.Number 15%nat_fast_decimal (- 1%nat0_fast_decimal)%b) = true
  := Identity.reflexivity _.

Example coding_all_delivers_json_test_number_of_a_string
  : Json.test.number (Json.String "1"%utf8) = false
  := Identity.reflexivity _.

Example coding_all_delivers_json_test_string_of_a_string
  : Json.test.string (Json.String "b"%utf8) = true
  := Identity.reflexivity _.

Example coding_all_delivers_json_test_string_of_an_array
  : Json.test.string (Json.Array []%list) = false
  := Identity.reflexivity _.

Example coding_all_delivers_json_test_array_of_an_array
  : Json.test.array (Json.Array []%list) = true
  := Identity.reflexivity _.

Example coding_all_delivers_json_test_array_of_an_object
  : Json.test.array (Json.Object []%list) = false
  := Identity.reflexivity _.

Example coding_all_delivers_json_test_object_of_an_object
  : Json.test.object (Json.Object []%list) = true
  := Identity.reflexivity _.

Example coding_all_delivers_json_test_object_of_an_array
  : Json.test.object (Json.Array []%list) = false
  := Identity.reflexivity _.

Example coding_all_delivers_json_boolean_of_a_boolean
  : Json.boolean (Json.Boolean true) = Some true
  := Identity.reflexivity _.

Example coding_all_delivers_json_boolean_of_null
  : Json.boolean Json.Null = None
  := Identity.reflexivity _.

Example coding_all_delivers_json_number_of_a_number
  : Json.number (Json.Number 15%nat_fast_decimal (- 1%nat0_fast_decimal)%b)
    = Some ((Bin.Signed.Positive 15%nat_fast_decimal) \product (- 1%nat0_fast_decimal)%b)
  := Identity.reflexivity _.

Example coding_all_delivers_json_string_of_a_string
  : Json.string (Json.String "b"%utf8) = Some "b"%utf8
  := Identity.reflexivity _.

Example coding_all_delivers_json_array_of_an_array
  : Json.array (Json.Array (Json.Null :: [])%list) = Some (Json.Null :: [])%list
  := Identity.reflexivity _.

Example coding_all_delivers_json_array_of_an_object
  : Json.array (Json.Object []%list) = None
  := Identity.reflexivity _.

Example coding_all_delivers_json_object_of_an_object
  : Json.object (Json.Object (("a"%utf8 \product Json.Null) :: [])%list)
    = Some (("a"%utf8 \product Json.Null) :: [])%list
  := Identity.reflexivity _.

Example coding_all_delivers_json_equality_reflection
  : forall (j : Json) (k : Json), Json.equal_to j k = true <-> j = k
  := Json.Law.equality.reflection.

Example coding_all_delivers_json_comparable
  : forall (a : Json) (b : Json),
      (Comparable.equal_to a b = true <-> a = b) /\ (Comparable.equal_to a b = false <-> ~ (a = b))
  := fun (a : Json) (b : Json) .
      conjoin (Comparable.reflection a b), (Comparable.Law.equality.refutation a b).

Example coding_all_computes_json_equal_of_one_value
  : Comparable.equal_to coding_all_delivers_json coding_all_delivers_json = true
  := Identity.reflexivity _.

Example coding_all_computes_json_equal_of_two_kinds
  : Comparable.equal_to Json.Null (Json.Boolean false) = false
  := Identity.reflexivity _.

Example coding_all_computes_json_equal_of_two_forms_of_a_number
  : Comparable.equal_to
      (Json.Number 15%nat_fast_decimal (- 1%nat0_fast_decimal)%b)
      (Json.Number 150%nat_fast_decimal (- 2%nat0_fast_decimal)%b)
    = false
  := Identity.reflexivity _.

Example coding_all_computes_json_equal_of_two_orders_of_members
  : Comparable.equal_to
      (Json.Object (("a"%utf8 \product Json.Null) :: ("b"%utf8 \product Json.Null) :: [])%list)
      (Json.Object (("b"%utf8 \product Json.Null) :: ("a"%utf8 \product Json.Null) :: [])%list)
    = false
  := Identity.reflexivity _.

Example coding_all_computes_json_equal_in_a_list
  : Comparable.equal_to (Json.Null :: Json.Boolean true :: [])%list
      (Json.Null :: Json.Boolean true :: [])%list
    = true
  := Identity.reflexivity _.

Example coding_all_computes_utf8_string_convert_from_dec
  : Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec 1111%nat_fast) = "15"%utf8
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_into_utf8_string
  : Json.convert.into.utf8.string coding_all_delivers_json = "{""a"":[null,true,15e-1,""b""]}"%utf8
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_into_utf8_string_of_numbers
  : Json.convert.into.utf8.string
      (Json.Array
        (Json.Number 42%nat_fast_decimal 0%b
          :: Json.Number (- 7%nat0_fast_decimal)%b 3%nat_fast_decimal
          :: Json.Number 0%b 0%b
          :: [])%list)
    = "[42,-7e3,0]"%utf8
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_into_utf8_string_of_empty_containers
  : Json.convert.into.utf8.string
      (Json.Object
        (("x"%utf8 \product Json.Array []%list)
          :: ("y"%utf8 \product Json.Object []%list)
          :: [])%list)
    = "{""x"":[],""y"":{}}"%utf8
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_into_utf8_string_of_escapes
  : Json.convert.into.utf8.string (Json.String "a""b\c/"%utf8) = """a\""b\\c/"""%utf8
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_into_utf8_string_of_control_characters
  : Json.convert.into.utf8.string
      (Json.String
        (Utf8.String.convert.from.list
          (Utf8.convert.from.ascii (Ascii.convert.from.byte 0x0A%byte)
            :: Utf8.convert.from.ascii (Ascii.convert.from.byte 0x01%byte)
            :: Utf8.convert.from.ascii (Ascii.convert.from.byte 0x1F%byte)
            :: [])%list))
    = """\n\u0001\u001f"""%utf8
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_into_utf8_string_of_a_character_past_ascii
  : Json.convert.into.utf8.string
      (Json.String (Utf8.String.convert.from.list (Utf8.convert.from.ascii (Ascii.convert.from.byte 0xE9%byte) :: [])%list))
    = (""""
      ++ Utf8.String.convert.from.list (Utf8.convert.from.ascii (Ascii.convert.from.byte 0xE9%byte) :: [])%list
      ++ """")%utf8
  := Identity.reflexivity _.

Example coding_all_delivers_json_reading_digits_inversion
  : forall (d : Literal.DEC.Unsigned) (l : List Utf8),
      Json.read.digits l = (Literal.DEC.Unsigned.End \product l) ->
      Json.read.digits (Utf8.String.convert.into.list (Utf8.String.convert.from.dec d) ++ l)%list = (d \product l)
  := Json.Law.reading.digits.inversion.

Example coding_all_delivers_json_reading_integer_inversion
  : forall (p : Nat.Fast) (l : List Utf8),
      Json.read.digits l = (Literal.DEC.Unsigned.End \product l) ->
      Json.read.integer (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p)) ++ l)%list
      = Ok ((Nat.Fast.convert.into.dec p) \product l)
  := Json.Law.reading.integer.inversion.

Example coding_all_delivers_json_reading_number_inversion
  : forall (m : Bin.Signed) (x : Bin.Signed) (l : List Utf8),
      Json.read.digits l = (Literal.DEC.Unsigned.End \product l) ->
      Json.read.fraction l = Ok (None \product l) ->
      Json.read.exponent l = Ok (Bin.Signed.Zero \product l) ->
      Json.read.number (Utf8.String.convert.into.list (Json.convert.into.utf8.string (Json.Number m x)) ++ l)%list
      = Ok ((m \product x) \product l)
  := Json.Law.reading.number.inversion.

Example coding_all_delivers_json_reading_character_inversion
  : forall (c : Utf8) (l : List Utf8),
      Json.read.characters (Utf8.String.convert.into.list (Json.escape c) ++ l)%list
      = Result.map (Product.map.first (fun (s : List Utf8) . (c :: s)%list))
          (Json.read.characters l)
  := Json.Law.reading.character.inversion.

Example coding_all_delivers_json_reading_characters_inversion
  : forall (cs : List Utf8) (l : List Utf8),
      Json.read.characters
        (Utf8.String.convert.into.list
          (List.fold.right (fun (c : Utf8) (rest : Utf8.String) . (Json.escape c ++ rest)%utf8)
            Utf8.String.empty cs)
          ++ (Utf8.String.convert.into.list """"%utf8 ++ l))%list
      = Ok (cs \product l)
  := Json.Law.reading.characters.inversion.

Example coding_all_delivers_json_reading_string_inversion
  : forall (s : Utf8.String) (l : List Utf8),
      Json.read.string (Utf8.String.convert.into.list (Json.quote s) ++ l)%list = Ok (s \product l)
  := Json.Law.reading.string.inversion.

Example coding_all_delivers_json_fuel_unfolding
  : forall (f : Nat.Fast) (c : Utf8) (l : List Utf8),
      Json.fuel f (c :: l)%list = (++ (++ (Json.fuel f l)))%nat_fast
  := Json.Law.fuel.unfolding.

Example coding_all_delivers_json_fuel_successor
  : forall (f : Nat.Fast) (l : List Utf8),
      Json.fuel (++ f)%nat_fast l = (++ (Json.fuel f l))%nat_fast
  := Json.Law.fuel.successor.

Example coding_all_delivers_json_fuel_concatenation
  : forall (f : Nat.Fast) (p : List Utf8) (r : List Utf8),
      Json.fuel f (p ++ r)%list = Json.fuel (Json.fuel f p) r
  := Json.Law.fuel.concatenation.

Example coding_all_delivers_json_fuel_succession
  : forall (f : Nat.Fast),
      Json.read.iterate (++ f)%nat_fast Json.read.exhausted
      = Json.read.step (Json.read.iterate f Json.read.exhausted)
  := Json.Law.fuel.succession.

Example coding_all_delivers_json_fuel_decomposition
  : forall (g : Nat.Fast) (R : Json.read.Readers),
      forsome (R' : Json.read.Readers), Json.read.iterate g R = Json.read.step R'
  := Json.Law.fuel.decomposition.

Example coding_all_delivers_json_reading_whitespace_consumption
  : forall (l : List Utf8), forsome (p : List Utf8), l = (p ++ List.drop.while Json.test.whitespace l)%list
  := Json.Law.reading.whitespace.consumption.

Example coding_all_delivers_json_reading_literal_consumption
  : forall (w : List Utf8) (l : List Utf8) (r : List Utf8),
      Json.read.literal w l = Ok r -> forsome (p : List Utf8), l = (p ++ r)%list
  := Json.Law.reading.literal.consumption.

Example coding_all_delivers_json_reading_digits_consumption
  : forall (l : List Utf8),
      forsome (p : List Utf8), l = (p ++ \pi_2 (Json.read.digits l))%list
  := Json.Law.reading.digits.consumption.

Example coding_all_delivers_json_reading_integer_consumption
  : forall (l : List Utf8) (i : Literal.DEC.Unsigned) (r : List Utf8),
      Json.read.integer l = Ok (i \product r) ->
      forsome (p : List Utf8), l = (p ++ r)%list
  := Json.Law.reading.integer.consumption.

Example coding_all_delivers_json_reading_fraction_consumption
  : forall (l : List Utf8) (f : Option Literal.DEC.Unsigned) (r : List Utf8),
      Json.read.fraction l = Ok (f \product r) ->
      forsome (p : List Utf8), l = (p ++ r)%list
  := Json.Law.reading.fraction.consumption.

Example coding_all_delivers_json_reading_number_consumption
  : forall (l : List Utf8) (n : Bin.Signed \Product Bin.Signed) (r : List Utf8),
      Json.read.number l = Ok (n \product r) ->
      forsome (p : List Utf8), l = (p ++ r)%list
  := Json.Law.reading.number.consumption.

Example coding_all_delivers_json_reading_characters_consumption
  : forall (l : List Utf8) (cs : List Utf8) (r : List Utf8),
      Json.read.characters l = Ok (cs \product r) ->
      forsome (p : List Utf8), l = (p ++ r)%list
  := Json.Law.reading.characters.consumption.

Example coding_all_delivers_json_reading_string_consumption
  : forall (l : List Utf8) (s : Utf8.String) (r : List Utf8),
      Json.read.string l = Ok (s \product r) ->
      forsome (p : List Utf8), l = (p ++ r)%list
  := Json.Law.reading.string.consumption.

Example coding_all_delivers_json_reading_primitive_consumption
  : forall (l : List Utf8) (v : Json) (r : List Utf8),
      Json.read.primitive l = Ok (v \product r) ->
      forsome (p : List Utf8), l = (p ++ r)%list
  := Json.Law.reading.primitive.consumption.

Example coding_all_delivers_json_reading_value_consumption
  : forall (f : Nat.Fast),
      (forall (l : List Utf8) (v : Json) (r : List Utf8),
        Json.read.value f l = Ok (v \product r) ->
        forsome (p : List Utf8), l = (p ++ r)%list)
      /\ (forall (l : List Utf8) (vs : List Json) (r : List Utf8),
            Json.read.elements f l = Ok (vs \product r) ->
            forsome (p : List Utf8), l = (p ++ r)%list)
      /\ (forall (l : List Utf8) (ms : List (Utf8.String \Product Json)) (r : List Utf8),
            Json.read.members f l = Ok (ms \product r) ->
            forsome (p : List Utf8), l = (p ++ r)%list)
  := Json.Law.reading.value.consumption.

Example coding_all_delivers_json_reading_value_inversion
  : forall (v : Json) (f : Nat.Fast) (l : List Utf8),
      Json.read.digits l = (Literal.DEC.Unsigned.End \product l) ->
      Json.read.fraction l = Ok (None \product l) ->
      Json.read.exponent l = Ok (Bin.Signed.Zero \product l) ->
      Json.read.value (Json.fuel f (Utf8.String.convert.into.list (Json.convert.into.utf8.string v) ++ l)%list)
        (Utf8.String.convert.into.list (Json.convert.into.utf8.string v) ++ l)%list
      = Ok (v \product l)
  := Json.Law.reading.value.inversion.

Example coding_all_delivers_json_reading_value_sufficiency
  : forall (f : Nat.Fast) (l : List Utf8),
      Json.read.value (Json.fuel f l) l
      = Json.read.value (Json.fuel 1%nat_fast l) l
  := Json.Law.reading.value.sufficiency.

Example coding_all_delivers_json_conversion_utf8_string_fast_section
  : forall (v : Json), Json.convert.from.utf8.string.fast (Json.convert.into.utf8.string v) = Ok v
  := Json.Law.conversion.utf8.string.fast.section.

Example coding_all_delivers_json_reading_literal_inexhaustibility
  : forall (w : List Utf8) (l : List Utf8) (r : List Utf8),
      ~ (Json.read.literal w l = Error (Json.Error.OutOfFuel \product r))
  := Json.Law.reading.literal.inexhaustibility.

Example coding_all_delivers_json_reading_integer_inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (Json.read.integer l = Error (Json.Error.OutOfFuel \product r))
  := Json.Law.reading.integer.inexhaustibility.

Example coding_all_delivers_json_reading_fraction_inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (Json.read.fraction l = Error (Json.Error.OutOfFuel \product r))
  := Json.Law.reading.fraction.inexhaustibility.

Example coding_all_delivers_json_reading_number_inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (Json.read.number l = Error (Json.Error.OutOfFuel \product r))
  := Json.Law.reading.number.inexhaustibility.

Example coding_all_delivers_json_reading_characters_inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (Json.read.characters l = Error (Json.Error.OutOfFuel \product r))
  := Json.Law.reading.characters.inexhaustibility.

Example coding_all_delivers_json_reading_string_inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (Json.read.string l = Error (Json.Error.OutOfFuel \product r))
  := Json.Law.reading.string.inexhaustibility.

Example coding_all_delivers_json_reading_primitive_inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (Json.read.primitive l = Error (Json.Error.OutOfFuel \product r))
  := Json.Law.reading.primitive.inexhaustibility.

Example coding_all_delivers_json_conversion_utf8_string_fast_inexhaustibility
  : forall (s : Utf8.String) (n : Nat0.Fast),
      ~ (Json.convert.from.utf8.string.fast s = Error (Json.Error.OutOfFuel \product n))
  := Json.Law.conversion.utf8.string.fast.inexhaustibility.

Example coding_all_delivers_json_conversion_utf8_string_agreement
  : forall (s : Utf8.String), Json.convert.from.utf8.string s = Json.convert.from.utf8.string.fast s
  := Json.Law.conversion.utf8.string.agreement.

Example coding_all_delivers_json_conversion_utf8_string_section
  : forall (v : Json), Json.convert.from.utf8.string (Json.convert.into.utf8.string v) = Ok v
  := Json.Law.conversion.utf8.string.section.

Example coding_all_delivers_json_conversion_utf8_string_inexhaustibility
  : forall (s : Utf8.String) (n : Nat0.Fast),
      ~ (Json.convert.from.utf8.string s = Error (Json.Error.OutOfFuel \product n))
  := Json.Law.conversion.utf8.string.inexhaustibility.

Example coding_all_computes_json_read_number_of_a_fraction
  : Json.read.number (Utf8.String.convert.into.list "-1.50e3,"%utf8)
    = Ok
        (((- 10010110%nat0_fast)%b \product 1%b) \product
          (Utf8.String.convert.into.list ","%utf8))
  := Identity.reflexivity _.

Example coding_all_computes_json_read_number_of_a_leading_zero
  : Json.read.number (Utf8.String.convert.into.list "01"%utf8)
    = Ok ((0%b \product 0%b) \product (Utf8.String.convert.into.list "1"%utf8))
  := Identity.reflexivity _.

Example coding_all_computes_json_read_number_of_a_bare_point
  : Json.read.number (Utf8.String.convert.into.list "1."%utf8)
    = Error (Json.Error.UnexpectedEnd \product []%list)
  := Identity.reflexivity _.

Example coding_all_computes_json_read_string_of_escapes
  : Json.read.string (Utf8.String.convert.into.list """a\""b\\c\/A"""%utf8)
    = Ok ("a""b\c/A"%utf8 \product []%list)
  := Identity.reflexivity _.

Example coding_all_computes_json_read_string_of_a_surrogate_pair
  : Result.convert.into.option (Json.read.string (Utf8.String.convert.into.list ("""\uD83D" ++ "\uDE00""")%utf8))
    = Option.map
      (fun (c : Utf8) . ((Utf8.String.convert.from.list (c :: [])%list) \product []%list))
        (Utf8.convert.from.u32 (U32.convert.from.nat0.fast 11111011000000000%nat0_fast))
  := Identity.reflexivity _.

Example coding_all_computes_json_read_string_of_a_lone_surrogate
  : Json.read.string (Utf8.String.convert.into.list """\uD83D"""%utf8)
    = Error (Json.Error.LoneSurrogate \product (Utf8.String.convert.into.list "\uD83D"""%utf8))
  := Identity.reflexivity _.

Example coding_all_computes_json_read_string_of_a_raw_control_character
  : Json.read.string
      (Utf8.String.convert.into.list
        ("""" ++ Utf8.String.convert.from.list (Utf8.convert.from.ascii (Ascii.convert.from.byte 0x0A%byte) :: [])%list
          ++ """")%utf8)
    = Error
        (Json.Error.ControlCharacter \product
          (Utf8.convert.from.ascii (Ascii.convert.from.byte 0x0A%byte) :: Utf8.String.convert.into.list """"%utf8)%list)
  := Identity.reflexivity _.

Example coding_all_computes_json_read_string_of_an_invalid_escape
  : Json.read.string (Utf8.String.convert.into.list """a\x"""%utf8)
    = Error (Json.Error.InvalidEscape \product (Utf8.String.convert.into.list "\x"""%utf8))
  := Identity.reflexivity _.

Example coding_all_computes_json_read_value_of_no_fuel
  : Json.read.Readers.value Json.read.exhausted (Utf8.String.convert.into.list "1"%utf8)
    = Error (Json.Error.OutOfFuel \product (Utf8.String.convert.into.list "1"%utf8))
  := Identity.reflexivity _.

Example coding_all_computes_list_drop_while_json_whitespace
  : List.drop.while Json.test.whitespace
      (Utf8.String.convert.into.list " "%utf8
        ++ Utf8.convert.from.ascii (Ascii.convert.from.byte 0x09%byte) :: Utf8.String.convert.into.list "x"%utf8)%list
    = Utf8.String.convert.into.list "x"%utf8
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string
  : Json.convert.from.utf8.string "{""a"":[null,true,15e-1,""b""]}"%utf8 = Ok coding_all_delivers_json
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_whitespace
  : Json.convert.from.utf8.string "  { ""a"" : [ null , true , 15e-1 , ""b"" ] }  "%utf8
    = Ok coding_all_delivers_json
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_numbers
  : Json.convert.from.utf8.string "[42,-7e3,0,-1.5E+3,2.50]"%utf8
    = Ok
        (Json.Array
          (Json.Number 42%nat_fast_decimal 0%b
            :: Json.Number (- 7%nat0_fast_decimal)%b 3%nat_fast_decimal
            :: Json.Number 0%b 0%b
            :: Json.Number (- 15%nat0_fast_decimal)%b 2%nat_fast_decimal
            :: Json.Number 250%nat_fast_decimal (- 2%nat0_fast_decimal)%b
            :: [])%list)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_literals
  : Json.convert.from.utf8.string "[true,false,null]"%utf8
    = Ok
        (Json.Array (Json.Boolean true :: Json.Boolean false :: Json.Null :: [])%list)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_empty_containers
  : Json.convert.from.utf8.string "{""x"":[ ],""y"":{}}"%utf8
    = Ok
        (Json.Object
          (("x"%utf8 \product Json.Array []%list)
            :: ("y"%utf8 \product Json.Object []%list)
            :: [])%list)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_nested_arrays
  : Json.convert.from.utf8.string "[[[1]],[]]"%utf8
    = Ok
        (Json.Array
          (Json.Array (Json.Array (Json.Number 1%nat_fast_decimal 0%b :: [])%list :: [])%list
            :: Json.Array []%list
            :: [])%list)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_an_empty_text
  : Json.convert.from.utf8.string ""%utf8
    = Error (Json.Error.UnexpectedEnd \product 0%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_whitespace_alone
  : Json.convert.from.utf8.string "  "%utf8
    = Error (Json.Error.UnexpectedEnd \product 2%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_trailing_comma_in_an_array
  : Json.convert.from.utf8.string "[1,]"%utf8
    = Error (Json.Error.UnexpectedCharacter \product 3%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_trailing_comma_in_an_object
  : Json.convert.from.utf8.string "{""a"":1,}"%utf8
    = Error (Json.Error.UnexpectedCharacter \product 7%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_leading_comma
  : Json.convert.from.utf8.string "[,1]"%utf8
    = Error (Json.Error.UnexpectedCharacter \product 1%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_comma_alone
  : Json.convert.from.utf8.string "{,}"%utf8
    = Error (Json.Error.UnexpectedCharacter \product 1%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_leading_zero
  : Json.convert.from.utf8.string "01"%utf8
    = Error (Json.Error.TrailingInput \product 1%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_bare_point
  : Json.convert.from.utf8.string "1."%utf8
    = Error (Json.Error.UnexpectedEnd \product 2%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_leading_point
  : Json.convert.from.utf8.string ".5"%utf8
    = Error (Json.Error.UnexpectedCharacter \product 0%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_plus_sign
  : Json.convert.from.utf8.string "+1"%utf8
    = Error (Json.Error.UnexpectedCharacter \product 0%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_two_values
  : Json.convert.from.utf8.string "1 2"%utf8
    = Error (Json.Error.TrailingInput \product 2%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_single_quotes
  : Json.convert.from.utf8.string "'a'"%utf8
    = Error (Json.Error.UnexpectedCharacter \product 0%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_an_unclosed_array
  : Json.convert.from.utf8.string "[1"%utf8
    = Error (Json.Error.UnexpectedEnd \product 2%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_missing_colon
  : Json.convert.from.utf8.string "{""a"" 1}"%utf8
    = Error (Json.Error.UnexpectedCharacter \product 5%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_name_not_a_string
  : Json.convert.from.utf8.string "{1:2}"%utf8
    = Error (Json.Error.UnexpectedCharacter \product 1%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_cut_literal
  : Json.convert.from.utf8.string "nul"%utf8
    = Error (Json.Error.UnexpectedEnd \product 3%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_literal_run_on
  : Json.convert.from.utf8.string "nullx"%utf8
    = Error (Json.Error.TrailingInput \product 4%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_an_invalid_escape
  : Json.convert.from.utf8.string """a\x"""%utf8
    = Error (Json.Error.InvalidEscape \product 2%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_lone_surrogate
  : Json.convert.from.utf8.string """\uD83D"""%utf8
    = Error (Json.Error.LoneSurrogate \product 1%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_of_a_raw_control_character
  : Json.convert.from.utf8.string
      ("""" ++ Utf8.String.convert.from.list (Utf8.convert.from.ascii (Ascii.convert.from.byte 0x0A%byte) :: [])%list
        ++ """")%utf8
    = Error (Json.Error.ControlCharacter \product 1%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_descend_value
  : Json.descend.value (Utf8.String.convert.into.list "[1] x"%utf8)
    = Ok
        ((Json.Array (Json.Number 1%nat_fast_decimal 0%b :: [])%list) \product
          (Utf8.String.convert.into.list " x"%utf8))
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_fast
  : Json.convert.from.utf8.string.fast "{""a"":[null,true,15e-1,""b""]}"%utf8 = Ok coding_all_delivers_json
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_fast_of_an_empty_text
  : Json.convert.from.utf8.string.fast ""%utf8
    = Error (Json.Error.UnexpectedEnd \product 0%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_json_convert_from_utf8_string_fast_of_a_trailing_comma_in_an_array
  : Json.convert.from.utf8.string.fast "[1,]"%utf8
    = Error (Json.Error.UnexpectedCharacter \product 3%nat0_fast_decimal)
  := Identity.reflexivity _.

Example coding_all_computes_u8_hash
  : Hash.digest Hasher.Polynomial 65%u8 = Hash.digest Hasher.Polynomial 0x41%byte
  := Identity.reflexivity _.

Example coding_all_computes_u32_hash_octet
  : Hash.digest Hasher.Polynomial.Octet 0x01020304%u32
    = Hash.digest Hasher.Polynomial.Octet
        ((0x01%byte \product 0x02%byte) \product (0x03%byte \product 0x04%byte))
  := Identity.reflexivity _.

Example coding_all_computes_utf8_string_hash
  : Hash.digest Hasher.Polynomial "ab"%utf8
    = Hash.digest Hasher.Polynomial (Utf8.String.convert.into.list "ab"%utf8)
  := Identity.reflexivity _.

Example coding_all_computes_json_hash
  : Hash.digest Hasher.Polynomial (Json.Array (Json.Null :: [])%list)
    = Hash.digest Hasher.Polynomial
        ((true \product (false \product false))
          \product ((false \product (false \product false)) :: [])%list)
  := Identity.reflexivity _.
