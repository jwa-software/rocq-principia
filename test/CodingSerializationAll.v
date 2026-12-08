(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [Principia.Coding.Serialization.All] by importing that umbrella and nothing
 * else, so anything it fails to re-export is a build failure here.
 *)
From Principia Require Import Coding.Serialization.All.

Example coding_serialization_all_delivers_json
  : Json
  := Json.Null.

Example coding_serialization_all_computes_json_test_null
  : Json.test.null Json.Null = true
  := Identity.reflexivity _.

Example coding_serialization_all_delivers_json_reading
  : Utf8.String -> Result Json (Product Json.Error Nat0.Fast)
  := Json.convert.from.utf8.string.

Example coding_serialization_all_delivers_json_writing
  : Json -> Utf8.String
  := Json.convert.into.utf8.string.

Example coding_serialization_all_computes_json_round_trip
  : Json.convert.from.utf8.string (Json.convert.into.utf8.string Json.Null) = Ok Json.Null
  := Identity.reflexivity _.
