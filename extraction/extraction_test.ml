(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

open Principia

(* The extracted numbers are unary, so OCaml integers go in and come out
   through these conversions. *)
let rec nat0 k = if k = 0 then Nat0.Zero else Nat0.increment (nat0 (k - 1))

let rec int_of_nat = function
  | Nat.One -> 1
  | Nat.Successor n -> 1 + int_of_nat n
;;

let int_of_nat0 = function
  | Nat0.Zero -> 0
  | Nat0.Positive p -> int_of_nat p
;;

(* The binary numbers carry their bits, lowest outermost. *)
let rec bin k =
  if k = 1
  then Coq_Nat.Fast.Unity
  else if k mod 2 = 0
  then Coq_Nat.Fast.AppendZero (bin (k / 2))
  else Coq_Nat.Fast.AppendOne (bin (k / 2))
;;

let rec int_of_bin = function
  | Coq_Nat.Fast.Unity -> 1
  | Coq_Nat.Fast.AppendZero b -> 2 * int_of_bin b
  | Coq_Nat.Fast.AppendOne b -> (2 * int_of_bin b) + 1
;;

let int_of_bin0 = function
  | Coq_Nat0.Fast.Zero -> 0
  | Coq_Nat0.Fast.Positive p -> int_of_bin p
;;

let signed_bin k =
  if k = 0
  then Bin.Signed.Zero
  else if k > 0
  then Bin.Signed.Positive (bin k)
  else Bin.Signed.Negative (bin (-k))
;;

let int_of_signed_bin = function
  | Bin.Signed.Zero -> 0
  | Bin.Signed.Positive p -> int_of_bin p
  | Bin.Signed.Negative p -> -int_of_bin p
;;

(* A flag and an [I8] result, as OCaml integers. *)
let i8_flagged (flag, x) =
  flag = Bit.One, int_of_signed_bin (I8.Coq_convert.Coq_into.Coq_bin.signed x)
;;

let i8 k = I8.Coq_convert.Coq_from.Coq_bin.signed (signed_bin k)

(* A carry or borrow and a [U8] result, as OCaml integers. *)
let u8_flagged (flag, x) =
  flag = Bit.One, int_of_bin0 (U8.Coq_convert.Coq_into.Coq_nat0.fast x)
;;

let u8 k = U8.Coq_convert.Coq_from.Coq_bin.signed (signed_bin k)

(* [2^n - 1] and [2^n] as [Nat.Fast] values, for numbers past OCaml's [int]. *)
let rec ones n =
  if n = 1 then Coq_Nat.Fast.Unity else Coq_Nat.Fast.AppendOne (ones (n - 1))
;;

let rec power2 n =
  if n = 0 then Coq_Nat.Fast.Unity else Coq_Nat.Fast.AppendZero (power2 (n - 1))
;;

let date y m d = Date.make (bin y) m (bin d)

let day_number y m d =
  match date y m d with
  | Some x -> int_of_bin0 (Date.Coq_day.number x)
  | None -> -1
;;

let bin0 k = if k = 0 then Coq_Nat0.Fast.Zero else Coq_Nat0.Fast.Positive (bin k)

(* A date as its year, month and day, the proof having been erased. *)
let calendar x = int_of_bin (Date.year x), Date.month x, int_of_bin (Date.day x)
let from_days n = calendar (Date.Coq_convert.Coq_from.days (bin0 n))

let from_ordinal y d =
  match Date.Coq_convert.Coq_from.ordinal (bin y) (bin d) with
  | Some x -> Some (calendar x)
  | None -> None
;;

(* The date [y]-[m]-[d] moved by [f], as its year, month and day. *)
let moved f y m d =
  match date y m d with
  | Some x -> Some (calendar (f x))
  | None -> None
;;

let days_between (y1, m1, d1) (y2, m2, d2) =
  match date y1 m1 d1, date y2 m2 d2 with
  | Some x1, Some x2 -> Some (int_of_signed_bin (Date.Coq_between.days x1 x2))
  | _ -> None
;;

let unix_day y m d =
  match date y m d with
  | Some x -> Some (int_of_signed_bin (Date.Coq_convert.Coq_into.Coq_unix.day x))
  | None -> None
;;

let from_unix_day u =
  match Date.Coq_convert.Coq_from.Coq_unix.day (signed_bin u) with
  | Some x -> Some (calendar x)
  | None -> None
;;

(* The ISO week date of [y]-[m]-[d] as its ISO year, week and weekday. *)
let iso_week_date y m d =
  match date y m d with
  | Some x ->
    let w = IsoWeekDate.Coq_convert.Coq_from.date x in
    Some
      ( int_of_bin (IsoWeekDate.year w)
      , int_of_bin (IsoWeekDate.week w)
      , IsoWeekDate.weekday w )
  | None -> None
;;

(* The date [y]-[m]-[d] taken to its ISO week date and back. *)
let iso_week_date_round_trip y m d =
  match date y m d with
  | Some x ->
    Some
      (calendar
         (IsoWeekDate.Coq_convert.Coq_into.date (IsoWeekDate.Coq_convert.Coq_from.date x)))
  | None -> None
;;

(* A byte as its eight bits, the most significant first, and back. *)
let byte_of_char c =
  let bit i = if (Char.code c lsr i) land 1 = 1 then Bit.One else Bit.Zero in
  Byte.Coq_introduction (bit 7, bit 6, bit 5, bit 4, bit 3, bit 2, bit 1, bit 0)
;;

let char_of_byte (Byte.Coq_introduction (b7, b6, b5, b4, b3, b2, b1, b0)) =
  let bit b = if b = Bit.One then 1 else 0 in
  Char.chr
    (Stdlib.List.fold_left
       (fun n b -> (2 * n) + bit b)
       0
       [ b7; b6; b5; b4; b3; b2; b1; b0 ])
;;

(* An OCaml string as the [Utf8.String] its bytes spell, and back. *)
let utf8_string s =
  match
    Utf8.String.Coq_convert.Coq_from.bytes
      (Stdlib.List.map byte_of_char (Stdlib.List.of_seq (String.to_seq s)))
  with
  | Some x -> x
  | None -> failwith ("not UTF-8: " ^ s)
;;

let string_of_utf8_string s =
  String.of_seq
    (Stdlib.List.to_seq
       (Stdlib.List.map char_of_byte (Utf8.String.Coq_convert.Coq_into.bytes s)))
;;

(* [Principia] has a [List] module of its own, which [open Principia] puts in front of
   OCaml's. *)
let ints l = Stdlib.List.map int_of_nat0 l
let check name ok = if not ok then failwith ("extraction test failed: " ^ name)

let () =
  let e = Nat0.coq_Nat0_comparable in
  let o = Nat0.coq_Nat0_ordered in
  let s =
    Menge.Ordered.insert
      e
      o
      (nat0 2)
      (Menge.Ordered.insert
         e
         o
         (nat0 3)
         (Menge.Ordered.insert e o (nat0 1) (Menge.Ordered.empty e o)))
  in
  check
    "Menge.Ordered.convert.into.list"
    (ints (Menge.Ordered.Coq_convert.Coq_into.list e o s) = [ 1; 2; 3 ]);
  check "Menge.Ordered.test.member" (Menge.Ordered.Coq_test.member e o (nat0 2) s);
  check
    "Menge.Ordered.test.member, absent"
    (not (Menge.Ordered.Coq_test.member e o (nat0 4) s));
  let t = Menge.Ordered.remove e o (nat0 2) s in
  check
    "Menge.Ordered.remove"
    (ints (Menge.Ordered.Coq_convert.Coq_into.list e o t) = [ 1; 3 ]);
  check "Menge.Ordered.size" (int_of_bin0 (Menge.Ordered.size e o t) = 2);
  let u =
    Menge.Ordered.Coq_convert.Coq_from.list e o [ nat0 3; nat0 1; nat0 3; nat0 2 ]
  in
  check
    "Menge.Ordered.convert.from.list"
    (ints (Menge.Ordered.Coq_convert.Coq_into.list e o u) = [ 1; 2; 3 ]);
  check "Menge.Ordered.fold" (int_of_nat0 (Menge.Ordered.fold e o Nat0.add (nat0 0) u) = 6);
  let v = Menge.Ordered.Coq_convert.Coq_from.list e o [ nat0 3; nat0 4 ] in
  check
    "Menge.Ordered.union"
    (ints (Menge.Ordered.Coq_convert.Coq_into.list e o (Menge.Ordered.union e o u v))
     = [ 1; 2; 3; 4 ]);
  check
    "Menge.Ordered.intersection"
    (ints
       (Menge.Ordered.Coq_convert.Coq_into.list e o (Menge.Ordered.intersection e o u v))
     = [ 3 ]);
  check
    "Menge.Ordered.difference"
    (ints (Menge.Ordered.Coq_convert.Coq_into.list e o (Menge.Ordered.difference e o u v))
     = [ 1; 2 ]);
  check "Menge.Ordered.test.included" (Menge.Ordered.Coq_test.included e o t u);
  check "Menge.Ordered.test.included, not" (not (Menge.Ordered.Coq_test.included e o v u));
  let m =
    Coq_Map.Avl.insert
      e
      o
      (nat0 2, false)
      (Coq_Map.Avl.insert
         e
         o
         (nat0 3, true)
         (Coq_Map.Avl.insert
            e
            o
            (nat0 1, true)
            (Coq_Map.Avl.insert e o (nat0 2, true) (Coq_Map.Avl.empty e o))))
  in
  let pairs m =
    Stdlib.List.map
      (fun (k, v) -> int_of_nat0 k, v)
      (Coq_Map.Avl.Coq_convert.Coq_into.list e o m)
  in
  check "Map.Avl.convert.into.list" (pairs m = [ 1, true; 2, false; 3, true ]);
  check "Map.Avl.find" (Coq_Map.Avl.find e o (nat0 2) m = Some false);
  check "Map.Avl.find, absent" (Coq_Map.Avl.find e o (nat0 4) m = None);
  let g =
    Graph.Directed.Coq_insert.edge
      e
      o
      (nat0 2)
      (nat0 3)
      (Graph.Directed.Coq_insert.edge e o (nat0 1) (nat0 2) (Graph.Directed.empty e o))
  in
  check "Graph.Directed.vertices" (ints (Graph.Directed.vertices e o g) = [ 1; 2; 3 ]);
  check
    "Graph.Directed.Search.Depth.test.reachable"
    (Coq0_Graph.Directed.Search.Depth.Coq_test.reachable e o (nat0 1) (nat0 3) g);
  check
    "Graph.Directed.Search.Depth.test.reachable, against the edges"
    (not (Coq0_Graph.Directed.Search.Depth.Coq_test.reachable e o (nat0 3) (nat0 1) g));
  check "Map.Avl.test.member" (Coq_Map.Avl.Coq_test.member e o (nat0 3) m);
  check "Map.Avl.test.member, absent" (not (Coq_Map.Avl.Coq_test.member e o (nat0 4) m));
  let n = Coq_Map.Avl.remove e o (nat0 2) m in
  check "Map.Avl.remove" (pairs n = [ 1, true; 3, true ]);
  check "Map.Avl.size" (int_of_bin0 (Coq_Map.Avl.size e o n) = 2);
  check "Map.Avl.keys.list" (ints (Coq_Map.Avl.Coq_keys.list e o m) = [ 1; 2; 3 ]);
  check "Map.Avl.values" (Coq_Map.Avl.values e o m = [ true; false; true ]);
  check
    "Map.Avl.fold"
    (int_of_nat0 (Coq_Map.Avl.fold e o (fun acc k _ -> Nat0.add acc k) (nat0 0) m) = 6);
  let negated = Coq_Map.Avl.map e o not m in
  check "Map.Avl.map" (Coq_Map.Avl.find e o (nat0 2) negated = Some true);
  check
    "Map.Avl.map, the keys"
    (ints (Coq_Map.Avl.Coq_keys.list e o negated) = [ 1; 2; 3 ]);
  check "Map.Avl.map, the values" (Coq_Map.Avl.values e o negated = [ false; true; false ]);
  check "Map.Avl.map, the size" (int_of_bin0 (Coq_Map.Avl.size e o negated) = 3);
  let kept = Coq_Map.Avl.filter e o (fun _ b -> b) negated in
  check "Map.Avl.filter" (ints (Coq_Map.Avl.Coq_keys.list e o kept) = [ 2 ]);
  let counts =
    Coq_Map.Avl.Coq_convert.Coq_from.list
      e
      o
      [ nat0 1, nat0 3; nat0 2, nat0 5; nat0 3, nat0 7 ]
  in
  let numbers m =
    Stdlib.List.map
      (fun (k, v) -> int_of_nat0 k, int_of_nat0 v)
      (Coq_Map.Avl.Coq_convert.Coq_into.list e o m)
  in
  check
    "Map.Avl.Annotated.annotation"
    (int_of_nat0 (Coq0_Map.Avl.Annotated.annotation e o (nat0 0) (nat0 2) counts) = 5
     && int_of_nat0 (Coq0_Map.Avl.Annotated.annotation e o (nat0 0) (nat0 4) counts) = 0);
  let parity k = Nat0.modulo k (Nat.Successor Nat.One) in
  let by_parity =
    Coq0_Map.Avl.Annotated.Coq_push.forward e o Nat0.add (nat0 0) e o parity counts
  in
  check "Map.Avl.Annotated.push.forward" (numbers by_parity = [ 0, 5; 1, 10 ]);
  check
    "Map.Avl.Annotated.sum"
    (int_of_nat0 (Coq0_Map.Avl.Annotated.sum e o Nat0.add (nat0 0) by_parity) = 15);
  let by_sum =
    Coq0_Map.Avl.Annotated.convolve
      e
      o
      e
      o
      Nat0.add
      (nat0 0)
      Nat0.mul
      e
      o
      Nat0.add
      counts
      counts
  in
  check
    "Map.Avl.Annotated.convolve"
    (numbers by_sum = [ 2, 9; 3, 30; 4, 67; 5, 70; 6, 49 ]
     && int_of_nat0 (Coq0_Map.Avl.Annotated.sum e o Nat0.add (nat0 0) by_sum) = 225);
  let with_zero =
    Coq0_Map.Avl.Annotated.add
      e
      o
      Nat0.add
      (nat0 0)
      counts
      (Coq0_Map.Avl.Annotated.singleton e o (nat0 4) (nat0 0))
  in
  let tester = e in
  check
    "Map.Avl.Annotated.normalize"
    (numbers with_zero = [ 1, 3; 2, 5; 3, 7; 4, 0 ]
     && numbers (Coq0_Map.Avl.Annotated.normalize e o tester (nat0 0) with_zero)
        = [ 1, 3; 2, 5; 3, 7 ]);
  check
    "Map.Avl.Annotated.test.coincident"
    (Coq0_Map.Avl.Annotated.Coq_test.coincident e o tester (nat0 0) counts with_zero
     && not
          (Coq0_Map.Avl.Annotated.Coq_test.coincident
             e
             o
             tester
             (nat0 0)
             counts
             by_parity));
  let sum =
    U8.add
      (U8.Coq_convert.Coq_from.Coq_nat0.fast (bin0 200))
      (U8.Coq_convert.Coq_from.Coq_nat0.fast (bin0 100))
  in
  check "U8.add" (int_of_bin0 (U8.Coq_convert.Coq_into.Coq_nat0.fast sum) = 44);
  check
    "Nat0.divides, Nat0.test.even, Nat0.test.odd, Nat0.coprime"
    (Nat0.divides (nat0 3) (nat0 12)
     && (not (Nat0.divides (nat0 5) (nat0 12)))
     && Nat0.Coq_test.even (nat0 6)
     && Nat0.Coq_test.odd (nat0 7)
     && Nat0.coprime (nat0 8) (nat0 15)
     && not (Nat0.coprime (nat0 6) (nat0 9)));
  check
    "Nat0.test.prime, Nat0.test.composite"
    (Stdlib.List.filter
       (fun k -> Nat0.Coq_test.prime (nat0 k))
       (Stdlib.List.init 20 Fun.id)
     = [ 2; 3; 5; 7; 11; 13; 17; 19 ]
     && Stdlib.List.filter
          (fun k -> Nat0.Coq_test.composite (nat0 k))
          (Stdlib.List.init 10 Fun.id)
        = [ 4; 6; 8; 9 ]);
  check
    "Nat0.fibonacci"
    (Stdlib.List.map
       (fun k -> int_of_nat0 (Nat0.fibonacci (nat0 k)))
       (Stdlib.List.init 11 Fun.id)
     = [ 0; 1; 1; 2; 3; 5; 8; 13; 21; 34; 55 ]);
  let integer k =
    let x = Integer.Coq_convert.Coq_from.nat0 (nat0 (abs k)) in
    if k < 0 then Integer.negate x else x
  in
  check
    "Integer.divides, Integer.test.odd, Integer.coprime"
    (Integer.divides (integer (-3)) (integer 12)
     && Integer.Coq_test.odd (integer (-7))
     && (not (Integer.Coq_test.even (integer (-7))))
     && Integer.coprime (integer (-8)) (integer 15));
  check
    "Kleene3.Strong.and"
    (Coq_Kleene3.Strong.coq_and Kleene3.Coq_unknown Kleene3.Coq_false = Kleene3.Coq_false);
  check
    "Kleene3.Strong.or"
    (Coq_Kleene3.Strong.coq_or Kleene3.Coq_unknown Kleene3.Coq_true = Kleene3.Coq_true);
  check
    "Kleene3.Weak.and"
    (Coq0_Kleene3.Weak.coq_and Kleene3.Coq_unknown Kleene3.Coq_false = Kleene3.Coq_unknown);
  check
    "Kleene3.Weak.or"
    (Coq0_Kleene3.Weak.coq_or Kleene3.Coq_unknown Kleene3.Coq_true = Kleene3.Coq_unknown);
  check "bool" (Bool.coq_and true false = false && Bool.coq_or false true = true);
  check
    "option"
    (int_of_nat0 (Option.Coq_unwrap.coq_or (nat0 0) (Some (nat0 5))) = 5
     && int_of_nat0 (Option.Coq_unwrap.coq_or (nat0 7) None) = 7);
  check "product" (int_of_nat0 (Product.first (nat0 1, nat0 2)) = 1);
  check "product, second" (int_of_nat0 (Product.second (nat0 1, nat0 2)) = 2);
  check
    "Option.bind"
    (Option.bind (Some true) (fun b -> if b then None else Some b) = None
     && Option.bind (Some false) (fun b -> Some (not b)) = Some true);
  check
    "Option.test.some, Option.test.none"
    (Option.Coq_test.some (Some true)
     && (not (Option.Coq_test.some None))
     && Option.Coq_test.none None
     && not (Option.Coq_test.none (Some true)));
  check "list" (ints (List.concat [ nat0 1 ] [ nat0 2; nat0 3 ]) = [ 1; 2; 3 ]);
  check
    "List.convert.from.option"
    (ints (List.Coq_convert.Coq_from.option (Some (nat0 7))) = [ 7 ]
     && List.Coq_convert.Coq_from.option None = []);
  check
    "List.bind"
    (ints (List.bind [ nat0 1; nat0 2 ] (fun n -> [ n; n ])) = [ 1; 1; 2; 2 ]);
  check
    "result"
    (Result.Coq_convert.Coq_from.option true None = Error true
     && Result.Coq_convert.Coq_from.option true (Some false) = Ok false);
  check
    "Stdlib.Result.is_ok"
    (Stdlib.Result.is_ok (Result.Coq_convert.Coq_from.option 0 (Some true)));
  check
    "Result.map, Result.map.error"
    (Result.map not (Ok true) = Ok false
     && Result.Coq_map.error not (Error true : (bool, bool) result) = Error false);
  check
    "Result.bind"
    (Result.bind (Ok true) (fun b -> if b then Error "refused" else Ok b)
     = Error "refused");
  check
    "Result.convert.into.option, Result.unwrap.or"
    (Result.Coq_convert.Coq_into.option (Error 1 : (bool, int) result) = None
     && Result.Coq_unwrap.coq_or false (Error 1) = false);
  check
    "Setoid.Decidable.equal_to Result.equal_to"
    (Setoid.Decidable.equal_to
       (Result.equal_to (Bool.equal_to, Bool.equal_to))
       (Ok true)
       (Ok true)
     && not
          (Setoid.Decidable.equal_to
             (Result.equal_to (Bool.equal_to, Bool.equal_to))
             (Ok true)
             (Error true)));
  check
    "Date.test.leap"
    ((not (Date.leap (bin 1900)))
     && Date.leap (bin 2000)
     && (not (Date.leap (bin 2023)))
     && Date.leap (bin 2024));
  check "Date.day.number 0001-01-01" (day_number 1 Month.January 1 = 0);
  check "Date.day.number 1970-01-01" (day_number 1970 Month.January 1 = 719162);
  check "Date.day.number 2000-01-01" (day_number 2000 Month.January 1 = 730119);
  check "Date.day.number 2024-02-29" (day_number 2024 Month.February 29 = 738944);
  check "Date.day.number 9999-12-31" (day_number 9999 Month.December 31 = 3652058);
  check "Date.convert.from.days 0" (from_days 0 = (1, Month.January, 1));
  check "Date.convert.from.days 36523" (from_days 36523 = (100, Month.December, 31));
  check "Date.convert.from.days 146096" (from_days 146096 = (400, Month.December, 31));
  check "Date.convert.from.days 738944" (from_days 738944 = (2024, Month.February, 29));
  check "Date.convert.from.days 739940" (from_days 739940 = (2026, Month.November, 21));
  check "Date.convert.from.days 3652058" (from_days 3652058 = (9999, Month.December, 31));
  check
    "Date.convert.from.ordinal"
    (from_ordinal 2024 60 = Some (2024, Month.February, 29)
     && from_ordinal 2024 366 = Some (2024, Month.December, 31)
     && from_ordinal 2023 366 = None);
  check
    "Date.weekday.of'.day.number"
    (Date.Coq_weekday.Coq_of'.Coq_day.number (bin0 0) = Weekday.Monday
     && Date.Coq_weekday.Coq_of'.Coq_day.number (bin0 719162) = Weekday.Thursday
     && Date.Coq_weekday.Coq_of'.Coq_day.number (bin0 146096) = Weekday.Sunday
     && Date.Coq_weekday.Coq_of'.Coq_day.number (bin0 739940) = Weekday.Saturday);
  check
    "Date.days.before.year 2001"
    (int_of_bin0 (Date.Coq_days.Coq_before.year (bin 2001)) = 730485);
  check
    "Date.make, refusal"
    (date 2023 Month.February 29 = None
     && date 1900 Month.February 29 = None
     && date 2024 Month.April 31 = None);
  check
    "Date.add.days 2024-02-28 1"
    (moved (fun x -> Date.Coq_add.days x (bin0 1)) 2024 Month.February 28
     = Some (2024, Month.February, 29));
  check
    "Date.between.days 2000-01-01 2024-02-29"
    (days_between (2000, Month.January, 1) (2024, Month.February, 29) = Some 8825);
  check
    "Date.add.months 2024-01-31 1"
    (moved (fun x -> Date.Coq_add.months x (bin0 1)) 2024 Month.January 31
     = Some (2024, Month.February, 29));
  check
    "Date.add.years 2024-02-29 1"
    (moved (fun x -> Date.Coq_add.years x (bin0 1)) 2024 Month.February 29
     = Some (2025, Month.February, 28));
  check
    "Date.convert.into.unix.day"
    (unix_day 1970 Month.January 1 = Some 0
     && unix_day 2000 Month.January 1 = Some 10957
     && unix_day 1 Month.January 1 = Some (-719162));
  check
    "Date.convert.from.unix.day"
    (from_unix_day 0 = Some (1970, Month.January, 1) && from_unix_day (-719163) = None);
  check
    "IsoWeekDate.convert.from.date"
    (iso_week_date 2024 Month.December 30 = Some (2025, 1, Weekday.Monday)
     && iso_week_date 2021 Month.January 3 = Some (2020, 53, Weekday.Sunday)
     && iso_week_date 2026 Month.November 21 = Some (2026, 47, Weekday.Saturday));
  check
    "IsoWeekDate.convert.into.date"
    (iso_week_date_round_trip 2024 Month.December 30 = Some (2024, Month.December, 30)
     && iso_week_date_round_trip 2021 Month.January 3 = Some (2021, Month.January, 3));
  check
    "IsoWeekDate.weeks.in'.year"
    (int_of_bin0 (IsoWeekDate.Coq_weeks.Coq_in'.year (bin 2015)) = 53
     && int_of_bin0 (IsoWeekDate.Coq_weeks.Coq_in'.year (bin 2020)) = 53
     && int_of_bin0 (IsoWeekDate.Coq_weeks.Coq_in'.year (bin 2024)) = 52
     && int_of_bin0 (IsoWeekDate.Coq_weeks.Coq_in'.year (bin 2026)) = 53);
  check
    "I8.add.with'.overflow 100 27"
    (i8_flagged (I8.Coq_add.Coq_with'.overflow (i8 100) (i8 27)) = (false, 127));
  check
    "I8.add.with'.overflow 127 1"
    (i8_flagged (I8.Coq_add.Coq_with'.overflow (i8 127) (i8 1)) = (true, -128));
  check
    "I8.add.with'.overflow (-128) (-1)"
    (i8_flagged (I8.Coq_add.Coq_with'.overflow (i8 (-128)) (i8 (-1))) = (true, 127));
  check
    "I8.sub.with'.overflow (-128) 1"
    (i8_flagged (I8.Coq_sub.Coq_with'.overflow (i8 (-128)) (i8 1)) = (true, 127));
  check
    "I8.sub.with'.overflow 0 (-128)"
    (i8_flagged (I8.Coq_sub.Coq_with'.overflow (i8 0) (i8 (-128))) = (true, -128));
  check
    "I8.negate (-128)"
    (int_of_signed_bin (I8.Coq_convert.Coq_into.Coq_bin.signed (I8.negate (i8 (-128))))
     = -128);
  check
    "U8.add.with'.carry 0 200 100"
    (u8_flagged (U8.Coq_add.Coq_with'.carry Bit.Zero (u8 200) (u8 100)) = (true, 44));
  check
    "U8.sub.with'.borrow 0 3 5"
    (u8_flagged (U8.Coq_sub.Coq_with'.borrow Bit.Zero (u8 3) (u8 5)) = (true, 254));
  check
    "U8.add.with'.carry 0 100 27"
    (u8_flagged (U8.Coq_add.Coq_with'.carry Bit.Zero (u8 100) (u8 27)) = (false, 127));
  check
    "U8.mul.with'.overflow 16 16"
    (u8_flagged (U8.Coq_mul.Coq_with'.overflow (u8 16) (u8 16)) = (true, 0));
  check
    "U8.mul.with'.overflow 15 17"
    (u8_flagged (U8.Coq_mul.Coq_with'.overflow (u8 15) (u8 17)) = (false, 255));
  check
    "I8.mul.with'.overflow 16 8"
    (i8_flagged (I8.Coq_mul.Coq_with'.overflow (i8 16) (i8 8)) = (true, -128));
  check
    "I8.mul.with'.overflow (-16) 8"
    (i8_flagged (I8.Coq_mul.Coq_with'.overflow (i8 (-16)) (i8 8)) = (false, -128));
  (let flag, sum =
     I64.Coq_add.Coq_with'.overflow
       (I64.Coq_convert.Coq_from.Coq_bin.signed (Bin.Signed.Positive (ones 63)))
       (I64.Coq_convert.Coq_from.Coq_bin.signed (Bin.Signed.Positive Coq_Nat.Fast.Unity))
   in
   check
     "I64.add.with'.overflow 9223372036854775807 1"
     (flag = Bit.One
      && I64.Coq_convert.Coq_into.Coq_bin.signed sum = Bin.Signed.Negative (power2 63)));
  let flag, sum =
    I64.Coq_add.Coq_with'.overflow
      (I64.Coq_convert.Coq_from.Coq_bin.signed
         (Bin.Signed.Positive (Coq_Nat.Fast.AppendZero (ones 62))))
      (I64.Coq_convert.Coq_from.Coq_bin.signed (Bin.Signed.Positive Coq_Nat.Fast.Unity))
  in
  check
    "I64.add.with'.overflow 9223372036854775806 1"
    (flag = Bit.Zero
     && I64.Coq_convert.Coq_into.Coq_bin.signed sum = Bin.Signed.Positive (ones 63))
;;

let json_value =
  Json.Object
    [ ( utf8_string "a"
      , Json.Array
          [ Json.Null
          ; Json.Boolean true
          ; Json.Number (signed_bin 15, signed_bin (-1))
          ; Json.String (utf8_string "b")
          ] )
    ]
;;

let () =
  check
    "Tree.Binary.convert.into.list, a left spine of 100000 nodes"
    (let rec grow i t =
       if i = 0 then t else grow (i - 1) (Tree.Binary.Node (t, i, Tree.Binary.Leaf))
     in
     Tree.Binary.Coq_convert.Coq_into.list (grow 100000 Tree.Binary.Leaf)
     = Stdlib.List.init 100000 (fun i -> 100000 - i))
;;

let () =
  check
    "Json.convert.into.utf8.string"
    (string_of_utf8_string (Json.Coq_convert.Coq_into.Coq_utf8.string json_value)
     = {|{"a":[null,true,15e-1,"b"]}|});
  check
    "Json.convert.into.utf8.string, escapes"
    (string_of_utf8_string
       (Json.Coq_convert.Coq_into.Coq_utf8.string (Json.String (utf8_string "a\"b\\c\n")))
     = {|"a\"b\\c\n"|});
  check
    "Json.convert.into.utf8.string, a character past ASCII"
    (string_of_utf8_string
       (Json.Coq_convert.Coq_into.Coq_utf8.string (Json.String (utf8_string "\xc3\xa9")))
     = "\"\xc3\xa9\"");
  check
    "Json.convert.into.utf8.string, 100000 nested arrays"
    (let rec nest i v = if i = 0 then v else nest (i - 1) (Json.Array [ v ]) in
     string_of_utf8_string
       (Json.Coq_convert.Coq_into.Coq_utf8.string (nest 99999 (Json.Array [])))
     = String.make 100000 '[' ^ String.make 100000 ']');
  check
    "Setoid.Decidable.equal_to Json.equal_to"
    (Setoid.Decidable.equal_to Json.equal_to json_value json_value);
  check
    "not Setoid.Decidable.equal_to Json.equal_to"
    (not (Setoid.Decidable.equal_to Json.equal_to json_value Json.Null));
  check
    "Json.select"
    (match
       Json.select
         [ Json.Selector.Name (utf8_string "a"); Json.Selector.Index (bin0 3) ]
         json_value
     with
     | Some v -> Setoid.Decidable.equal_to Json.equal_to v (Json.String (utf8_string "b"))
     | None -> false);
  check
    "Json.select, no such part"
    (Json.select [ Json.Selector.Index (bin0 0) ] json_value = None)
;;

(* An object read from text, looked up by name: of the two members named
   "b" the later stands, in [Json.member] and in the map of the members. *)
let () =
  match
    Json.Coq_convert.Coq_from.Coq_utf8.string
      (utf8_string {|{"b":true,"a":null,"b":false}|})
  with
  | Error _ -> check "Json.member, the text read" false
  | Ok j ->
    check "Json.member" (Json.member (utf8_string "b") j = Some (Json.Boolean false));
    check "Json.member, absent" (Json.member (utf8_string "c") j = None);
    check "Json.member, no object" (Json.member (utf8_string "a") Json.Null = None);
    (match Json.coq_object j with
     | None -> check "Json.object" false
     | Some l ->
       let m =
         Coq_Map.Avl.Coq_convert.Coq_from.list
           Utf8.String.coq_Utf8_String_comparable
           Utf8.String.coq_Utf8_String_ordered
           l
       in
       check
         "Map.Avl.convert.from.list"
         (Stdlib.List.map
            (fun (k, _) -> string_of_utf8_string k)
            (Coq_Map.Avl.Coq_convert.Coq_into.list
               Utf8.String.coq_Utf8_String_comparable
               Utf8.String.coq_Utf8_String_ordered
               m)
          = [ "a"; "b" ]);
       check
         "Map.Avl.convert.from.list, the later value"
         (Coq_Map.Avl.find
            Utf8.String.coq_Utf8_String_comparable
            Utf8.String.coq_Utf8_String_ordered
            (utf8_string "b")
            m
          = Some (Json.Boolean false)))
;;

(* The checks of a reader of JSON text, each named after the reader [name]. *)
let check_json_reader name read =
  let parsed s = read (utf8_string s) in
  let reads s v =
    match parsed s with
    | Ok w -> Setoid.Decidable.equal_to Json.equal_to w v
    | Error _ -> false
  in
  let refused s =
    match parsed s with
    | Ok _ -> None
    | Error (reason, position) -> Some (reason, int_of_bin0 position)
  in
  check name (reads {|{"a":[null,true,15e-1,"b"]}|} json_value);
  check
    (name ^ ", whitespace")
    (reads " {\t\"a\" :\n[ null , true , 15e-1 , \"b\" ]\r} " json_value);
  check
    (name ^ " of Json.convert.into.utf8.string")
    (match read (Json.Coq_convert.Coq_into.Coq_utf8.string json_value) with
     | Ok w -> Setoid.Decidable.equal_to Json.equal_to w json_value
     | Error _ -> false);
  check
    (name ^ ", a surrogate pair")
    (reads ({|"\uD83D|} ^ {|\uDE00"|}) (Json.String (utf8_string "\xf0\x9f\x98\x80")));
  check (name ^ ", an empty text") (refused "" = Some (Json.Error.UnexpectedEnd, 0));
  check
    (name ^ ", a trailing comma")
    (refused "[1,]" = Some (Json.Error.UnexpectedCharacter, 3));
  check (name ^ ", a leading zero") (refused "01" = Some (Json.Error.TrailingInput, 1));
  check
    (name ^ ", a lone surrogate")
    (refused {|"\uD800"|} = Some (Json.Error.LoneSurrogate, 1));
  check (name ^ ", an unclosed array") (refused "[1" = Some (Json.Error.UnexpectedEnd, 2));
  check
    (name ^ ", an invalid escape")
    (refused {|"a\x"|} = Some (Json.Error.InvalidEscape, 2));
  check
    (name ^ ", a raw control character")
    (refused "\"\n\"" = Some (Json.Error.ControlCharacter, 1));
  check
    (name ^ ", 1000 numbers")
    (match
       parsed ("[" ^ String.concat "," (Stdlib.List.init 1000 string_of_int) ^ "]")
     with
     | Ok (Json.Array l) -> Stdlib.List.length l = 1000
     | _ -> false);
  check
    (name ^ ", 50 nested arrays")
    (match parsed (String.make 50 '[' ^ String.make 50 ']') with
     | Ok (Json.Array _) -> true
     | _ -> false);
  check
    (name ^ ", 100000 nested arrays")
    (match parsed (String.make 100000 '[' ^ String.make 100000 ']') with
     | Ok (Json.Array _) -> true
     | _ -> false)
;;

let () =
  check_json_reader
    "Json.convert.from.utf8.string"
    Json.Coq_convert.Coq_from.Coq_utf8.string
;;
