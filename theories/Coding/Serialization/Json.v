(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Byte.
From Principia Require Import Coding.Machine.Unsigned.U32.
From Principia Require Import Coding.Text.Utf8.
From Principia Require Import Core.All.
From Principia Require Import Relation.Accessible.
From Principia Require Import Relation.Induced.
From Principia Require Import Relation.Induction.
From Principia Require Import Relation.WF.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.Map.
From Principia Require Import Types.Former.Coproduct.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Former.Result.
From Principia Require Import Types.Former.Sigma.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Json. (* Json *)

(* A JSON value. A number [Number m x] is the exact decimal [m] times ten
 * to the power [x], so one value has several terms. An object lists its
 * members in order and may repeat a name.
 *)
(* Json.T *)
Inductive T : Type :=
  | Null    : T
  | Boolean : Bool -> T
  | Number  : Bin.Signed -> Bin.Signed -> T
  | String  : Utf8.String -> T
  | Array   : List T -> T
  | Object  : List (Utf8.String * T) -> T.

Abbreviation Json := T.

Local Open Scope principia_list_scope.

(* The eliminator that [match ... per] takes, written out. An array's step
 * takes [P] of every element and an object's step [P] of every member's
 * value, each as one [List.All] stated right after the list.
 *)
(* Json.induction *)
Definition induction
  : forall (P : Json -> Prop),
      P Json.Null ->
      (forall (b : Bool), P (Json.Boolean b)) ->
      (forall (significand : Bin.Signed) (exponent : Bin.Signed),
        P (Json.Number significand exponent)) ->
      (forall (s : Utf8.String), P (Json.String s)) ->
      (forall (l : List Json), List.All P l -> P (Json.Array l)) ->
      (forall (l : List (Utf8.String * Json)),
        List.All (fun (p : Utf8.String * Json) . P (Product.second p)) l -> P (Json.Object l)) ->
      (forall (j : Json), P j)
  := fun (P : Json -> Prop) (null : P Json.Null)
      (boolean : forall (b : Bool), P (Json.Boolean b))
      (number : forall (significand : Bin.Signed) (exponent : Bin.Signed),
        P (Json.Number significand exponent))
      (string : forall (s : Utf8.String), P (Json.String s))
      (array : forall (l : List Json), List.All P l -> P (Json.Array l))
      (object : forall (l : List (Utf8.String * Json)),
        List.All (fun (p : Utf8.String * Json) . P (Product.second p)) l -> P (Json.Object l)) .
      fix go (j : Json) : P j :=
        match j with
        | Json.Null                     => null
        | Json.Boolean b                => boolean b
        | Json.Number significand exponent => number significand exponent
        | Json.String s                 => string s
        | Json.Array l                  =>
            array l
              ((fix all (l : List Json) : List.All P l :=
                  match l with
                  | []      => I
                  | a :: l' => Conjunction.introduction (go a) (all l')
                  end) l)
        | Json.Object l                 =>
            object l
              ((fix all (l : List (Utf8.String * Json))
                  : List.All (fun (p : Utf8.String * Json) . P (Product.second p)) l :=
                  match l with
                  | []      => I
                  | p :: l' =>
                      Conjunction.introduction
                        (match p as q return P (Product.second q) with
                          | Product.introduction _ v => go v
                          end)
                        (all l')
                  end) l)
        end.

Module test. (* Json.test *)

(* Json.test.null *)
(* [Json -> Bool] *)
Definition null := fun (j : Json) .
  match j with
  | Json.Null => true
  | _         => false
  end.

(* Json.test.boolean *)
(* [Json -> Bool] *)
Definition boolean := fun (j : Json) .
  match j with
  | Json.Boolean _ => true
  | _              => false
  end.

(* Json.test.number *)
(* [Json -> Bool] *)
Definition number := fun (j : Json) .
  match j with
  | Json.Number _ _ => true
  | _               => false
  end.

(* Json.test.string *)
(* [Json -> Bool] *)
Definition string := fun (j : Json) .
  match j with
  | Json.String _ => true
  | _             => false
  end.

(* Json.test.array *)
(* [Json -> Bool] *)
Definition array := fun (j : Json) .
  match j with
  | Json.Array _ => true
  | _            => false
  end.

(* Json.test.object *)
(* [Json -> Bool] *)
Definition object := fun (j : Json) .
  match j with
  | Json.Object _ => true
  | _             => false
  end.

(* [c] is a space, a tab, a line feed or a carriage return, the whitespace
 * RFC 8259 allows between the parts of a text.
 *)
(* Json.test.whitespace *)
(* [Utf8 -> Bool] *)
Definition whitespace := fun (c : Utf8) .
  (Utf8.test.code.unit c 0x20%byte || Utf8.test.code.unit c 0x09%byte || Utf8.test.code.unit c 0x0a%byte || Utf8.test.code.unit c 0x0d%byte)%bool.

End test. (* Json.test *)

(* Json.boolean *)
(* [Json -> Option Bool] *)
Definition boolean := fun (j : Json) .
  match j with
  | Json.Boolean b => Some b
  | _              => None
  end.

(* The significand first, the exponent of ten second. *)
(* Json.number *)
(* [Json -> Option (Bin.Signed * Bin.Signed)] *)
Definition number := fun (j : Json) .
  match j with
  | Json.Number significand exponent => Some (significand, exponent)%prod
  | _                             => None
  end.

(* Json.string *)
(* [Json -> Option Utf8.String] *)
Definition string := fun (j : Json) .
  match j with
  | Json.String s => Some s
  | _             => None
  end.

(* Json.array *)
(* [Json -> Option (List Json)] *)
Definition array := fun (j : Json) .
  match j with
  | Json.Array l => Some l
  | _            => None
  end.

(* Json.object *)
(* [Json -> Option (List (Utf8.String * Json))] *)
Definition object := fun (j : Json) .
  match j with
  | Json.Object l => Some l
  | _             => None
  end.

(* The value of the member named [name], [None] when no member has the name
 * or [j] is no object. The members are read from the right, so that of two
 * members with one name the later one stands.
 *)
(* Json.member *)
(* [Utf8.String -> Json -> Option Json] *)
Definition member := fun (name : Utf8.String) (j : Json) .
  match j with
  | Json.Object l =>
      List.fold.right
        (fun (p : Utf8.String * Json) (later : Option Json) .
          match later with
          | Some _ => later
          | None   =>
              match Utf8.String.equal_to name (Product.first p) with
              | true  => Some (Product.second p)
              | false => None
              end
          end)
        None l
  | _             => None
  end.

(* One step of a path: the member of an object with a name, or the element
 * of an array at an index counted from 0.
 *)
Module Selector. (* Json.Selector *)

(* Json.Selector.T *)
Inductive T : Type :=
  | Name  : Utf8.String -> T
  | Index : Nat0.Fast -> T.

Abbreviation Selector := T.

(* Json.Selector.induction *)
(* [forall (P : Selector -> Prop),
 *   (forall (name : Utf8.String), P (Name name)) ->
 *   (forall (index : Nat0.Fast), P (Index index)) ->
 *   forall (s : Selector), P s]
 *)
Definition induction
  : forall (P : Selector -> Prop),
      (forall (name : Utf8.String), P (Selector.Name name)) ->
      (forall (index : Nat0.Fast), P (Selector.Index index)) ->
      forall (s : Selector), P s
  := fun (P : Selector -> Prop)
      (by_name : forall (name : Utf8.String), P (Selector.Name name))
      (by_index : forall (index : Nat0.Fast), P (Selector.Index index))
      (s : Selector) .
      match s with
      | Selector.Name name   => by_name name
      | Selector.Index index => by_index index
      end.

End Selector. (* Json.Selector *)

Abbreviation Selector := Selector.T.

(* A path from a value down to one of its parts, a selector per step. *)
Abbreviation Path := (List Selector).

(* The part one selector picks: a member by [member], an element by
 * [List.nth]; [None] when the value has no such part.
 *)
(* Json.child *)
(* [Selector -> Json -> Option Json] *)
Definition child := fun (s : Selector) (j : Json) .
  match s with
  | Selector.Name name   => member name j
  | Selector.Index index =>
      match j with
      | Json.Array l => List.nth l index
      | _            => None
      end
  end.

(* The part a path picks, one [child] per step; [None] as soon as a step
 * finds nothing.
 *)
(* Json.select *)
(* [Path -> Json -> Option Json] *)
Fixpoint select (p : Path) (j : Json) : Option Json :=
  match p with
  | []      => Some j
  | s :: p' =>
      match child s j with
      | Some k => select p' k
      | None   => None
      end
  end.

(* The same term, not the same value: a number in two forms differs from
 * itself, and so does an object from the same members in another order.
 *)
(* Json.equal_to *)
(* [Json -> Json -> Bool] *)
Fixpoint equal_to (j : Json) (k : Json) : Bool :=
  match j, k with
  | Json.Null,         Json.Null         => true
  | Json.Boolean b1,   Json.Boolean b2   => Bool.equal_to b1 b2
  | Json.Number m1 x1, Json.Number m2 x2 => (Bin.Signed.equal_to m1 m2 && Bin.Signed.equal_to x1 x2)%bool
  | Json.String s1,    Json.String s2    => Utf8.String.equal_to s1 s2
  | Json.Array l1,     Json.Array l2     => List.equal_to equal_to l1 l2
  | Json.Object l1,    Json.Object l2    =>
      List.equal_to (Product.equal_to (Utf8.String.equal_to, equal_to)%prod) l1 l2
  | _,                 _                 => false
  end.

Local Open Scope principia_bit_scope.

(* [c] as RFC 8259 asks a character of a string to be written: the quotation
 * mark, the reverse solidus and the control characters U+0000 to U+001F
 * escaped, the five that have a short form by it and the others as [\u00xx],
 * and every other character as it is.
 *)
(* Json.escape *)
(* [Utf8 -> Utf8.String] *)
Definition escape := fun (c : Utf8) .
  match c with
  | Utf8.OneByte (Byte.introduction 0 0 1 0 0 0 1 0) _ => "\"""%utf8
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _ => "\\"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 0 0) _ => "\b"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 0 1) _ => "\t"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 1 0) _ => "\n"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 0 0) _ => "\f"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 0 1) _ => "\r"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 0 0 0) _ => "\u0000"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 0 0 1) _ => "\u0001"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 0 1 0) _ => "\u0002"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 0 1 1) _ => "\u0003"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 1 0 0) _ => "\u0004"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 1 0 1) _ => "\u0005"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 1 1 0) _ => "\u0006"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 1 1 1) _ => "\u0007"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 1 1) _ => "\u000b"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 1 0) _ => "\u000e"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 1 1) _ => "\u000f"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 0 0 0) _ => "\u0010"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 0 0 1) _ => "\u0011"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 0 1 0) _ => "\u0012"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 0 1 1) _ => "\u0013"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 1 0 0) _ => "\u0014"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 1 0 1) _ => "\u0015"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 1 1 0) _ => "\u0016"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 1 1 1) _ => "\u0017"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 0 0 0) _ => "\u0018"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 0 0 1) _ => "\u0019"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 0 1 0) _ => "\u001a"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 0 1 1) _ => "\u001b"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 1 0 0) _ => "\u001c"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 1 0 1) _ => "\u001d"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 1 1 0) _ => "\u001e"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 1 1 1) _ => "\u001f"%utf8
  | _ => Utf8.String.convert.from.list (c :: [])%list
  end.

Module unescape. (* Json.unescape *)

Module code. (* Json.unescape.code *)

(* The UTF-16 code unit four hexadecimal digits spell, the most significant
 * first, as a [\u] escape writes it.
 *)
(* Json.unescape.code.unit *)
(* [Utf8 -> Utf8 -> Utf8 -> Utf8 -> Option Nat0.Fast] *)
Definition unit := fun (h3 : Utf8) (h2 : Utf8) (h1 : Utf8) (h0 : Utf8) .
  match Utf8.convert.into.hex h3, Utf8.convert.into.hex h2, Utf8.convert.into.hex h1, Utf8.convert.into.hex h0
  with
  | Some d3, Some d2, Some d1, Some d0 =>
      Some (((d3 * 10000 + d2) * 10000 + d1) * 10000 + d0)%nat0_fast
  | _, _, _, _ => None
  end.

End code. (* Json.unescape.code *)

End unescape. (* Json.unescape *)

(* The character an escape stands for, by the character after its reverse
 * solidus: a quotation mark, a reverse solidus, a solidus or one of the
 * letters [b f n r t], or [None] for any other, [u] included.
 *)
(* Json.unescape *)
(* [Utf8 -> Option Utf8] *)
Definition unescape := fun (e : Utf8) .
  match e with
  | Utf8.OneByte (Byte.introduction 0 0 1 0 0 0 1 0) _ => Some (Utf8.OneByte 0x22%byte I)
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _ => Some (Utf8.OneByte 0x5c%byte I)
  | Utf8.OneByte (Byte.introduction 0 0 1 0 1 1 1 1) _ => Some (Utf8.OneByte 0x2f%byte I)
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 0 1 0) _ => Some (Utf8.OneByte 0x08%byte I)
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 1 0) _ => Some (Utf8.OneByte 0x0c%byte I)
  | Utf8.OneByte (Byte.introduction 0 1 1 0 1 1 1 0) _ => Some (Utf8.OneByte 0x0a%byte I)
  | Utf8.OneByte (Byte.introduction 0 1 1 1 0 0 1 0) _ => Some (Utf8.OneByte 0x0d%byte I)
  | Utf8.OneByte (Byte.introduction 0 1 1 1 0 1 0 0) _ => Some (Utf8.OneByte 0x09%byte I)
  | _                                                  => None
  end.

(* [s] between quotation marks, each character as [escape] writes it. *)
(* Json.quote *)
(* [Utf8.String -> Utf8.String] *)
Definition quote := fun (s : Utf8.String) .
  ("""" ++
    List.fold.right (fun (c : Utf8) (rest : Utf8.String) . escape c ++ rest) Utf8.String.empty
      (Utf8.String.convert.into.list s)
    ++ """")%utf8.

(* The generator stands here, before the laws of reading that read its text
 * back; [convert.into] names it again once the readers are defined.
 *)
Module generator. (* Json.generator *)

Module utf8. (* Json.generator.utf8 *)

(* The JSON text of [j], with no whitespace: an array's elements and an
 * object's members in their order, a number as its significand followed, when
 * the exponent is not zero, by [e] and the exponent.
 *)
(* Json.generator.utf8.string *)
(* [Json -> Utf8.String] *)
Fixpoint string (j : Json) : Utf8.String :=
  let signed := fun (n : Bin.Signed) .
    match n with
    | Bin.Signed.Negative p => ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p))%utf8
    | Bin.Signed.Zero       => "0"%utf8
    | Bin.Signed.Positive p => Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p)
    end in
  match j with
  | Json.Null           => "null"%utf8
  | Json.Boolean b      =>
      match b with
      | true  => "true"%utf8
      | false => "false"%utf8
      end
  | Json.Number m x     =>
      match x with
      | Bin.Signed.Zero => signed m
      | _              => (signed m ++ "e" ++ signed x)%utf8
      end
  | Json.String s       => quote s
  | Json.Array []       => "[]"%utf8
  | Json.Array (a :: l) =>
      ("[" ++ string a ++
        (fix others (l : List Json) : Utf8.String :=
          match l with
          | []      => "]"%utf8
          | b :: l' => ("," ++ string b ++ others l')%utf8
          end) l)%utf8
  | Json.Object []       => "{}"%utf8
  | Json.Object (p :: l) =>
      ("{" ++
        match p with
        | Product.introduction n v => (quote n ++ ":" ++ string v)%utf8
        end ++
        (fix others (l : List (Utf8.String * Json)) : Utf8.String :=
          match l with
          | []      => "}"%utf8
          | q :: l' =>
              ("," ++
                match q with
                | Product.introduction n v => (quote n ++ ":" ++ string v)%utf8
                end ++
                others l')%utf8
          end) l)%utf8
  end.

End utf8. (* Json.generator.utf8 *)

End generator. (* Json.generator *)

(* The parser reads a list of characters and hands back what follows the part
 * it read, or a refusal: its reason and the rest of the list from the point it
 * stopped at. It tests a character it looks for by [Utf8.test.code.unit], skips
 * whitespace by [List.drop.while test.whitespace], and reads the words [null],
 * [true] and [false] by [read.literal].
 *)

Module Error. (* Json.Error *)

(* Why a text is not read as JSON: it ends too soon, holds a character that
 * cannot stand where it does, an escape RFC 8259 does not define, a surrogate
 * without its pair or a control character inside a string, or goes on after
 * its value. [OutOfFuel] is a reader that stops before it is done.
 *)
(* Json.Error.T *)
Inductive T : Type :=
  | UnexpectedEnd       : T
  | UnexpectedCharacter : T
  | InvalidEscape       : T
  | LoneSurrogate       : T
  | ControlCharacter    : T
  | TrailingInput       : T
  | OutOfFuel           : T.

Abbreviation Error := T.

(* Json.Error.induction *)
(* [forall (P : Error -> Prop),
 *    P UnexpectedEnd -> P UnexpectedCharacter -> P InvalidEscape -> P LoneSurrogate ->
 *    P ControlCharacter -> P TrailingInput -> P OutOfFuel -> forall (e : Error), P e]
 *)
Definition induction
  : forall (P : Error -> Prop),
      P UnexpectedEnd ->
      P UnexpectedCharacter ->
      P InvalidEscape ->
      P LoneSurrogate ->
      P ControlCharacter ->
      P TrailingInput ->
      P OutOfFuel ->
      forall (e : Error), P e
  := fun (P : Error -> Prop)
      (unexpected_end : P UnexpectedEnd)
      (unexpected_character : P UnexpectedCharacter)
      (invalid_escape : P InvalidEscape)
      (lone_surrogate : P LoneSurrogate)
      (control_character : P ControlCharacter)
      (trailing_input : P TrailingInput)
      (out_of_fuel : P OutOfFuel)
      (e : Error) .
      match e with
      | UnexpectedEnd       => unexpected_end
      | UnexpectedCharacter => unexpected_character
      | InvalidEscape       => invalid_escape
      | LoneSurrogate       => lone_surrogate
      | ControlCharacter    => control_character
      | TrailingInput       => trailing_input
      | OutOfFuel           => out_of_fuel
      end.

End Error. (* Json.Error *)

Abbreviation Error := Error.T.

Module read. (* Json.read *)

(* What follows the characters of [w] at the front of [l], refused at the
 * first character of [l] that differs from [w], or at the end of [l].
 *)
(* Json.read.literal *)
(* [List Utf8 -> List Utf8 -> Result (List Utf8) (Error * List Utf8)] *)
Fixpoint literal (w : List Utf8) (l : List Utf8)
  : Result (List Utf8) (Error * List Utf8) :=
  match w with
  | []      => Result.Ok l
  | x :: w' =>
      match l with
      | []      => Result.Error (Error.UnexpectedEnd, [])%prod
      | c :: l' =>
          match Utf8.equal_to c x with
          | true  => literal w' l'
          | false => Result.Error (Error.UnexpectedCharacter, c :: l')%prod
          end
      end
  end.

(* The digits at the front of [l], as many as there are, and what follows
 * them.
 *)
(* Json.read.digits *)
(* [List Utf8 -> Literal.DEC.Unsigned * List Utf8] *)
Fixpoint digits (l : List Utf8) : Literal.DEC.Unsigned * List Utf8 :=
  match l with
  | []      => (Literal.DEC.Unsigned.End, [])%prod
  | c :: l' =>
      match Utf8.convert.into.dec c with
      | Some digit => Product.map.first digit (digits l')
      | None       => (Literal.DEC.Unsigned.End, l)%prod
      end
  end.

(* The integer part of a number at the front of [l]: [0] alone, or digits
 * opening with one from 1.
 *)
(* Json.read.integer *)
(* [List Utf8 -> Result (Literal.DEC.Unsigned * List Utf8) (Error * List Utf8)] *)
Definition integer := fun (l : List Utf8) .
  match l with
  | []      => Result.Error (Error.UnexpectedEnd, [])%prod
  | c :: l' =>
      match Utf8.test.code.unit c 0x30%byte with
      | true  => Result.Ok (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End, l')%prod
      | false =>
          match read.digits l with
          | Product.introduction Literal.DEC.Unsigned.End _ =>
              Result.Error (Error.UnexpectedCharacter, c :: l')%prod
          | r => Result.Ok r
          end
      end
  end.

(* The digits after a [.] at the front of [l], or [None] when there is no
 * [.]; a [.] with no digit after it is refused where the digit should be.
 *)
(* Json.read.fraction *)
(* [List Utf8 -> Result (Option Literal.DEC.Unsigned * List Utf8) (Error * List Utf8)] *)
Definition fraction := fun (l : List Utf8) .
  match l with
  | []      => Result.Ok (None, l)%prod
  | c :: l' =>
      match Utf8.test.code.unit c 0x2e%byte with
      | true  =>
          match read.digits l' with
          | Product.introduction Literal.DEC.Unsigned.End _ =>
              match l' with
              | []       => Result.Error (Error.UnexpectedEnd, [])%prod
              | d :: l'' => Result.Error (Error.UnexpectedCharacter, d :: l'')%prod
              end
          | Product.introduction f l'' => Result.Ok (Some f, l'')%prod
          end
      | false => Result.Ok (None, l)%prod
      end
  end.

(* The exponent after an [e] or [E] at the front of [l], a sign or nothing
 * and digits, or 0 when there is no [e] or [E]; an exponent with no digit is
 * refused where the digit should be.
 *)
(* Json.read.exponent *)
(* [List Utf8 -> Result (Bin.Signed * List Utf8) (Error * List Utf8)] *)
Definition exponent := fun (l : List Utf8) .
  let signed := fun (l' : List Utf8) .
    let sign := match l' with
      | []       => (false, l')%prod
      | c :: l'' =>
          match Utf8.test.code.unit c 0x2d%byte with
          | true  => (true, l'')%prod
          | false =>
              match Utf8.test.code.unit c 0x2b%byte with
              | true  => (false, l'')%prod
              | false => (false, l')%prod
              end
          end
      end in
    match read.digits (Product.second sign) with
    | Product.introduction Literal.DEC.Unsigned.End _ =>
        match Product.second sign with
        | []        => Result.Error (Error.UnexpectedEnd, [])%prod
        | d :: l''' => Result.Error (Error.UnexpectedCharacter, d :: l''')%prod
        end
    | Product.introduction x l'' =>
        Result.Ok
          (match Product.first sign with
            | true  => Bin.Signed.negate (Bin.Signed.convert.from.nat0.fast (Nat0.Fast.convert.from.dec 0%nat0_fast x))
            | false => Bin.Signed.convert.from.nat0.fast (Nat0.Fast.convert.from.dec 0%nat0_fast x)
            end,
            l'')%prod
    end in
  match l with
  | []      => Result.Ok (Bin.Signed.Zero, l)%prod
  | c :: l' =>
      match (Utf8.test.code.unit c 0x65%byte || Utf8.test.code.unit c 0x45%byte)%bool with
      | true  => signed l'
      | false => Result.Ok (Bin.Signed.Zero, l)%prod
      end
  end.

Module number. (* Json.read.number *)

(* A number with no sign at the front of [l]: an integer part, a fraction and
 * an exponent. The magnitude is every digit read, and the exponent is the one
 * written less the digits after the point, so [1.50] is [150] and [-2].
 *)
(* Json.read.number.unsigned *)
(* [List Utf8 -> Result ((Nat0.Fast * Bin.Signed) * List Utf8) (Error * List Utf8)] *)
Definition unsigned := fun (l : List Utf8) .
  let count := fix count (d : Literal.DEC.Unsigned) : Nat0.Fast :=
    match d with
    | Literal.DEC.Unsigned.End      => 0%nat0_fast
    | Literal.DEC.Unsigned.Zero d'  => (count d' + 1)%nat0_fast
    | Literal.DEC.Unsigned.One d'   => (count d' + 1)%nat0_fast
    | Literal.DEC.Unsigned.Two d'   => (count d' + 1)%nat0_fast
    | Literal.DEC.Unsigned.Three d' => (count d' + 1)%nat0_fast
    | Literal.DEC.Unsigned.Four d'  => (count d' + 1)%nat0_fast
    | Literal.DEC.Unsigned.Five d'  => (count d' + 1)%nat0_fast
    | Literal.DEC.Unsigned.Six d'   => (count d' + 1)%nat0_fast
    | Literal.DEC.Unsigned.Seven d' => (count d' + 1)%nat0_fast
    | Literal.DEC.Unsigned.Eight d' => (count d' + 1)%nat0_fast
    | Literal.DEC.Unsigned.Nine d'  => (count d' + 1)%nat0_fast
    end in
  match read.integer l with
  | Result.Error e => Result.Error e
  | Result.Ok (Product.introduction i l1) =>
      match read.fraction l1 with
      | Result.Error e => Result.Error e
      | Result.Ok (Product.introduction f l2) =>
          match read.exponent l2 with
          | Result.Error e => Result.Error e
          | Result.Ok (Product.introduction x l3) =>
              match f with
              | None => Result.Ok ((Nat0.Fast.convert.from.dec 0%nat0_fast i, x), l3)%prod
              | Some f' =>
                  Result.Ok
                    ((Nat0.Fast.convert.from.dec (Nat0.Fast.convert.from.dec 0%nat0_fast i) f',
                        (x - Bin.Signed.convert.from.nat0.fast (count f'))%b),
                      l3)%prod
              end
          end
      end
  end.

End number. (* Json.read.number *)

(* A number at the front of [l], as RFC 8259 writes one: a [-] or nothing,
 * then [read.number.unsigned].
 *)
(* Json.read.number *)
(* [List Utf8 -> Result ((Bin.Signed * Bin.Signed) * List Utf8) (Error * List Utf8)] *)
Definition number := fun (l : List Utf8) .
  let unsigned :=
    Result.map (Product.map.first (Product.map.first Bin.Signed.convert.from.nat0.fast)) (read.number.unsigned l) in
  match l with
  | []      => unsigned
  | c :: l' =>
      match Utf8.test.code.unit c 0x2d%byte with
      | true  =>
          Result.map
            (Product.map.first
              (Product.map.first (fun (n : Nat0.Fast) . Bin.Signed.negate (Bin.Signed.convert.from.nat0.fast n))))
            (read.number.unsigned l')
      | false => unsigned
      end
  end.

(* The characters of a string up to its closing quotation mark, and what
 * follows that mark: the escapes of RFC 8259 are read back, a [\u] escape of
 * U+D800 to U+DBFF only with a second one of U+DC00 to U+DFFF, the two
 * standing for one character past U+FFFF. A control character written as it
 * is is refused where it stands, and a bad escape or a lone surrogate at its
 * reverse solidus.
 *)
(* Json.read.characters *)
(* [List Utf8 -> Result (List Utf8 * List Utf8) (Error * List Utf8)] *)
Fixpoint characters (l : List Utf8)
  : Result (List Utf8 * List Utf8) (Error * List Utf8) :=
  let prepend := fun (c : Utf8) (l' : List Utf8) .
    Result.map (Product.map.first (fun (s : List Utf8) . c :: s)) (characters l') in
  let unit := fun (u : Nat0.Fast) (l' : List Utf8) .
    match Utf8.convert.from.u32 (U32.convert.from.nat0.fast u) with
    | Some c => prepend c l'
    | None   => Result.Error (Error.LoneSurrogate, l)%prod
    end in
  let pair := fun (high : Nat0.Fast) (l' : List Utf8) .
    match l' with
    | b :: u :: k3 :: k2 :: k1 :: k0 :: l'' =>
        match
          (Utf8.test.code.unit b 0x5c%byte && Utf8.test.code.unit u 0x75%byte)%bool
        with
        | false => Result.Error (Error.LoneSurrogate, l)%prod
        | true  =>
            match unescape.code.unit k3 k2 k1 k0 with
            | None     => Result.Error (Error.LoneSurrogate, l)%prod
            | Some low =>
                match
                  (Nat0.Fast.less_than_or_equal_to 1101110000000000%nat0_fast low
                   && Nat0.Fast.less_than_or_equal_to low 1101111111111111%nat0_fast)%bool
                with
                | false => Result.Error (Error.LoneSurrogate, l)%prod
                | true  =>
                    unit
                      (10000000000000000
                        + Nat0.Fast.sub.saturating high 1101100000000000 * 10000000000
                        + Nat0.Fast.sub.saturating low 1101110000000000)%nat0_fast
                      l''
                end
            end
        end
    | _ => Result.Error (Error.LoneSurrogate, l)%prod
    end in
  match l with
  | []      => Result.Error (Error.UnexpectedEnd, [])%prod
  | c :: l' =>
      match Utf8.test.code.unit c 0x22%byte with
      | true  => Result.Ok ([], l')%prod
      | false =>
          match Utf8.test.code.unit c 0x5c%byte with
          | false =>
              match Utf8.test.c0.control c with
              | true  => Result.Error (Error.ControlCharacter, c :: l')%prod
              | false => prepend c l'
              end
          | true  =>
              match l' with
              | []       => Result.Error (Error.UnexpectedEnd, [])%prod
              | e :: l'' =>
                  match unescape e with
                  | Some c' => prepend c' l''
                  | None    =>
                      match Utf8.test.code.unit e 0x75%byte with
                      | false => Result.Error (Error.InvalidEscape, c :: l')%prod
                      | true  =>
                          match l'' with
                          | h3 :: h2 :: h1 :: h0 :: l''' =>
                              match unescape.code.unit h3 h2 h1 h0 with
                              | None      => Result.Error (Error.InvalidEscape, c :: l')%prod
                              | Some high =>
                                  match
                                    (Nat0.Fast.less_than_or_equal_to 1101100000000000%nat0_fast high
                                      && Nat0.Fast.less_than_or_equal_to high 1101101111111111%nat0_fast)%bool
                                  with
                                  | false => unit high l'''
                                  | true  => pair high l'''
                                  end
                              end
                          | _ => Result.Error (Error.InvalidEscape, c :: l')%prod
                          end
                      end
                  end
              end
          end
      end
  end.

(* A string at the front of [l]: its opening quotation mark, then
 * [read.characters].
 *)
(* Json.read.string *)
(* [List Utf8 -> Result (Utf8.String * List Utf8) (Error * List Utf8)] *)
Definition string := fun (l : List Utf8) .
  match l with
  | []      => Result.Error (Error.UnexpectedEnd, [])%prod
  | c :: l' =>
      match Utf8.test.code.unit c 0x22%byte with
      | true  => Result.map (Product.map.first Utf8.String.convert.from.list) (read.characters l')
      | false => Result.Error (Error.UnexpectedCharacter, c :: l')%prod
      end
  end.

(* A string, a number, a boolean or null at the front of [l], the four
 * primitive types of RFC 8259, and what follows it. The first character
 * chooses the reader, so a refusal is the chosen reader's own.
 *)
(* Json.read.primitive *)
(* [List Utf8 -> Result (Json * List Utf8) (Error * List Utf8)] *)
Definition primitive := fun (l : List Utf8) .
  match l with
  | []     => Result.Error (Error.UnexpectedEnd, [])%prod
  | c :: _ =>
      match Utf8.test.code.unit c 0x22%byte with
      | true  => Result.map (Product.map.first Json.String) (read.string l)
      | false =>
          match Utf8.test.code.unit c 0x6e%byte with
          | true  =>
              Result.map (fun (r : List Utf8) . (Json.Null, r)%prod)
                (read.literal (Utf8.String.convert.into.list "null"%utf8) l)
          | false =>
              match Utf8.test.code.unit c 0x74%byte with
              | true  =>
                  Result.map (fun (r : List Utf8) . (Json.Boolean true, r)%prod)
                    (read.literal (Utf8.String.convert.into.list "true"%utf8) l)
              | false =>
                  match Utf8.test.code.unit c 0x66%byte with
                  | true  =>
                      Result.map (fun (r : List Utf8) . (Json.Boolean false, r)%prod)
                        (read.literal (Utf8.String.convert.into.list "false"%utf8) l)
                  | false =>
                      match Utf8.convert.into.dec c, Utf8.test.code.unit c 0x2d%byte with
                      | None, false => Result.Error (Error.UnexpectedCharacter, l)%prod
                      | _,    _     =>
                          match read.number l with
                          | Result.Error e => Result.Error e
                          | Result.Ok (Product.introduction (Product.introduction m x) r) =>
                              Result.Ok (Json.Number m x, r)%prod
                          end
                      end
                  end
              end
          end
      end
  end.

(* The three readers that call one another, each on what is left of a text:
 * a value, the elements of an array after its opening bracket, and the
 * members of an object after its opening brace.
 *)
Module Readers. (* Json.read.Readers *)

(* Json.read.Readers.T *)
Inductive T : Type :=
  | introduction
    : forall (value : List Utf8 -> Result (Json * List Utf8) (Error * List Utf8))
        (elements : List Utf8 -> Result (List Json * List Utf8) (Error * List Utf8))
        (members : List Utf8 -> Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8)),
        T.

Abbreviation Readers := T.

(* Json.read.Readers.value *)
(* [Readers -> List Utf8 -> Result (Json * List Utf8) (Error * List Utf8)] *)
Definition value := fun (R : Readers) .
  match R with
  | read.Readers.introduction v _ _ => v
  end.

(* Json.read.Readers.elements *)
(* [Readers -> List Utf8 -> Result (List Json * List Utf8) (Error * List Utf8)] *)
Definition elements := fun (R : Readers) .
  match R with
  | read.Readers.introduction _ e _ => e
  end.

(* Json.read.Readers.members *)
(* [Readers -> List Utf8 -> Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8)] *)
Definition members := fun (R : Readers) .
  match R with
  | read.Readers.introduction _ _ m => m
  end.

End Readers. (* Json.read.Readers *)

Abbreviation Readers := Readers.T.

(* The readers with no fuel left: each refuses with [OutOfFuel] where it
 * stands, but a text that ends before its value is refused as cut short, as
 * on every fuel.
 *)
(* Json.read.exhausted *)
(* [Readers] *)
Definition exhausted : Readers :=
  read.Readers.introduction
    (fun (l : List Utf8) .
      match List.drop.while test.whitespace l with
      | []     => Result.Error (Error.UnexpectedEnd, [])%prod
      | c :: r => Result.Error (Error.OutOfFuel, c :: r)%prod
      end)
    (fun (l : List Utf8) . Result.Error (Error.OutOfFuel, l)%prod)
    (fun (l : List Utf8) . Result.Error (Error.OutOfFuel, l)%prod).

(* The three readers on one more unit of fuel, each calling the readers of
 * [R] for what it reads next.
 *)
(* Json.read.step *)
(* [Readers -> Readers] *)
Definition step := fun (R : Readers) .
  read.Readers.introduction
    (fun (l : List Utf8) .
      let l' := List.drop.while test.whitespace l in
      match l' with
      | []     => Result.Error (Error.UnexpectedEnd, [])%prod
      | c :: r =>
          match Utf8.test.code.unit c 0x5b%byte with
          | true  =>
              match List.drop.while test.whitespace r with
              | []      => Result.Error (Error.UnexpectedEnd, [])%prod
              | d :: r' =>
                  match Utf8.test.code.unit d 0x5d%byte with
                  | true  => Result.Ok (Json.Array [], r')%prod
                  | false =>
                      Result.map (Product.map.first Json.Array) (read.Readers.elements R r)
                  end
              end
          | false =>
              match Utf8.test.code.unit c 0x7b%byte with
              | true  =>
                  match List.drop.while test.whitespace r with
                  | []      => Result.Error (Error.UnexpectedEnd, [])%prod
                  | d :: r' =>
                      match Utf8.test.code.unit d 0x7d%byte with
                      | true  => Result.Ok (Json.Object [], r')%prod
                      | false =>
                          Result.map (Product.map.first Json.Object)
                            (read.Readers.members R r)
                      end
                  end
              | false => read.primitive l'
              end
          end
      end)
    (fun (l : List Utf8) .
      match read.Readers.value R l with
      | Result.Error e                       => Result.Error e
      | Result.Ok (Product.introduction v r) =>
          match List.drop.while test.whitespace r with
          | []      => Result.Error (Error.UnexpectedEnd, [])%prod
          | c :: r' =>
              match Utf8.test.code.unit c 0x2c%byte with
              | true  =>
                  Result.map (Product.map.first (fun (vs : List Json) . v :: vs))
                    (read.Readers.elements R r')
              | false =>
                  match Utf8.test.code.unit c 0x5d%byte with
                  | true  => Result.Ok (v :: [], r')%prod
                  | false => Result.Error (Error.UnexpectedCharacter, c :: r')%prod
                  end
              end
          end
      end)
    (fun (l : List Utf8) .
      match read.string (List.drop.while test.whitespace l) with
      | Result.Error e                       => Result.Error e
      | Result.Ok (Product.introduction n r) =>
          match List.drop.while test.whitespace r with
          | []      => Result.Error (Error.UnexpectedEnd, [])%prod
          | c :: r' =>
              match Utf8.test.code.unit c 0x3a%byte with
              | false => Result.Error (Error.UnexpectedCharacter, c :: r')%prod
              | true  =>
                  match read.Readers.value R r' with
                  | Result.Error e                         => Result.Error e
                  | Result.Ok (Product.introduction v r'') =>
                      match List.drop.while test.whitespace r'' with
                      | []        => Result.Error (Error.UnexpectedEnd, [])%prod
                      | d :: r''' =>
                          match Utf8.test.code.unit d 0x2c%byte with
                          | true  =>
                              Result.map
                                (Product.map.first
                                  (fun (ms : List (Utf8.String * Json)) . (n, v)%prod :: ms))
                                (read.Readers.members R r''')
                          | false =>
                              match Utf8.test.code.unit d 0x7d%byte with
                              | true  => Result.Ok ((n, v)%prod :: [], r''')%prod
                              | false =>
                                  Result.Error (Error.UnexpectedCharacter, d :: r''')%prod
                              end
                          end
                      end
                  end
              end
          end
      end).

(* [read.step] taken [fuel] times from [R], read off the bits of [fuel]:
 * [b :: 0] takes the steps of [b] twice, [b :: 1] one more.
 *)
(* Json.read.iterate *)
(* [Nat.Fast -> Readers -> Readers] *)
Fixpoint iterate (fuel : Nat.Fast) (R : Readers) : Readers :=
  match fuel with
  | Nat.Fast.Unity        => read.step R
  | Nat.Fast.AppendZero b => iterate b (iterate b R)
  | Nat.Fast.AppendOne b  => read.step (iterate b (iterate b R))
  end.

(* A value at the front of [l] after its whitespace, and what follows the
 * value. The readers on [fuel] are [read.step] taken [fuel] times from
 * [read.exhausted]. An empty array or object is read here; the elements and
 * members of the others are read by the two readers below, on the same fuel.
 *)
(* Json.read.value *)
(* [Nat.Fast -> List Utf8 -> Result (Json * List Utf8) (Error * List Utf8)] *)
Definition value := fun (fuel : Nat.Fast) (l : List Utf8) .
  read.Readers.value (read.iterate fuel read.exhausted) l.

(* The elements of an array after its opening bracket, each followed by a
 * comma or by the closing bracket, and what follows that bracket.
 *)
(* Json.read.elements *)
(* [Nat.Fast -> List Utf8 -> Result (List Json * List Utf8) (Error * List Utf8)] *)
Definition elements := fun (fuel : Nat.Fast) (l : List Utf8) .
  read.Readers.elements (read.iterate fuel read.exhausted) l.

(* The members of an object after its opening brace, each a name, a colon and
 * a value followed by a comma or by the closing brace, and what follows that
 * brace.
 *)
(* Json.read.members *)
(* [Nat.Fast -> List Utf8 -> Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8)] *)
Definition members := fun (fuel : Nat.Fast) (l : List Utf8) .
  read.Readers.members (read.iterate fuel read.exhausted) l.

End read. (* Json.read *)

(* [base] and two more for each character of [l]. Every fuel from
 * [fuel 1 l] on is [fuel base l] for some [base].
 *)
(* Json.fuel *)
(* [Nat.Fast -> List Utf8 -> Nat.Fast] *)
Definition fuel := fun (base : Nat.Fast) (l : List Utf8) .
  List.fold.right (fun (_ : Utf8) (n : Nat.Fast) . (++ (++ n))%nat_fast) base l.

Module refusal. (* Json.refusal *)

(* A refusal that is one for want of fuel has [OutOfFuel] as its reason. *)
(* Json.refusal.reason *)
Lemma reason
  : forall {A : Type} {B : Type} {a : Error} {x : B} {r : B},
      @Result.Error A (Error * B) (a, x)%prod
      = Result.Error (Error.OutOfFuel, r)%prod ->
      a = Error.OutOfFuel.
Proof.
  intros A B a x r e.
  match (Product.introduction.injectivity (Result.error.injectivity &e)) with | ea _ end.
  ipso &ea.
Qed.

End refusal. (* Json.refusal *)

Module classification. (* Json.classification *)

Module null. (* Json.classification.null *)

(* Json.classification.null.specification *)
Theorem specification
  : forall (j : Json), test.null j = true <-> j = Json.Null.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l | l end.
    + quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End null. (* Json.classification.null *)

Module boolean. (* Json.classification.boolean *)

(* Json.classification.boolean.specification *)
Theorem specification
  : forall (j : Json), test.boolean j = true <-> forsome (b : Bool), j = Json.Boolean b.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + exists &b.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro h.
    match &h with | introduction b e end.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End boolean. (* Json.classification.boolean *)

Module number. (* Json.classification.number *)

(* Json.classification.number.specification *)
Theorem specification
  : forall (j : Json),
      test.number j = true
      <-> forsome (significand : Bin.Signed) (exponent : Bin.Signed),
            j = Json.Number significand exponent.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + exists &significand, &exponent.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro h.
    match &h with | introduction significand h' end.
    match &h' with | introduction exponent e end.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End number. (* Json.classification.number *)

Module string. (* Json.classification.string *)

(* Json.classification.string.specification *)
Theorem specification
  : forall (j : Json), test.string j = true <-> forsome (s : Utf8.String), j = Json.String s.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + exists &s.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro h.
    match &h with | introduction s e end.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End string. (* Json.classification.string *)

Module array. (* Json.classification.array *)

(* Json.classification.array.specification *)
Theorem specification
  : forall (j : Json), test.array j = true <-> forsome (l : List Json), j = Json.Array l.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + exists &l.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
  - intro h.
    match &h with | introduction l e end.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End array. (* Json.classification.array *)

Module object. (* Json.classification.object *)

(* Json.classification.object.specification *)
Theorem specification
  : forall (j : Json),
      test.object j = true <-> forsome (l : List (Utf8.String * Json)), j = Json.Object l.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + exists &l.
      quod idem est.
  - intro h.
    match &h with | introduction l e end.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End object. (* Json.classification.object *)

End classification. (* Json.classification *)

Module boolean. (* Json.boolean *)

(* Json.boolean.injectivity *)
Theorem injectivity
  : forall {b1 : Bool} {b2 : Bool}, Json.Boolean b1 = Json.Boolean b2 -> b1 = b2.
Proof.
  intros b1 b2 e.
  congru boolean, e |- e'.
  simpl in e'.
  ipso (Option.some.injectivity e').
Qed.

(* Json.boolean.specification *)
Theorem specification
  : forall (j : Json) (b : Bool), boolean j = Some b <-> j = Json.Boolean b.
Proof.
  intros j b.
  divide et impera.
  - intro e.
    match &j with | | b' | significand exponent | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      leibniz (Option.some.injectivity &e) in |- *.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End boolean. (* Json.boolean *)

Module number. (* Json.number *)

(* Json.number.injectivity *)
Theorem injectivity
  : forall {significand1 : Bin.Signed} {exponent1 : Bin.Signed}
      {significand2 : Bin.Signed} {exponent2 : Bin.Signed},
      Json.Number significand1 exponent1 = Json.Number significand2 exponent2
      -> significand1 = significand2 /\ exponent1 = exponent2.
Proof.
  intros significand1 exponent1 significand2 exponent2 e.
  congru number, e |- e'.
  simpl in e'.
  ipso (Product.introduction.injectivity (Option.some.injectivity e')).
Qed.

(* Json.number.specification *)
Theorem specification
  : forall (j : Json) (significand : Bin.Signed) (exponent : Bin.Signed),
      number j = Some (significand, exponent)%prod <-> j = Json.Number significand exponent.
Proof.
  intros j significand exponent.
  divide et impera.
  - intro e.
    match &j with | | b | significand' exponent' | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with
      | em ex
      end.
      leibniz &em, &ex in |- *.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End number. (* Json.number *)

Module string. (* Json.string *)

(* Json.string.injectivity *)
Theorem injectivity
  : forall {s1 : Utf8.String} {s2 : Utf8.String}, Json.String s1 = Json.String s2 -> s1 = s2.
Proof.
  intros s1 s2 e.
  congru string, e |- e'.
  simpl in e'.
  ipso (Option.some.injectivity e').
Qed.

(* Json.string.specification *)
Theorem specification
  : forall (j : Json) (s : Utf8.String), string j = Some s <-> j = Json.String s.
Proof.
  intros j s.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s' | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      leibniz (Option.some.injectivity &e) in |- *.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End string. (* Json.string *)

Module array. (* Json.array *)

(* Json.array.injectivity *)
Theorem injectivity
  : forall {l1 : List Json} {l2 : List Json}, Json.Array l1 = Json.Array l2 -> l1 = l2.
Proof.
  intros l1 l2 e.
  congru array, e |- e'.
  simpl in e'.
  ipso (Option.some.injectivity e').
Qed.

(* Json.array.specification *)
Theorem specification
  : forall (j : Json) (l : List Json), array j = Some l <-> j = Json.Array l.
Proof.
  intros j l.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l' | l' end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      leibniz (Option.some.injectivity &e) in |- *.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End array. (* Json.array *)

Module object. (* Json.object *)

(* Json.object.injectivity *)
Theorem injectivity
  : forall {l1 : List (Utf8.String * Json)} {l2 : List (Utf8.String * Json)},
      Json.Object l1 = Json.Object l2 -> l1 = l2.
Proof.
  intros l1 l2 e.
  congru object, e |- e'.
  simpl in e'.
  ipso (Option.some.injectivity e').
Qed.

(* Json.object.specification *)
Theorem specification
  : forall (j : Json) (l : List (Utf8.String * Json)), object j = Some l <-> j = Json.Object l.
Proof.
  intros j l.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l' | l' end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      leibniz (Option.some.injectivity &e) in |- *.
      quod idem est.
  - intro e.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End object. (* Json.object *)

Module member. (* Json.member *)

(* Json.member.absence *)
Theorem absence
  : forall (name : Utf8.String) (j : Json), test.object j = false -> member name j = None.
Proof.
  intros name j e.
  match &j with | | b | significand exponent | s | l | l end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in &e.
    ex &e quodlibet.
Qed.

(* The scan of the members answers what [Map.Sorted.find] answers in the map
 * the members make. [Map.Sorted.convert.from.list] folds the members into a
 * map from the left, so the proof runs over a map [m0] that stands for the
 * members already inserted.
 *)
(* Json.member.projection *)
Theorem projection
  : forall (name : Utf8.String) (l : List (Utf8.String * Json)),
      member name (Json.Object l)
      = Map.Sorted.find name (Map.Sorted.convert.from.list Utf8.String.compare l).
Proof.
  intros name l.
  let ins
    := fun (m : Map.Sorted Utf8.String.compare Json) (p : Utf8.String * Json) .
        Map.Sorted.insert (Product.first p) (Product.second p) m.
  lemma general
    : forall (k : List (Utf8.String * Json)) (m0 : Map.Sorted Utf8.String.compare Json),
        Map.Sorted.find &name (List.fold.left &ins m0 k)
        = match member &name (Json.Object k) with
          | Some v => Some v
          | None   => Map.Sorted.find &name m0
          end.
  {
    intro k.
    match &k with | | p k' by IH end per List.induction.
    - intro m0.
      simpl in |- *.
      quod idem est.
    - intro m0.
      lemma step
        : List.fold.left &ins &m0 (&p :: &k')%list = List.fold.left &ins (&ins &m0 &p) &k'.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &step, (&IH (&ins &m0 &p)) in |- *.
      lemma cons
        : member &name (Json.Object (&p :: &k')%list)
          = match member &name (Json.Object &k') with
            | Some v => Some v
            | None   =>
                match Utf8.String.equal_to &name (Product.first &p) with
                | true  => Some (Product.second &p)
                | false => None
                end
            end.
      {
        match (member &name (Json.Object &k')) with | | v end |- e.
        + simpl member in &e |- *.
          simpl in |- *.
          leibniz &e in |- *.
          simpl in |- *.
          quod idem est.
        + simpl member in &e |- *.
          simpl in |- *.
          leibniz &e in |- *.
          simpl in |- *.
          quod idem est.
      }
      leibniz &cons in |- *.
      match (member &name (Json.Object &k')) with | | v end.
      + match (Utf8.String.equal_to &name (Product.first &p)) with | | end |- q.
        * let proof q'
            := modus aequans
                (Ordered.comparison.equality.reflection &name (Product.first &p)), &q.
          leibniz &q' in |- *.
          ipso (Map.Sorted.insertion.retrieval (Product.first &p) (Product.second &p) &m0).
        * let proof ne
            := modus aequans
                (Ordered.comparison.equality.refutation &name (Product.first &p)), &q.
          ipso
            (Map.Sorted.insertion.independence
              &name (Product.first &p) (Product.second &p) &m0 &ne).
      + quod idem est.
  }
  simpl Map.Sorted.convert.from.list in |- *.
  let &ins in |- *.
  leibniz
    (&general &l (Map.Sorted.empty Utf8.String.compare)),
    (Map.Sorted.emptiness Utf8.String.compare Json &name)
    in |- *.
  match (member &name (Json.Object &l)) with | | v end.
  - quod idem est.
  - quod idem est.
Qed.

(* Json.member.retrieval *)
Theorem retrieval
  : forall (name : Utf8.String) (l : List (Utf8.String * Json)) (v : Json),
      member name (Json.Object (List.append l (name, v)%prod)) = Some v.
Proof.
  intros name l v.
  leibniz (member.projection &name (List.append &l (&name, &v)%prod)) in |- *.
  ipso (Map.Sorted.conversion.list.retrieval Utf8.String.compare &l &name &v).
Qed.

(* Json.member.independence *)
Theorem independence
  : forall (name : Utf8.String) (l : List (Utf8.String * Json)) (p : Utf8.String * Json),
      ~ (name = Product.first p) ->
      member name (Json.Object (List.append l p)) = member name (Json.Object l).
Proof.
  intros name l p ne.
  leibniz (member.projection &name (List.append &l &p)), (member.projection &name &l) in |- *.
  ipso (Map.Sorted.conversion.list.independence Utf8.String.compare &l &p &name &ne).
Qed.

End member. (* Json.member *)

Module selection. (* Json.selection *)

(* Json.selection.identity *)
Theorem identity : forall (j : Json), select [] j = Some j.
Proof.
  intro j.
  simpl in |- *.
  quod idem est.
Qed.

Module composition. (* Json.selection.composition *)

Module over. (* Json.selection.composition.over *)

(* A path made of two selects what the second selects in what the first
 * selects.
 *)
(* Json.selection.composition.over.concatenation *)
Theorem concatenation
  : forall (p : Path) (q : Path) (j : Json),
      select (p ++ q) j
      = match select p j with
        | Some k => select q k
        | None   => None
        end.
Proof.
  intros p q j.
  extro &j.
  match &p with | | s p' by IH end per List.induction.
  - intro j.
    simpl in |- *.
    quod idem est.
  - intro j.
    simpl in |- *.
    match (child &s &j) with | | k end.
    + quod idem est.
    + ipso (&IH &k).
Qed.

End over. (* Json.selection.composition.over *)

End composition. (* Json.selection.composition *)

(* Json.selection.name *)
Theorem name
  : forall (n : Utf8.String) (j : Json), select (Selector.Name n :: []) j = member n j.
Proof.
  intros n j.
  simpl select, child in |- *.
  match (member &n &j) with | | k end.
  - quod idem est.
  - quod idem est.
Qed.

(* Json.selection.index *)
Theorem index
  : forall (i : Nat0.Fast) (l : List Json),
      select (Selector.Index i :: []) (Json.Array l) = List.nth l i.
Proof.
  intros i l.
  simpl select, child in |- *.
  match (List.nth &l &i) with | | k end.
  - quod idem est.
  - quod idem est.
Qed.

End selection. (* Json.selection *)

Module equality. (* Json.equality *)

(* Json.equality.reflection *)
Theorem reflection
  : forall (j : Json) (k : Json), equal_to j k = true <-> j = k.
Proof.
  intro j.
  match &j with
  | Null | Boolean b | Number significand exponent | String s | Array l all | Object l all
  end per Json.induction.
  - intro k.
    match &k with | | b' | significand' exponent' | s' | l' | l' end; simpl in |- *.
    + divide et impera; intro e; quod idem est.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | significand' exponent' | s' | l' | l' end; simpl in |- *.
    + divide et impera; intro e; ex &e quodlibet.
    + let proof rb := Bool.equality.reflection &b &b'.
      divide et impera.
      * intro e.
        leibniz (modus aequans &rb, &e) in |- *.
        quod idem est.
      * intro e.
        ipso (modus aequans &rb, (boolean.injectivity &e)).
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | significand' exponent' | s' | l' | l' end; simpl in |- *.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + let proof rm : Bin.Signed.equal_to &significand &significand' = true <-> &significand = &significand'
        := Ordered.comparison.equality.reflection &significand &significand'.
      let proof rx : Bin.Signed.equal_to &exponent &exponent' = true <-> &exponent = &exponent'
        := Ordered.comparison.equality.reflection &exponent &exponent'.
      match (Bin.Signed.equal_to &significand &significand') with | | end.
      * simpl in |- *.
        let proof em := modus aequans &rm, (Identity.reflexivity true).
        divide et impera.
        -- intro e.
          let proof ee := modus aequans &rx, &e.
          leibniz &em, &ee in |- *.
          quod idem est.
        -- intro e.
          match (number.injectivity &e) with | _ ee end.
          ipso (modus aequans &rx, &ee).
      * simpl in |- *.
        divide et impera.
        -- intro e.
          ex &e quodlibet.
        -- intro e.
          match (number.injectivity &e) with | em _ end.
          let proof t := modus aequans &rm, &em.
          ex &t quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | significand' exponent' | s' | l' | l' end; simpl in |- *.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + let proof rs : Utf8.String.equal_to &s &s' = true <-> &s = &s'
        := Ordered.comparison.equality.reflection &s &s'.
      divide et impera.
      * intro e.
        leibniz (modus aequans &rs, &e) in |- *.
        quod idem est.
      * intro e.
        ipso (modus aequans &rs, (string.injectivity &e)).
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | significand' exponent' | s' | l' | l' end; simpl in |- *.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + let proof r := List.equality.local.reflection equal_to &l &all &l'.
      divide et impera.
      * intro e.
        leibniz (modus aequans &r, &e) in |- *.
        quod idem est.
      * intro e.
        ipso (modus aequans &r, (array.injectivity &e)).
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | significand' exponent' | s' | l' | l' end; simpl in |- *.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + lemma members
        : List.All
            (fun (p : Utf8.String * Json) .
              forall (q : Utf8.String * Json),
                Product.equal_to (Utf8.String.equal_to, equal_to)%prod p q = true <-> p = q)
            &l.
      {
        ipso
          (List.quantification.all.monotonicity
            (fun (p : Utf8.String * Json)
              (h : forall (k : Json),
                      equal_to (Product.second p) k = true <-> Product.second p = k) .
              Product.equality.local.reflection (Utf8.String.equal_to, equal_to)%prod p
                (fun (n : Utf8.String) .
                  Ordered.comparison.equality.reflection (Product.first p) n)
                h)
            &all).
      }
      let proof r
        := List.equality.local.reflection (Product.equal_to (Utf8.String.equal_to, equal_to)%prod) &l &members &l'.
      divide et impera.
      * intro e.
        leibniz (modus aequans &r, &e) in |- *.
        quod idem est.
      * intro e.
        ipso (modus aequans &r, (object.injectivity &e)).
Qed.

End equality. (* Json.equality *)

Module fuel. (* Json.fuel *)

(* Json.fuel.unfolding *)
Theorem unfolding
  : forall (f : Nat.Fast) (c : Utf8) (l : List Utf8),
      fuel f (c :: l) = (++ (++ (fuel f l)))%nat_fast.
Proof.
  intros f c l.
  ipso (Identity.reflexivity _).
Qed.

(* Json.fuel.successor *)
Theorem successor
  : forall (f : Nat.Fast) (l : List Utf8),
      fuel (++ f)%nat_fast l = (++ (fuel f l))%nat_fast.
Proof.
  intros f l.
  match &l with | | c l' by IH end per List.induction.
  - ipso (Identity.reflexivity _).
  - leibniz (fuel.unfolding (++ &f)%nat_fast &c &l'), (fuel.unfolding &f &c &l'), &IH in |- *.
    quod idem est.
Qed.

(* Json.fuel.concatenation *)
Theorem concatenation
  : forall (f : Nat.Fast) (p : List Utf8) (r : List Utf8),
      fuel f (p ++ r) = fuel (fuel f p) r.
Proof.
  intros f p r.
  match &p with | | c p' by IH end per List.induction.
  - ipso (Identity.reflexivity _).
  - lemma step
      : fuel &f ((&c :: &p') ++ &r)
        = (++ (++ (fuel &f (&p' ++ &r))))%nat_fast.
    { ipso (Identity.reflexivity _). }
    leibniz &step, &IH, (fuel.unfolding &f &c &p') in |- *.
    leibniz (fuel.successor (++ (fuel &f &p'))%nat_fast &r) in |- *.
    leibniz (fuel.successor (fuel &f &p') &r) in |- *.
    quod idem est.
Qed.

(* One more unit of fuel is one more [read.step]. *)
(* Json.fuel.succession *)
Theorem succession
  : forall (f : Nat.Fast),
      read.iterate (++ f)%nat_fast read.exhausted = read.step (read.iterate f read.exhausted).
Proof.
  lemma commutation
    : forall (b : Nat.Fast) (R : read.Readers),
        read.iterate b (read.step R) = read.step (read.iterate b R).
  {
    intro b.
    match &b with | | b' by IH | b' by IH end per Nat.Fast.induction.
    - intro R.
      ipso (Identity.reflexivity _).
    - intro R.
      lemma facto
        : read.iterate &b' (read.iterate &b' (read.step &R))
          = read.step (read.iterate &b' (read.iterate &b' &R)).
      {
        leibniz (&IH &R), (&IH (read.iterate &b' &R)) in |- *.
        quod idem est.
      }
      ipso facto.
    - intro R.
      lemma facto
        : read.step (read.iterate &b' (read.iterate &b' (read.step &R)))
          = read.step (read.step (read.iterate &b' (read.iterate &b' &R))).
      {
        leibniz (&IH &R), (&IH (read.iterate &b' &R)) in |- *.
        quod idem est.
      }
      ipso facto.
  }
  lemma general
    : forall (f : Nat.Fast) (R : read.Readers),
        read.iterate (++ f)%nat_fast R = read.step (read.iterate f R).
  {
    intro f.
    match &f with | | f' by IH | f' by IH end per Nat.Fast.induction.
    - intro R.
      ipso (Identity.reflexivity _).
    - intro R.
      ipso (Identity.reflexivity _).
    - intro R.
      lemma facto
        : read.iterate (++ &f')%nat_fast (read.iterate (++ &f')%nat_fast &R)
          = read.step (read.step (read.iterate &f' (read.iterate &f' &R))).
      {
        euclid read.iterate (++ &f')%nat_fast (read.iterate (++ &f')%nat_fast &R)
          = read.iterate (++ &f')%nat_fast (read.step (read.iterate &f' &R))   per &IH &R
          = read.step (read.iterate &f' (read.step (read.iterate &f' &R)))
              per &IH (read.step (read.iterate &f' &R))
          = read.step (read.step (read.iterate &f' (read.iterate &f' &R)))
              per &commutation &f' (read.iterate &f' &R).
      }
      ipso facto.
  }
  intro f.
  ipso (&general &f read.exhausted).
Qed.

(* Whatever the fuel, the readers that [read.iterate] gives are one [read.step]. *)
(* Json.fuel.decomposition *)
Theorem decomposition
  : forall (g : Nat.Fast) (R : read.Readers),
      forsome (R' : read.Readers), read.iterate g R = read.step R'.
Proof.
  intro g.
  match &g with | | g' by IH | g' by IH end per Nat.Fast.induction.
  - intro R.
    exists &R.
    ipso (Identity.reflexivity _).
  - intro R.
    ipso (&IH (read.iterate &g' &R)).
  - intro R.
    exists (read.iterate &g' (read.iterate &g' &R)).
    ipso (Identity.reflexivity _).
Qed.

End fuel. (* Json.fuel *)

(* A reader that does not refuse hands back a suffix of what it was given,
 * [forsome (p : List Utf8), l = p ++ r]; the laws named [consumption] say
 * so for each reader.
 *)
Module reading. (* Json.reading *)

Module whitespace. (* Json.reading.whitespace *)

(* Json.reading.whitespace.consumption *)
Theorem consumption
  : forall (l : List Utf8), forsome (p : List Utf8), l = p ++ List.drop.while test.whitespace l.
Proof.
  intro l.
  ipso (List.dropping.while.suffix test.whitespace l).
Qed.

End whitespace. (* Json.reading.whitespace *)

Module literal. (* Json.reading.literal *)

(* Json.reading.literal.consumption *)
Theorem consumption
  : forall (w : List Utf8) (l : List Utf8) (r : List Utf8),
      read.literal w l = Result.Ok r -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intro w.
  match &w with | | x w' by IH end per List.induction.
  - intros l r e.
    simpl in &e.
    exists [].
    simpl in |- *.
    ipso (Result.ok.injectivity &e).
  - intros l r e.
    match &l with | | c l' end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      match (Utf8.equal_to &c &x) with | | end.
      * match (&IH &l' &r &e) with | introduction p e' end.
        exists (&c :: &p).
        simpl in |- *.
        leibniz <- &e' in |- *.
        quod idem est.
      * ex &e quodlibet.
Qed.

(* Json.reading.literal.inexhaustibility *)
Theorem inexhaustibility
  : forall (w : List Utf8) (l : List Utf8) (r : List Utf8),
      ~ (read.literal w l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intro w.
  match &w with | | x w' by IH end per List.induction.
  - intros l r e.
    simpl in &e.
    ex &e quodlibet.
  - intros l r e.
    match &l with | | c l' end.
    + simpl in &e.
      ex (refusal.reason &e) quodlibet.
    + simpl in &e.
      match (Utf8.equal_to &c &x) with | | end.
      * ipso (&IH &l' &r &e).
      * ex (refusal.reason &e) quodlibet.
Qed.

End literal. (* Json.reading.literal *)

Module digits. (* Json.reading.digits *)

(* [read.digits] reads back the digits [Utf8.String.convert.from.dec] writes,
 * when no digit follows them.
 *)
(* Json.reading.digits.inversion *)
Theorem inversion
  : forall (d : Literal.DEC.Unsigned) (l : List Utf8),
      read.digits l = (Literal.DEC.Unsigned.End, l)%prod ->
      read.digits (Utf8.String.convert.into.list (Utf8.String.convert.from.dec d) ++ l) = (d, l)%prod.
Proof.
  intros d l h.
  match &d with
  | | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
    | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  end per Literal.DEC.Unsigned.induction.
  - simpl in |- *.
    ipso &h.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
Qed.

(* Json.reading.digits.consumption *)
Theorem consumption
  : forall (l : List Utf8), forsome (p : List Utf8), l = p ++ Product.second (read.digits l).
Proof.
  intro l.
  match &l with | | c l' by IH end per List.induction.
  - exists [].
    simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match (Utf8.convert.into.dec &c) with | | digit end.
    + exists [].
      simpl in |- *.
      quod idem est.
    + match (read.digits &l') with | d r end.
      simpl in &IH |- *.
      match &IH with | introduction p e end.
      exists (&c :: &p).
      simpl in |- *.
      leibniz <- &e in |- *.
      quod idem est.
Qed.

(* A reader that refuses no digits by a [z] that is no value and keeps what
 * follows them otherwise hands back a suffix.
 *)
Module nonempty. (* Json.reading.digits.nonempty *)

(* Json.reading.digits.nonempty.consumption *)
Lemma consumption
  : forall {A : Type} {B : Type} (F : Literal.DEC.Unsigned -> A)
      (z : Result (A * List Utf8) B) (m : List Utf8) (y : A) (r : List Utf8),
      (forall (q : A * List Utf8), ~ (z = Result.Ok q)) ->
      match read.digits m with
      | Product.introduction Literal.DEC.Unsigned.End _ => z
      | Product.introduction x l'' => Result.Ok (F x, l'')%prod
      end = Result.Ok (y, r)%prod ->
      forsome (p : List Utf8), m = p ++ r.
Proof.
  intros A B F z m y r nz e.
  let proof d := reading.digits.consumption &m.
  match (read.digits &m) with | d' r' end.
  simpl in &d.
  match &d' with | | t | t | t | t | t | t | t | t | t | t end.
  - ex (&nz (&y, &r)%prod &e) quodlibet.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
Qed.

(* The refusal of a reader that finds no digit at the front of [m] is no
 * value.
 *)
(* Json.reading.digits.nonempty.refusal *)
Lemma refusal
  : forall {A : Type} (m : List Utf8) (q : A * List Utf8),
      ~ (match m with
        | []      => Result.Error (Error.UnexpectedEnd, [])%prod
        | d :: l' => Result.Error (Error.UnexpectedCharacter, d :: l')%prod
        end = Result.Ok q).
Proof.
  intros A m q e.
  match &m with | | d l' end.
  - ex &e quodlibet.
  - ex &e quodlibet.
Qed.

(* A reader that refuses no digits where the digit should be never refuses
 * for want of fuel.
 *)
(* Json.reading.digits.nonempty.inexhaustibility *)
Lemma inexhaustibility
  : forall {A : Type} (F : Literal.DEC.Unsigned -> A) (m : List Utf8) (r : List Utf8),
      ~ (match read.digits m with
        | Product.introduction Literal.DEC.Unsigned.End _ =>
            match m with
            | []      => Result.Error (Error.UnexpectedEnd, [])%prod
            | d :: l' => Result.Error (Error.UnexpectedCharacter, d :: l')%prod
            end
        | Product.introduction x l'' => Result.Ok (F x, l'')%prod
        end = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros A F m r e.
  match (read.digits &m) with | d' r' end.
  match &d' with | | t | t | t | t | t | t | t | t | t | t end; try? ex &e quodlibet.
  match &m with | | d l' end.
  - ex (refusal.reason &e) quodlibet.
  - ex (refusal.reason &e) quodlibet.
Qed.

End nonempty. (* Json.reading.digits.nonempty *)

End digits. (* Json.reading.digits *)

Module integer. (* Json.reading.integer *)

(* [read.integer] reads back the digits of a [Nat.Fast], when no digit follows
 * them: they open with a digit from 1, so they are not taken for a [0].
 *)
(* Json.reading.integer.inversion *)
Theorem inversion
  : forall (p : Nat.Fast) (l : List Utf8),
      read.digits l = (Literal.DEC.Unsigned.End, l)%prod ->
      read.integer (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p)) ++ l)
      = Result.Ok (Nat.Fast.convert.into.dec p, l)%prod.
Proof.
  intros p l h.
  let proof positive := Nat.Fast.dec.leading.positivity &p.
  let proof digits := reading.digits.inversion (Nat.Fast.convert.into.dec &p) &l &h.
  simpl read.integer in |- *.
  leibniz &digits in |- *.
  match (Nat.Fast.convert.into.dec &p) with | | d | d | d | d | d | d | d | d | d | d end.
  - ex &positive quodlibet.
  - ex &positive quodlibet.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
Qed.

(* Json.reading.integer.consumption *)
Theorem consumption
  : forall (l : List Utf8) (i : Literal.DEC.Unsigned) (r : List Utf8),
      read.integer l = Result.Ok (i, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l i r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex &e quodlibet.
  - simpl read.integer in &e.
    match (Utf8.test.code.unit &c 0x30%byte) with | | end.
    + match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
      exists (&c :: []).
      simpl in |- *.
      leibniz &er in |- *.
      quod idem est.
    + let proof d := reading.digits.consumption (&c :: &l').
      match (read.digits (&c :: &l')) with | d' r' end.
      simpl in &d.
      match &d' with | | t | t | t | t | t | t | t | t | t | t end.
      * ex &e quodlibet.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
Qed.

(* Json.reading.integer.inexhaustibility *)
Theorem inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read.integer l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex (refusal.reason &e) quodlibet.
  - simpl read.integer in &e.
    match (Utf8.test.code.unit &c 0x30%byte) with | | end.
    + ex &e quodlibet.
    + match (read.digits (&c :: &l')) with | d' r' end.
      match &d' with | | t | t | t | t | t | t | t | t | t | t end.
      * ex (refusal.reason &e) quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
Qed.

End integer. (* Json.reading.integer *)

Module fraction. (* Json.reading.fraction *)

(* Json.reading.fraction.consumption *)
Theorem consumption
  : forall (l : List Utf8) (f : Option Literal.DEC.Unsigned) (r : List Utf8),
      read.fraction l = Result.Ok (f, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l f r e.
  match &l with | | c l' end.
  - simpl in &e.
    match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    exists [].
    leibniz <- &er in |- *.
    simpl in |- *.
    quod idem est.
  - simpl read.fraction in &e.
    match (Utf8.test.code.unit &c 0x2e%byte) with | | end.
    + match
        (reading.digits.nonempty.consumption Some _ &l' _ _
          (reading.digits.nonempty.refusal &l') &e)
      with
      | introduction p ep
      end.
      exists (&c :: &p).
      simpl in |- *.
      leibniz <- &ep in |- *.
      quod idem est.
    + match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
      exists [].
      leibniz <- &er in |- *.
      simpl in |- *.
      quod idem est.
Qed.

(* Json.reading.fraction.inexhaustibility *)
Theorem inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read.fraction l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex &e quodlibet.
  - simpl read.fraction in &e.
    match (Utf8.test.code.unit &c 0x2e%byte) with | | end.
    + match (read.digits &l') with | d' r' end.
      match &d' with | | t | t | t | t | t | t | t | t | t | t end.
      * match &l' with | | d l'' end.
        -- ex (refusal.reason &e) quodlibet.
        -- ex (refusal.reason &e) quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + ex &e quodlibet.
Qed.

End fraction. (* Json.reading.fraction *)

Module exponent. (* Json.reading.exponent *)

(* An exponent [e] and the digits of a [Nat.Fast] is read as that [Nat.Fast]. *)
(* Json.reading.exponent.positive *)
Lemma positive
  : forall (q : Nat.Fast) (l : List Utf8),
      read.digits l = (Literal.DEC.Unsigned.End, l)%prod ->
      read.exponent
        (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec q))%utf8 ++ l)
      = Result.Ok (Bin.Signed.Positive q, l)%prod.
Proof.
  intros q l hd.
  let proof digits := reading.digits.inversion (Nat.Fast.convert.into.dec &q) &l &hd.
  let proof value := Nat0.Fast.dec.section (Nat0.Fast.Positive &q).
  simpl in &value.
  let proof positive := Nat.Fast.dec.leading.positivity &q.
  lemma unfolded
    : read.exponent
        (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8 ++ &l)
      = match read.digits (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)) ++ &l) with
        | Product.introduction Literal.DEC.Unsigned.End _ =>
            match Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)) ++ &l with
            | []      => Result.Error (Error.UnexpectedEnd, [])%prod
            | d :: l' => Result.Error (Error.UnexpectedCharacter, d :: l')%prod
            end
        | Product.introduction y l' =>
            Result.Ok (Bin.Signed.convert.from.nat0.fast (Nat0.Fast.convert.from.dec 0%nat0_fast y), l')%prod
        end.
  {
    match (Nat.Fast.convert.into.dec &q) with | | d | d | d | d | d | d | d | d | d | d end;
      try ex &positive quodlibet, ipso (Identity.reflexivity _).
  }
  leibniz &unfolded, &digits in |- *.
  match (Nat.Fast.convert.into.dec &q) with | | d | d | d | d | d | d | d | d | d | d end.
  - ex &positive quodlibet.
  - ex &positive quodlibet.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
Qed.

(* An exponent [e-] and the digits of a [Nat.Fast] is read as its negation. *)
(* Json.reading.exponent.negative *)
Lemma negative
  : forall (q : Nat.Fast) (l : List Utf8),
      read.digits l = (Literal.DEC.Unsigned.End, l)%prod ->
      read.exponent
        (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec q)))%utf8 ++ l)
      = Result.Ok (Bin.Signed.Negative q, l)%prod.
Proof.
  intros q l hd.
  let proof digits := reading.digits.inversion (Nat.Fast.convert.into.dec &q) &l &hd.
  let proof value := Nat0.Fast.dec.section (Nat0.Fast.Positive &q).
  simpl in &value.
  let proof positive := Nat.Fast.dec.leading.positivity &q.
  lemma unfolded
    : read.exponent
        (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8 ++ &l)
      = match read.digits (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)) ++ &l) with
        | Product.introduction Literal.DEC.Unsigned.End _ =>
            match Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)) ++ &l with
            | []      => Result.Error (Error.UnexpectedEnd, [])%prod
            | d :: l' => Result.Error (Error.UnexpectedCharacter, d :: l')%prod
            end
        | Product.introduction y l' =>
            Result.Ok (Bin.Signed.negate (Bin.Signed.convert.from.nat0.fast (Nat0.Fast.convert.from.dec 0%nat0_fast y)), l')%prod
        end.
  {
    ipso (Identity.reflexivity _).
  }
  leibniz &unfolded, &digits in |- *.
  match (Nat.Fast.convert.into.dec &q) with | | d | d | d | d | d | d | d | d | d | d end.
  - ex &positive quodlibet.
  - ex &positive quodlibet.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
Qed.

(* Json.reading.exponent.consumption *)
Lemma consumption
  : forall (l : List Utf8) (x : Bin.Signed) (r : List Utf8),
      read.exponent l = Result.Ok (x, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l x r e.
  match &l with | | c l' end.
  - simpl in &e.
    match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    exists [].
    leibniz <- &er in |- *.
    simpl in |- *.
    quod idem est.
  - simpl read.exponent in &e.
    match ((Utf8.test.code.unit &c 0x65%byte || Utf8.test.code.unit &c 0x45%byte)%bool) with | | end.
    + match &l' with | | s l'' end.
      * simpl in &e.
        ex &e quodlibet.
      * match (Utf8.test.code.unit &s 0x2d%byte) with | | end.
        -- match
            (reading.digits.nonempty.consumption _ _ &l'' _ _
              (reading.digits.nonempty.refusal &l'') &e)
          with
          | introduction p ep
          end.
          exists (&c :: &s :: &p).
          simpl in |- *.
          leibniz <- &ep in |- *.
          quod idem est.
        -- match (Utf8.test.code.unit &s 0x2b%byte) with | | end.
          ++ match
              (reading.digits.nonempty.consumption _ _ &l'' _ _
                (reading.digits.nonempty.refusal &l'') &e)
            with
            | introduction p ep
            end.
            exists (&c :: &s :: &p).
            simpl in |- *.
            leibniz <- &ep in |- *.
            quod idem est.
          ++ match
              (reading.digits.nonempty.consumption _ _ (&s :: &l'') _ _
                (reading.digits.nonempty.refusal (&s :: &l'')) &e)
            with
            | introduction p ep
            end.
            exists (&c :: &p).
            simpl in |- *.
            leibniz <- &ep in |- *.
            quod idem est.
    + match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
      exists [].
      leibniz <- &er in |- *.
      simpl in |- *.
      quod idem est.
Qed.

(* Json.reading.exponent.inexhaustibility *)
Lemma inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read.exponent l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex &e quodlibet.
  - simpl read.exponent in &e.
    match ((Utf8.test.code.unit &c 0x65%byte || Utf8.test.code.unit &c 0x45%byte)%bool) with | | end.
    + match &l' with | | s l'' end.
      * simpl in &e.
        ex (refusal.reason &e) quodlibet.
      * match (Utf8.test.code.unit &s 0x2d%byte) with | | end.
        -- ipso (reading.digits.nonempty.inexhaustibility _ &l'' &r &e).
        -- match (Utf8.test.code.unit &s 0x2b%byte) with | | end.
          ++ ipso (reading.digits.nonempty.inexhaustibility _ &l'' &r &e).
          ++ ipso (reading.digits.nonempty.inexhaustibility _ (&s :: &l'') &r &e).
    + ex &e quodlibet.
Qed.

End exponent. (* Json.reading.exponent *)

Module number. (* Json.reading.number *)

(* Json.reading.number.unsigned *)
Lemma unsigned
  : forall (p : Nat.Fast) (r : List Utf8) (x : Bin.Signed) (l : List Utf8),
      read.digits r = (Literal.DEC.Unsigned.End, r)%prod ->
      read.fraction r = Result.Ok (None, r)%prod ->
      read.exponent r = Result.Ok (x, l)%prod ->
      read.number.unsigned (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p)) ++ r)
      = Result.Ok ((Nat0.Fast.Positive p, x), l)%prod.
Proof.
  intros p r x l hd hf he.
  let proof hi := reading.integer.inversion &p &r &hd.
  let proof value := Nat0.Fast.dec.section (Nat0.Fast.Positive &p).
  simpl in &value.
  simpl read.number.unsigned in |- *.
  leibniz &hi in |- *.
  simpl in |- *.
  leibniz &hf in |- *.
  simpl in |- *.
  leibniz &he in |- *.
  simpl in |- *.
  leibniz &value in |- *.
  quod idem est.
Qed.

(* A text that opens with a digit is read with no sign. *)
(* Json.reading.number.positivity *)
Lemma positivity
  : forall (p : Nat.Fast) (r : List Utf8),
      read.number (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p)) ++ r)
      = Result.map (Product.map.first (Product.map.first Bin.Signed.convert.from.nat0.fast))
          (read.number.unsigned (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p)) ++ r)).
Proof.
  intros p r.
  let proof positive := Nat.Fast.dec.leading.positivity &p.
  match (Nat.Fast.convert.into.dec &p) with | | d | d | d | d | d | d | d | d | d | d end;
    try ex &positive quodlibet, ipso (Identity.reflexivity _).
Qed.

(* A [0] is read as the magnitude 0. *)
(* Json.reading.number.zero *)
Lemma zero
  : forall (r : List Utf8) (x : Bin.Signed) (l : List Utf8),
      read.fraction r = Result.Ok (None, r)%prod ->
      read.exponent r = Result.Ok (x, l)%prod ->
      read.number.unsigned (Utf8.String.convert.into.list "0"%utf8 ++ r) = Result.Ok ((0%nat0_fast, x), l)%prod.
Proof.
  intros r x l hf he.
  simpl read.number.unsigned in |- *.
  simpl in |- *.
  leibniz &hf in |- *.
  simpl in |- *.
  leibniz &he in |- *.
  simpl in |- *.
  quod idem est.
Qed.

Module significand. (* Json.reading.number.significand *)

(* A [-] and the digits of a [Nat.Fast] is read as its negation. *)
(* Json.reading.number.significand.negative *)
Lemma negative
  : forall (p : Nat.Fast) (r : List Utf8) (x : Bin.Signed) (l : List Utf8),
      read.digits r = (Literal.DEC.Unsigned.End, r)%prod ->
      read.fraction r = Result.Ok (None, r)%prod ->
      read.exponent r = Result.Ok (x, l)%prod ->
      read.number (Utf8.String.convert.into.list ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p))%utf8 ++ r)
      = Result.Ok ((Bin.Signed.Negative p, x), l)%prod.
Proof.
  intros p r x l hd hf he.
  lemma signed
    : read.number (Utf8.String.convert.into.list ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))%utf8 ++ &r)
      = Result.map
          (Product.map.first
            (Product.map.first (fun (n : Nat0.Fast) . Bin.Signed.negate (Bin.Signed.convert.from.nat0.fast n))))
          (read.number.unsigned (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p)) ++ &r)).
  {
    ipso (Identity.reflexivity _).
  }
  leibniz &signed, (reading.number.unsigned &p &r &x &l &hd &hf &he) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* The digits of a [Nat.Fast] are read as that [Nat.Fast]. *)
(* Json.reading.number.significand.positive *)
Lemma positive
  : forall (p : Nat.Fast) (r : List Utf8) (x : Bin.Signed) (l : List Utf8),
      read.digits r = (Literal.DEC.Unsigned.End, r)%prod ->
      read.fraction r = Result.Ok (None, r)%prod ->
      read.exponent r = Result.Ok (x, l)%prod ->
      read.number (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p)) ++ r)
      = Result.Ok ((Bin.Signed.Positive p, x), l)%prod.
Proof.
  intros p r x l hd hf he.
  leibniz (reading.number.positivity &p &r), (reading.number.unsigned &p &r &x &l &hd &hf &he)
    in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* A [0] is read as the significand 0. *)
(* Json.reading.number.significand.zero *)
Lemma zero
  : forall (r : List Utf8) (x : Bin.Signed) (l : List Utf8),
      read.fraction r = Result.Ok (None, r)%prod ->
      read.exponent r = Result.Ok (x, l)%prod ->
      read.number (Utf8.String.convert.into.list "0"%utf8 ++ r) = Result.Ok ((Bin.Signed.Zero, x), l)%prod.
Proof.
  intros r x l hf he.
  lemma signed
    : read.number (Utf8.String.convert.into.list "0"%utf8 ++ &r)
      = Result.map (Product.map.first (Product.map.first Bin.Signed.convert.from.nat0.fast))
          (read.number.unsigned (Utf8.String.convert.into.list "0"%utf8 ++ &r)).
  {
    ipso (Identity.reflexivity _).
  }
  leibniz &signed, (reading.number.zero &r &x &l &hf &he) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

End significand. (* Json.reading.number.significand *)

(* The text of [concat s t] followed by [l] is that of [s] followed by that of
 * [t] and [l].
 *)
(* Json.reading.number.composition *)
Lemma composition
  : forall (s : Utf8.String) (t : Utf8.String) (l : List Utf8),
      Utf8.String.convert.into.list (s ++ t)%utf8 ++ l = Utf8.String.convert.into.list s ++ (Utf8.String.convert.into.list t ++ l).
Proof.
  intros s t l.
  ipso (List.concatenation.associativity (Utf8.String.convert.into.list &s) (Utf8.String.convert.into.list &t) &l).
Qed.

(* Json.reading.number.inversion *)
Theorem inversion
  : forall (m : Bin.Signed) (x : Bin.Signed) (l : List Utf8),
      read.digits l = (Literal.DEC.Unsigned.End, l)%prod ->
      read.fraction l = Result.Ok (None, l)%prod ->
      read.exponent l = Result.Ok (Bin.Signed.Zero, l)%prod ->
      read.number (Utf8.String.convert.into.list (generator.utf8.string (Json.Number m x)) ++ l)
      = Result.Ok ((m, x), l)%prod.
Proof.
  intros m x l hd hf he.
  match &x with | q | | q end.
  - let proof hdq
      : read.digits
          (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8 ++ &l)
        = (Literal.DEC.Unsigned.End,
            Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
              ++ &l)%prod
      := Identity.reflexivity _.
    let proof hfq
      : read.fraction
          (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8 ++ &l)
        = Result.Ok
            (None,
              Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
                ++ &l)%prod
      := Identity.reflexivity _.
    let proof heq := reading.exponent.negative &q &l &hd.
    match &m with | p | | p end.
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Negative &p) (Bin.Signed.Negative &q)))
            ++ &l
          = Utf8.String.convert.into.list ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))%utf8
            ++ (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
                ++ &l).
      {
        ipso
          (reading.number.composition
            ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))%utf8
            ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
            &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.negative &p _ (Bin.Signed.Negative &q) &l &hdq &hfq &heq).
    + lemma text
        : Utf8.String.convert.into.list (generator.utf8.string (Json.Number Bin.Signed.Zero (Bin.Signed.Negative &q))) ++ &l
          = Utf8.String.convert.into.list "0"%utf8
            ++ (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
                ++ &l).
      {
        ipso
          (reading.number.composition
            "0"%utf8 ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8 &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.zero _ (Bin.Signed.Negative &q) &l &hfq &heq).
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Positive &p) (Bin.Signed.Negative &q)))
            ++ &l
          = Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
            ++ (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
                ++ &l).
      {
        ipso
          (reading.number.composition
            (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
            ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
            &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.positive &p _ (Bin.Signed.Negative &q) &l &hdq &hfq &heq).
  - match &m with | p | | p end.
    + lemma text
        : Utf8.String.convert.into.list (generator.utf8.string (Json.Number (Bin.Signed.Negative &p) Bin.Signed.Zero)) ++ &l
          = Utf8.String.convert.into.list ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))%utf8 ++ &l.
      {
        ipso (Identity.reflexivity _).
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.negative &p &l Bin.Signed.Zero &l &hd &hf &he).
    + lemma text
        : Utf8.String.convert.into.list (generator.utf8.string (Json.Number Bin.Signed.Zero Bin.Signed.Zero)) ++ &l
          = Utf8.String.convert.into.list "0"%utf8 ++ &l.
      {
        ipso (Identity.reflexivity _).
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.zero &l Bin.Signed.Zero &l &hf &he).
    + lemma text
        : Utf8.String.convert.into.list (generator.utf8.string (Json.Number (Bin.Signed.Positive &p) Bin.Signed.Zero)) ++ &l
          = Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p)) ++ &l.
      {
        ipso (Identity.reflexivity _).
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.positive &p &l Bin.Signed.Zero &l &hd &hf &he).
  - let proof hdq
      : read.digits
          (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8 ++ &l)
        = (Literal.DEC.Unsigned.End,
            Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8 ++ &l)%prod
      := Identity.reflexivity _.
    let proof hfq
      : read.fraction
          (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8 ++ &l)
        = Result.Ok
            (None,
              Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8 ++ &l)%prod
      := Identity.reflexivity _.
    let proof heq := reading.exponent.positive &q &l &hd.
    match &m with | p | | p end.
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Negative &p) (Bin.Signed.Positive &q)))
            ++ &l
          = Utf8.String.convert.into.list ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))%utf8
            ++ (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8 ++ &l).
      {
        ipso
          (reading.number.composition
            ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))%utf8
            ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8
            &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.negative &p _ (Bin.Signed.Positive &q) &l &hdq &hfq &heq).
    + lemma text
        : Utf8.String.convert.into.list (generator.utf8.string (Json.Number Bin.Signed.Zero (Bin.Signed.Positive &q))) ++ &l
          = Utf8.String.convert.into.list "0"%utf8
            ++ (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8 ++ &l).
      {
        ipso
          (reading.number.composition
            "0"%utf8 ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8 &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.zero _ (Bin.Signed.Positive &q) &l &hfq &heq).
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Positive &p) (Bin.Signed.Positive &q)))
            ++ &l
          = Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
            ++ (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8 ++ &l).
      {
        ipso
          (reading.number.composition
            (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
            ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8
            &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.positive &p _ (Bin.Signed.Positive &q) &l &hdq &hfq &heq).
Qed.

Module unsigned. (* Json.reading.number.unsigned *)

(* Json.reading.number.unsigned.consumption *)
Lemma consumption
  : forall (l : List Utf8) (n : Nat0.Fast * Bin.Signed) (r : List Utf8),
      read.number.unsigned l = Result.Ok (n, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l n r e.
  simpl read.number.unsigned in &e.
  match (read.integer &l) with | q1 | e1 end |- E1.
  - match &q1 with | i l1 end.
    match (read.fraction &l1) with | q2 | e2 end |- E2.
    + match &q2 with | f l2 end.
      match (read.exponent &l2) with | q3 | e3 end |- E3.
      * match &q3 with | x l3 end.
        lemma er : &l3 = &r.
        {
          match &f with | | f' end.
          - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
            ipso &er.
          - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
            ipso &er.
        }
        leibniz <- &er in |- *.
        ipso
          (List.concatenation.suffix.transitivity &l &l1 &l3
            (reading.integer.consumption &l &i &l1 &E1)
            (List.concatenation.suffix.transitivity &l1 &l2 &l3
              (reading.fraction.consumption &l1 &f &l2 &E2)
              (reading.exponent.consumption &l2 &x &l3 &E3))).
      * ex &e quodlibet.
    + ex &e quodlibet.
  - ex &e quodlibet.
Qed.

(* Json.reading.number.unsigned.inexhaustibility *)
Lemma inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read.number.unsigned l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  simpl read.number.unsigned in &e.
  match (read.integer &l) with | q1 | e1 end |- E1.
  - match &q1 with | i l1 end.
    match (read.fraction &l1) with | q2 | e2 end |- E2.
    + match &q2 with | f l2 end.
      match (read.exponent &l2) with | q3 | e3 end |- E3.
      * match &q3 with | x l3 end.
        match &f with | | f' end.
        -- ex &e quodlibet.
        -- ex &e quodlibet.
      * leibniz (Result.error.injectivity &e) in &E3.
        ipso (reading.exponent.inexhaustibility &l2 &r &E3).
    + leibniz (Result.error.injectivity &e) in &E2.
      ipso (reading.fraction.inexhaustibility &l1 &r &E2).
  - leibniz (Result.error.injectivity &e) in &E1.
    ipso (reading.integer.inexhaustibility &l &r &E1).
Qed.

End unsigned. (* Json.reading.number.unsigned *)

(* Json.reading.number.consumption *)
Theorem consumption
  : forall (l : List Utf8) (n : Bin.Signed * Bin.Signed) (r : List Utf8),
      read.number l = Result.Ok (n, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l n r e.
  simpl read.number in &e.
  match &l with | | c l' end.
  - match (read.number.unsigned []) with | q | f end |- E.
    + match &q with | z r' end.
      simpl in &e.
      match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
      leibniz <- &er in |- *.
      ipso (reading.number.unsigned.consumption [] &z &r' &E).
    + simpl in &e.
      ex &e quodlibet.
  - match (Utf8.test.code.unit &c 0x2d%byte) with | | end.
    + match (read.number.unsigned &l') with | q | f end |- E.
      * match &q with | z r' end.
        simpl in &e.
        match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        match (reading.number.unsigned.consumption &l' &z &r' &E) with | introduction p ep end.
        exists (&c :: &p).
        simpl in |- *.
        leibniz <- &er, <- &ep in |- *.
        quod idem est.
      * simpl in &e.
        ex &e quodlibet.
    + match (read.number.unsigned (&c :: &l')) with | q | f end |- E.
      * match &q with | z r' end.
        simpl in &e.
        match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso (reading.number.unsigned.consumption (&c :: &l') &z &r' &E).
      * simpl in &e.
        ex &e quodlibet.
Qed.

(* Json.reading.number.inexhaustibility *)
Theorem inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read.number l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  simpl read.number in &e.
  match &l with | | c l' end.
  - match (read.number.unsigned []) with | q | f end |- E.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      leibniz (Result.error.injectivity &e) in &E.
      ipso (reading.number.unsigned.inexhaustibility [] &r &E).
  - match (Utf8.test.code.unit &c 0x2d%byte) with | | end.
    + match (read.number.unsigned &l') with | q | f end |- E.
      * simpl in &e.
        ex &e quodlibet.
      * simpl in &e.
        leibniz (Result.error.injectivity &e) in &E.
        ipso (reading.number.unsigned.inexhaustibility &l' &r &E).
    + match (read.number.unsigned (&c :: &l')) with | q | f end |- E.
      * simpl in &e.
        ex &e quodlibet.
      * simpl in &e.
        leibniz (Result.error.injectivity &e) in &E.
        ipso (reading.number.unsigned.inexhaustibility (&c :: &l') &r &E).
Qed.

End number. (* Json.reading.number *)

Module character. (* Json.reading.character *)

(* [read.characters] reads back one character as [escape] writes it. A
 * character of one byte is split into its 128 values, every one of which
 * both sides compute; a longer one is written as it is.
 *)
(* Json.reading.character.inversion *)
Theorem inversion
  : forall (c : Utf8) (l : List Utf8),
      read.characters (Utf8.String.convert.into.list (escape c) ++ l)
      = Result.map (Product.map.first (fun (s : List Utf8) . c :: s)) (read.characters l).
Proof.
  intros c l.
  match &c with | x p | x y p | x y z p | x y z w p end; try? ipso (Identity.reflexivity _).
  match &x with | b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | | end.
  - match &p with end.
    match &b6 with | | end; match &b5 with | | end; match &b4 with | | end;
      match &b3 with | | end; match &b2 with | | end; match &b1 with | | end;
      match &b0 with | | end; ipso (Identity.reflexivity _).
  - simpl in &p.
    ex &p quodlibet.
Qed.

End character. (* Json.reading.character *)

Module characters. (* Json.reading.characters *)

(* [read.characters] reads back the characters [quote] writes, up to the
 * closing quotation mark.
 *)
(* Json.reading.characters.inversion *)
Theorem inversion
  : forall (cs : List Utf8) (l : List Utf8),
      read.characters
        (Utf8.String.convert.into.list
          (List.fold.right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
            Utf8.String.empty cs)
          ++ (Utf8.String.convert.into.list """"%utf8 ++ l))
      = Result.Ok (cs, l)%prod.
Proof.
  intros cs l.
  match &cs with | | c cs' by IH end per List.induction.
  - ipso (Identity.reflexivity _).
  - lemma step
      : read.characters
          (Utf8.String.convert.into.list
            (List.fold.right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
              Utf8.String.empty (&c :: &cs'))
            ++ (Utf8.String.convert.into.list """"%utf8 ++ &l))
        = read.characters
            (Utf8.String.convert.into.list (escape &c)
              ++ (Utf8.String.convert.into.list
                    (List.fold.right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
                      Utf8.String.empty &cs')
                  ++ (Utf8.String.convert.into.list """"%utf8 ++ &l))).
    {
      leibniz
        <- (reading.number.composition
              (escape &c)
              (List.fold.right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
                Utf8.String.empty &cs')
              (Utf8.String.convert.into.list """"%utf8 ++ &l))
        in |- *.
      ipso (Identity.reflexivity _).
    }
    leibniz
      &step,
      (reading.character.inversion
        &c
        (Utf8.String.convert.into.list
          (List.fold.right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
            Utf8.String.empty &cs')
          ++ (Utf8.String.convert.into.list """"%utf8 ++ &l))),
      &IH
      in |- *.
    simpl in |- *.
    quod idem est.
Qed.

Module consumption. (* Json.reading.characters.consumption *)

(* Json.reading.characters.consumption.prepending *)
Lemma prepending
  : forall (c : Utf8) (m : List Utf8) (cs : List Utf8) (r : List Utf8),
      (forall (cs' : List Utf8) (r' : List Utf8),
        read.characters m = Result.Ok (cs', r')%prod ->
        forsome (p : List Utf8), m = p ++ r') ->
      Result.map (Product.map.first (fun (s : List Utf8) . c :: s)) (read.characters m)
      = Result.Ok (cs, r)%prod ->
      forsome (p : List Utf8), m = p ++ r.
Proof.
  intros c m cs r h e.
  match (read.characters &m) with | q | f end |- E.
  - match &q with | cs' r' end.
    simpl in &e.
    match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso (&h &cs' &r' (Identity.reflexivity _)).
  - simpl in &e.
    ex &e quodlibet.
Qed.

(* Json.reading.characters.consumption.decoding *)
Lemma decoding
  : forall (o : Option Utf8) (w : Error * List Utf8) (m : List Utf8) (cs : List Utf8)
      (r : List Utf8),
      (forall (cs' : List Utf8) (r' : List Utf8),
        read.characters m = Result.Ok (cs', r')%prod ->
        forsome (p : List Utf8), m = p ++ r') ->
      match o with
      | None   => Result.Error w
      | Some c =>
          Result.map (Product.map.first (fun (s : List Utf8) . c :: s)) (read.characters m)
      end = Result.Ok (cs, r)%prod ->
      forsome (p : List Utf8), m = p ++ r.
Proof.
  intros o w m cs r h e.
  match &o with | | c end.
  - ex &e quodlibet.
  - ipso (reading.characters.consumption.prepending &c &m &cs &r &h &e).
Qed.

(* Each way [read.characters] goes on reads on a suffix of [l0], so what it
 * hands back is a suffix of [c0 :: l0] once it is one of that suffix.
 *)
(* Json.reading.characters.consumption.step *)
Lemma step
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        forall (cs : List Utf8) (r : List Utf8),
          read.characters s = Result.Ok (cs, r)%prod ->
          forsome (p : List Utf8), s = p ++ r) ->
      forall (cs : List Utf8) (r : List Utf8),
        read.characters (c0 :: l0) = Result.Ok (cs, r)%prod ->
        forsome (p : List Utf8), c0 :: l0 = p ++ r.
Proof.
  intros c0 l0 IH cs r e.
  simpl in &e.
  match (Utf8.test.code.unit &c0 0x22%byte) with | | end.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    exists (&c0 :: []).
    simpl in |- *.
    leibniz &er in |- *.
    quod idem est.
  - match (Utf8.test.code.unit &c0 0x5c%byte) with | | end.
    + match &l0 with | | x l1 end.
      * ex &e quodlibet.
      * match (unescape &x) with | | c' end.
        -- match (Utf8.test.code.unit &x 0x75%byte) with | | end.
          ++ match &l1 with | | h3 l2 end.
              { ex &e quodlibet. }
              match &l2 with | | h2 l3 end.
              { ex &e quodlibet. }
              match &l3 with | | h1 l4 end.
              { ex &e quodlibet. }
              match &l4 with | | h0 l5 end.
              { ex &e quodlibet. }
              match (unescape.code.unit &h3 &h2 &h1 &h0) with | | high end.
              { ex &e quodlibet. }
              match ((Nat0.Fast.less_than_or_equal_to 1101100000000000%nat0_fast &high
                      && Nat0.Fast.less_than_or_equal_to &high 1101101111111111%nat0_fast)%bool)
              with | | end.
              ** match &l5 with | | b l6 end.
                { ex &e quodlibet. }
                match &l6 with | | u l7 end.
                { ex &e quodlibet. }
                match &l7 with | | k3 l8 end.
                { ex &e quodlibet. }
                match &l8 with | | k2 l9 end.
                { ex &e quodlibet. }
                match &l9 with | | k1 l10 end.
                { ex &e quodlibet. }
                match &l10 with | | k0 l11 end.
                { ex &e quodlibet. }
                match ((Utf8.test.code.unit &b 0x5c%byte && Utf8.test.code.unit &u 0x75%byte)%bool) with | | end.
                { match (unescape.code.unit &k3 &k2 &k1 &k0) with | | low end.
                  { ex &e quodlibet. }
                  match
                    ((Nat0.Fast.less_than_or_equal_to 1101110000000000%nat0_fast &low
                      && Nat0.Fast.less_than_or_equal_to &low 1101111111111111%nat0_fast)%bool)
                  with | | end.
                  { match
                      (reading.characters.consumption.decoding _ _ &l11 &cs &r
                        (fun (cs' : List Utf8) (r' : List Utf8) .
                          &IH &l11
                            (Exists.introduction
                              (&x :: &h3 :: &h2 :: &h1 :: &h0 :: &b :: &u
                                :: &k3 :: &k2 :: &k1 :: &k0 :: [])
                              (Identity.reflexivity _))
                            cs' r')
                        &e)
                    with | introduction p ep end.
                    exists
                      (&c0 :: &x :: &h3 :: &h2 :: &h1 :: &h0 :: &b :: &u
                        :: &k3 :: &k2 :: &k1 :: &k0 :: &p).
                    simpl in |- *.
                    leibniz <- &ep in |- *.
                    quod idem est. }
                  ex &e quodlibet. }
                ex &e quodlibet.
              ** match
                  (reading.characters.consumption.decoding _ _ &l5 &cs &r
                    (fun (cs' : List Utf8) (r' : List Utf8) .
                      &IH &l5
                        (Exists.introduction (&x :: &h3 :: &h2 :: &h1 :: &h0 :: [])
                          (Identity.reflexivity _))
                        cs' r')
                    &e)
                with | introduction p ep end.
                exists (&c0 :: &x :: &h3 :: &h2 :: &h1 :: &h0 :: &p).
                simpl in |- *.
                leibniz <- &ep in |- *.
                quod idem est.
          ++ ex &e quodlibet.
        -- match
            (reading.characters.consumption.prepending &c' &l1 &cs &r
              (fun (cs' : List Utf8) (r' : List Utf8) .
                &IH &l1 (Exists.introduction (&x :: []) (Identity.reflexivity _)) cs' r')
              &e)
          with | introduction p ep end.
          exists (&c0 :: &x :: &p).
          simpl in |- *.
          leibniz <- &ep in |- *.
          quod idem est.
    + match (Utf8.test.c0.control &c0) with | | end.
      * ex &e quodlibet.
      * match
          (reading.characters.consumption.prepending &c0 &l0 &cs &r
            (fun (cs' : List Utf8) (r' : List Utf8) .
              &IH &l0 (Exists.introduction [] (Identity.reflexivity _)) cs' r')
            &e)
        with | introduction p ep end.
        exists (&c0 :: &p).
        simpl in |- *.
        leibniz <- &ep in |- *.
        quod idem est.
Qed.

End consumption. (* Json.reading.characters.consumption *)

(* [read.characters] goes on past more than one character at a time, so the
 * induction runs over every suffix of [l] at once.
 *)
(* Json.reading.characters.consumption *)
Theorem consumption
  : forall (l : List Utf8) (cs : List Utf8) (r : List Utf8),
      read.characters l = Result.Ok (cs, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  lemma all
    : forall (l : List Utf8) (s : List Utf8), (forsome (q : List Utf8), l = q ++ s) ->
        forall (cs : List Utf8) (r : List Utf8),
          read.characters s = Result.Ok (cs, r)%prod -> forsome (p : List Utf8), s = p ++ r.
  {
    intro l.
    match &l with | | c0 l0 by IH end per List.induction.
    - intros s h cs r e.
      match &h with | introduction q eq end.
      match &q with | | x q' end.
      + simpl in &eq.
        leibniz <- &eq in &e.
        simpl in &e.
        ex &e quodlibet.
      + simpl in &eq.
        ex &eq quodlibet.
    - intros s h cs r e.
      match &h with | introduction q eq end.
      match &q with | | x q' end.
      + simpl in &eq.
        leibniz <- &eq in &e |- *.
        ipso (reading.characters.consumption.step &c0 &l0 &IH &cs &r &e).
      + simpl in &eq.
        match (List.cons.injectivity &eq) with | _ et end.
        ipso (&IH &s (Exists.introduction &q' &et) &cs &r &e).
  }
  intros l cs r e.
  ipso (&all &l &l (Exists.introduction [] (Identity.reflexivity _)) &cs &r &e).
Qed.

Module inexhaustibility. (* Json.reading.characters.inexhaustibility *)

(* Json.reading.characters.inexhaustibility.prepending *)
Lemma prepending
  : forall (c : Utf8) (m : List Utf8) (r : List Utf8),
      (forall (r' : List Utf8),
        ~ (read.characters m = Result.Error (Error.OutOfFuel, r')%prod)) ->
      ~ (Result.map (Product.map.first (fun (s : List Utf8) . c :: s)) (read.characters m)
        = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros c m r h e.
  match (read.characters &m) with | q | f end |- E.
  - simpl in &e.
    ex &e quodlibet.
  - simpl in &e.
    ipso (&h &r &e).
Qed.

(* Json.reading.characters.inexhaustibility.decoding *)
Lemma decoding
  : forall (o : Option Utf8) (x : List Utf8) (m : List Utf8) (r : List Utf8),
      (forall (r' : List Utf8),
        ~ (read.characters m = Result.Error (Error.OutOfFuel, r')%prod)) ->
      ~ (match o with
        | None   => Result.Error (Error.LoneSurrogate, x)%prod
        | Some c =>
            Result.map (Product.map.first (fun (s : List Utf8) . c :: s)) (read.characters m)
        end = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros o x m r h e.
  match &o with | | c end.
  - ex (refusal.reason &e) quodlibet.
  - ipso (reading.characters.inexhaustibility.prepending &c &m &r &h &e).
Qed.

(* Each way [read.characters] goes on reads on a suffix of [l0], so it never
 * refuses [c0 :: l0] for want of fuel once no such suffix is.
 *)
(* Json.reading.characters.inexhaustibility.step *)
Lemma step
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        forall (r : List Utf8),
          ~ (read.characters s = Result.Error (Error.OutOfFuel, r)%prod)) ->
      forall (r : List Utf8),
        ~ (read.characters (c0 :: l0) = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros c0 l0 IH r e.
  simpl in &e.
  match (Utf8.test.code.unit &c0 0x22%byte) with | | end.
  - ex &e quodlibet.
  - match (Utf8.test.code.unit &c0 0x5c%byte) with | | end.
    + match &l0 with | | x l1 end.
      * ex (refusal.reason &e) quodlibet.
      * match (unescape &x) with | | c' end.
        -- match (Utf8.test.code.unit &x 0x75%byte) with | | end.
          ++ match &l1 with | | h3 l2 end.
              { ex (refusal.reason &e) quodlibet. }
              match &l2 with | | h2 l3 end.
              { ex (refusal.reason &e) quodlibet. }
              match &l3 with | | h1 l4 end.
              { ex (refusal.reason &e) quodlibet. }
              match &l4 with | | h0 l5 end.
              { ex (refusal.reason &e) quodlibet. }
              match (unescape.code.unit &h3 &h2 &h1 &h0) with | | high end.
              { ex (refusal.reason &e) quodlibet. }
              match ((Nat0.Fast.less_than_or_equal_to 1101100000000000%nat0_fast &high
                      && Nat0.Fast.less_than_or_equal_to &high 1101101111111111%nat0_fast)%bool)
              with | | end.
              ** match &l5 with | | b l6 end.
                { ex (refusal.reason &e) quodlibet. }
                match &l6 with | | u l7 end.
                { ex (refusal.reason &e) quodlibet. }
                match &l7 with | | k3 l8 end.
                { ex (refusal.reason &e) quodlibet. }
                match &l8 with | | k2 l9 end.
                { ex (refusal.reason &e) quodlibet. }
                match &l9 with | | k1 l10 end.
                { ex (refusal.reason &e) quodlibet. }
                match &l10 with | | k0 l11 end.
                { ex (refusal.reason &e) quodlibet. }
                match ((Utf8.test.code.unit &b 0x5c%byte && Utf8.test.code.unit &u 0x75%byte)%bool) with | | end.
                { match (unescape.code.unit &k3 &k2 &k1 &k0) with | | low end.
                  { ex (refusal.reason &e) quodlibet. }
                  match
                    ((Nat0.Fast.less_than_or_equal_to 1101110000000000%nat0_fast &low
                      && Nat0.Fast.less_than_or_equal_to &low 1101111111111111%nat0_fast)%bool)
                  with | | end.
                  { ipso
                      (reading.characters.inexhaustibility.decoding _ _ &l11 &r
                        (&IH &l11
                          (Exists.introduction
                            (&x :: &h3 :: &h2 :: &h1 :: &h0 :: &b :: &u
                              :: &k3 :: &k2 :: &k1 :: &k0 :: [])
                            (Identity.reflexivity _)))
                        &e). }
                  ex (refusal.reason &e) quodlibet. }
                ex (refusal.reason &e) quodlibet.
              ** ipso
                  (reading.characters.inexhaustibility.decoding _ _ &l5 &r
                    (&IH &l5
                      (Exists.introduction (&x :: &h3 :: &h2 :: &h1 :: &h0 :: [])
                        (Identity.reflexivity _)))
                    &e).
          ++ ex (refusal.reason &e) quodlibet.
        -- ipso
            (reading.characters.inexhaustibility.prepending &c' &l1 &r
              (&IH &l1 (Exists.introduction (&x :: []) (Identity.reflexivity _)))
              &e).
    + match (Utf8.test.c0.control &c0) with | | end.
      * ex (refusal.reason &e) quodlibet.
      * ipso
          (reading.characters.inexhaustibility.prepending &c0 &l0 &r
            (&IH &l0 (Exists.introduction [] (Identity.reflexivity _)))
            &e).
Qed.

End inexhaustibility. (* Json.reading.characters.inexhaustibility *)

(* Json.reading.characters.inexhaustibility *)
Theorem inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read.characters l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  lemma all
    : forall (l : List Utf8) (s : List Utf8), (forsome (q : List Utf8), l = q ++ s) ->
        forall (r : List Utf8),
          ~ (read.characters s = Result.Error (Error.OutOfFuel, r)%prod).
  {
    intro l.
    match &l with | | c0 l0 by IH end per List.induction.
    - intros s h r e.
      match &h with | introduction q eq end.
      match &q with | | x q' end.
      + simpl in &eq.
        leibniz <- &eq in &e.
        simpl in &e.
        ex (refusal.reason &e) quodlibet.
      + simpl in &eq.
        ex &eq quodlibet.
    - intros s h r e.
      match &h with | introduction q eq end.
      match &q with | | x q' end.
      + simpl in &eq.
        leibniz <- &eq in &e.
        ipso (reading.characters.inexhaustibility.step &c0 &l0 &IH &r &e).
      + simpl in &eq.
        match (List.cons.injectivity &eq) with | _ et end.
        ipso (&IH &s (Exists.introduction &q' &et) &r &e).
  }
  intros l r e.
  ipso (&all &l &l (Exists.introduction [] (Identity.reflexivity _)) &r &e).
Qed.

End characters. (* Json.reading.characters *)

Module string. (* Json.reading.string *)

(* [read.string] reads back a string as [quote] writes it. *)
(* Json.reading.string.inversion *)
Theorem inversion
  : forall (s : Utf8.String) (l : List Utf8),
      read.string (Utf8.String.convert.into.list (quote s) ++ l) = Result.Ok (s, l)%prod.
Proof.
  intros s l.
  match &s with | cs end.
  lemma unfolded
    : read.string (Utf8.String.convert.into.list (quote (Utf8.String.introduction &cs)) ++ &l)
      = Result.map (Product.map.first Utf8.String.convert.from.list)
          (read.characters
            ((Utf8.String.convert.into.list
                (List.fold.right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
                  Utf8.String.empty &cs)
                ++ Utf8.String.convert.into.list """"%utf8)
              ++ &l)).
  {
    ipso (Identity.reflexivity _).
  }
  leibniz
    &unfolded,
    (List.concatenation.associativity
      (Utf8.String.convert.into.list
        (List.fold.right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
          Utf8.String.empty &cs))
      (Utf8.String.convert.into.list """"%utf8)
      &l),
    (reading.characters.inversion &cs &l)
    in |- *.
  ipso (Identity.reflexivity _).
Qed.

(* Json.reading.string.consumption *)
Theorem consumption
  : forall (l : List Utf8) (s : Utf8.String) (r : List Utf8),
      read.string l = Result.Ok (s, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l s r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex &e quodlibet.
  - simpl read.string in &e.
    match (Utf8.test.code.unit &c 0x22%byte) with | | end.
    + match (read.characters &l') with | q | f end |- E.
      * match &q with | cs r' end.
        simpl in &e.
        match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        match (reading.characters.consumption &l' &cs &r' &E) with | introduction p ep end.
        exists (&c :: &p).
        simpl in |- *.
        leibniz <- &er, <- &ep in |- *.
        quod idem est.
      * simpl in &e.
        ex &e quodlibet.
    + ex &e quodlibet.
Qed.

(* Json.reading.string.inexhaustibility *)
Theorem inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read.string l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex (refusal.reason &e) quodlibet.
  - simpl read.string in &e.
    match (Utf8.test.code.unit &c 0x22%byte) with | | end.
    + match (read.characters &l') with | q | f end |- E.
      * simpl in &e.
        ex &e quodlibet.
      * simpl in &e.
        leibniz (Result.error.injectivity &e) in &E.
        ipso (reading.characters.inexhaustibility &l' &r &E).
    + ex (refusal.reason &e) quodlibet.
Qed.

End string. (* Json.reading.string *)

Module primitive. (* Json.reading.primitive *)

(* Json.reading.primitive.consumption *)
Theorem consumption
  : forall (l : List Utf8) (v : Json) (r : List Utf8),
      read.primitive l = Result.Ok (v, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l v r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex &e quodlibet.
  - simpl read.primitive in &e.
    match (Utf8.test.code.unit &c 0x22%byte) with | | end.
    + match (read.string (&c :: &l')) with | q | f end |- Es.
      * match &q with | s r' end.
        simpl in &e.
        match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso (reading.string.consumption (&c :: &l') &s &r' &Es).
      * simpl in &e.
        ex &e quodlibet.
    + match (Utf8.test.code.unit &c 0x6e%byte) with | | end.
      * match (read.literal (Utf8.String.convert.into.list "null"%utf8) (&c :: &l')) with | r' | f end |- E.
        -- simpl in &e.
          match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
          leibniz <- &er in |- *.
          ipso (reading.literal.consumption _ (&c :: &l') &r' &E).
        -- simpl in &e.
          ex &e quodlibet.
      * match (Utf8.test.code.unit &c 0x74%byte) with | | end.
        -- match (read.literal (Utf8.String.convert.into.list "true"%utf8) (&c :: &l')) with | r' | f end |- E.
          ++ simpl in &e.
            match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
            leibniz <- &er in |- *.
            ipso (reading.literal.consumption _ (&c :: &l') &r' &E).
          ++ simpl in &e.
            ex &e quodlibet.
        -- match (Utf8.test.code.unit &c 0x66%byte) with | | end.
          ++ match (read.literal (Utf8.String.convert.into.list "false"%utf8) (&c :: &l')) with | r' | f end |- E.
            ** simpl in &e.
              match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
              leibniz <- &er in |- *.
              ipso (reading.literal.consumption _ (&c :: &l') &r' &E).
            ** simpl in &e.
              ex &e quodlibet.
          ++ lemma number
              : match read.number (&c :: &l') with
                | Result.Error f => Result.Error f
                | Result.Ok (Product.introduction (Product.introduction m x) r') =>
                    Result.Ok (Json.Number m x, r')%prod
                end = Result.Ok (&v, &r)%prod ->
                forsome (p : List Utf8), &c :: &l' = p ++ &r.
            {
              intro en.
              match (read.number (&c :: &l')) with | q | f end |- En.
              - match &q with | n r' end.
                match &n with | m x end.
                match (Product.introduction.injectivity (Result.ok.injectivity &en)) with
                | _ er
                end.
                leibniz <- &er in |- *.
                ipso (reading.number.consumption (&c :: &l') (&m, &x)%prod &r' &En).
              - ex &en quodlibet.
            }
            match (Utf8.convert.into.dec &c) with | | d end.
            ** match (Utf8.test.code.unit &c 0x2d%byte) with | | end.
              --- ipso (&number &e).
              --- ex &e quodlibet.
            ** ipso (&number &e).
Qed.

(* Json.reading.primitive.inexhaustibility *)
Theorem inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read.primitive l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex (refusal.reason &e) quodlibet.
  - simpl read.primitive in &e.
    match (Utf8.test.code.unit &c 0x22%byte) with | | end.
    + match (read.string (&c :: &l')) with | q | f end |- Es.
      * simpl in &e.
        ex &e quodlibet.
      * simpl in &e.
        leibniz (Result.error.injectivity &e) in &Es.
        ipso (reading.string.inexhaustibility (&c :: &l') &r &Es).
    + match (Utf8.test.code.unit &c 0x6e%byte) with | | end.
      * match (read.literal (Utf8.String.convert.into.list "null"%utf8) (&c :: &l')) with | r' | f end |- E.
        -- simpl in &e.
          ex &e quodlibet.
        -- simpl in &e.
          leibniz (Result.error.injectivity &e) in &E.
          ipso (reading.literal.inexhaustibility _ (&c :: &l') &r &E).
      * match (Utf8.test.code.unit &c 0x74%byte) with | | end.
        -- match (read.literal (Utf8.String.convert.into.list "true"%utf8) (&c :: &l')) with | r' | f end |- E.
          ++ simpl in &e.
            ex &e quodlibet.
          ++ simpl in &e.
            leibniz (Result.error.injectivity &e) in &E.
            ipso (reading.literal.inexhaustibility _ (&c :: &l') &r &E).
        -- match (Utf8.test.code.unit &c 0x66%byte) with | | end.
          ++ match (read.literal (Utf8.String.convert.into.list "false"%utf8) (&c :: &l')) with | r' | f end |- E.
            ** simpl in &e.
              ex &e quodlibet.
            ** simpl in &e.
              leibniz (Result.error.injectivity &e) in &E.
              ipso (reading.literal.inexhaustibility _ (&c :: &l') &r &E).
          ++ lemma number
              : ~ (match read.number (&c :: &l') with
                  | Result.Error f => Result.Error f
                  | Result.Ok (Product.introduction (Product.introduction m x) r') =>
                      Result.Ok (Json.Number m x, r')%prod
                  end = Result.Error (Error.OutOfFuel, &r)%prod).
            {
              intro en.
              match (read.number (&c :: &l')) with | q | f end |- En.
              - match &q with | n r' end.
                match &n with | m x end.
                ex &en quodlibet.
              - leibniz (Result.error.injectivity &en) in &En.
                ipso (reading.number.inexhaustibility (&c :: &l') &r &En).
            }
            match (Utf8.convert.into.dec &c) with | | d end.
            ** match (Utf8.test.code.unit &c 0x2d%byte) with | | end.
              --- ipso (&number &e).
              --- ex (refusal.reason &e) quodlibet.
            ** ipso (&number &e).
Qed.

End primitive. (* Json.reading.primitive *)

Module elements. (* Json.reading.elements *)

(* Json.reading.elements.unfolding *)
Lemma unfolding
  : forall (n : Nat.Fast) (l : List Utf8),
      read.elements (++ n)%nat_fast l
      = match read.value n l with
        | Result.Error e                       => Result.Error e
        | Result.Ok (Product.introduction v r) =>
            match List.drop.while test.whitespace r with
            | []      => Result.Error (Error.UnexpectedEnd, [])%prod
            | c :: r' =>
                match Utf8.test.code.unit c 0x2c%byte with
                | true  =>
                    Result.map (Product.map.first (fun (vs : List Json) . v :: vs))
                      (read.elements n r')
                | false =>
                    match Utf8.test.code.unit c 0x5d%byte with
                    | true  => Result.Ok (v :: [], r')%prod
                    | false => Result.Error (Error.UnexpectedCharacter, c :: r')%prod
                    end
                end
            end
        end.
Proof.
  intros n l.
  simpl read.elements at 1 in |- *.
  leibniz (fuel.succession &n) in |- *.
  ipso (Identity.reflexivity _).
Qed.

(* The elements of an array read back, given that each element is: [X] is
 * what follows the opening bracket of the array's text.
 *)
(* Json.reading.elements.inversion *)
Lemma inversion
  : forall (vs : List Json),
      List.All
        (fun (a : Json) .
          forall (f : Nat.Fast) (l : List Utf8),
            read.digits l = (Literal.DEC.Unsigned.End, l)%prod ->
            read.fraction l = Result.Ok (None, l)%prod ->
            read.exponent l = Result.Ok (Bin.Signed.Zero, l)%prod ->
            read.value (fuel f (Utf8.String.convert.into.list (generator.utf8.string a) ++ l))
              (Utf8.String.convert.into.list (generator.utf8.string a) ++ l)
            = Result.Ok (a, l)%prod)
        vs ->
      forall (a : Json),
        (forall (f : Nat.Fast) (l : List Utf8),
          read.digits l = (Literal.DEC.Unsigned.End, l)%prod ->
          read.fraction l = Result.Ok (None, l)%prod ->
          read.exponent l = Result.Ok (Bin.Signed.Zero, l)%prod ->
          read.value (fuel f (Utf8.String.convert.into.list (generator.utf8.string a) ++ l))
            (Utf8.String.convert.into.list (generator.utf8.string a) ++ l)
          = Result.Ok (a, l)%prod) ->
        forall (f : Nat.Fast) (l : List Utf8) (X : List Utf8),
          Utf8.String.convert.into.list (generator.utf8.string (Json.Array (a :: vs))) ++ l
          = Utf8.OneByte 0x5b%byte I :: X ->
          read.elements (++ (fuel f X))%nat_fast X
          = Result.Ok (a :: vs, l)%prod.
Proof.
  intro vs.
  match &vs with | | b vs' by IH end per List.induction.
  - intros all a Pa f l X H.
    simpl in &H.
    match (List.cons.injectivity &H) with | _ eX end.
    lemma eX' : &X = Utf8.String.convert.into.list (generator.utf8.string &a) ++ "]"%utf8c :: &l.
    {
      leibniz <- &eX in |- *.
      ipso (List.concatenation.associativity _ _ _).
    }
    leibniz &eX' in |- *.
    leibniz
      (reading.elements.unfolding
        (fuel &f (Utf8.String.convert.into.list (generator.utf8.string &a) ++ "]"%utf8c :: &l))
        (Utf8.String.convert.into.list (generator.utf8.string &a) ++ "]"%utf8c :: &l))
      in |- *.
    leibniz
      (&Pa &f ("]"%utf8c :: &l) (Identity.reflexivity _) (Identity.reflexivity _)
        (Identity.reflexivity _))
      in |- *.
    simpl in |- *.
    quod idem est.
  - intros all a Pa f l X H.
    match &all with | Pb all' end.
    match (Utf8.String.convert.into.list (generator.utf8.string (Json.Array (&b :: &vs'))) ++ &l) with
    | | c X' end |- H'.
    + simpl in &H'.
      ex &H' quodlibet.
    + let proof H0 := &H'.
      simpl in &H, &H'.
      match (List.cons.injectivity &H) with | _ eX end.
      match (List.cons.injectivity &H') with | ec e2 end.
      leibniz <- &ec in &H0.
      lemma eXa : &X = Utf8.String.convert.into.list (generator.utf8.string &a) ++ ","%utf8c :: &X'.
      {
        leibniz <- &eX, <- &e2 in |- *.
        ipso (List.concatenation.associativity _ _ _).
      }
      leibniz &eXa in |- *.
      leibniz
        (reading.elements.unfolding
          (fuel &f (Utf8.String.convert.into.list (generator.utf8.string &a) ++ ","%utf8c :: &X'))
          (Utf8.String.convert.into.list (generator.utf8.string &a) ++ ","%utf8c :: &X'))
        in |- *.
      leibniz
        (&Pa &f (","%utf8c :: &X') (Identity.reflexivity _) (Identity.reflexivity _)
          (Identity.reflexivity _))
        in |- *.
      leibniz
        (fuel.concatenation &f (Utf8.String.convert.into.list (generator.utf8.string &a)) (","%utf8c :: &X')),
        (fuel.unfolding (fuel &f (Utf8.String.convert.into.list (generator.utf8.string &a))) ","%utf8c &X'),
        <- (fuel.successor (fuel &f (Utf8.String.convert.into.list (generator.utf8.string &a))) &X')
        in |- *.
      ipso
        (congru (Result.map (Product.map.first (fun (vs : List Json) . &a :: vs))),
          (&IH &all' &b &Pb
            (++ (fuel &f (Utf8.String.convert.into.list (generator.utf8.string &a))))%nat_fast
            &l &X' &H0)).
Qed.

End elements. (* Json.reading.elements *)

Module members. (* Json.reading.members *)

(* Json.reading.members.unfolding *)
Lemma unfolding
  : forall (n : Nat.Fast) (l : List Utf8),
      read.members (++ n)%nat_fast l
      = match read.string (List.drop.while test.whitespace l) with
        | Result.Error e                       => Result.Error e
        | Result.Ok (Product.introduction s r) =>
            match List.drop.while test.whitespace r with
            | []      => Result.Error (Error.UnexpectedEnd, [])%prod
            | c :: r' =>
                match Utf8.test.code.unit c 0x3a%byte with
                | false => Result.Error (Error.UnexpectedCharacter, c :: r')%prod
                | true  =>
                    match read.value n r' with
                    | Result.Error e                         => Result.Error e
                    | Result.Ok (Product.introduction v r'') =>
                        match List.drop.while test.whitespace r'' with
                        | []        => Result.Error (Error.UnexpectedEnd, [])%prod
                        | d :: r''' =>
                            match Utf8.test.code.unit d 0x2c%byte with
                            | true  =>
                                Result.map
                                  (Product.map.first
                                    (fun (ms : List (Utf8.String * Json)) . (s, v)%prod :: ms))
                                  (read.members n r''')
                            | false =>
                                match Utf8.test.code.unit d 0x7d%byte with
                                | true  => Result.Ok ((s, v)%prod :: [], r''')%prod
                                | false =>
                                    Result.Error
                                      (Error.UnexpectedCharacter, d :: r''')%prod
                                end
                            end
                        end
                    end
                end
            end
        end.
Proof.
  intros n l.
  simpl read.members at 1 in |- *.
  leibniz (fuel.succession &n) in |- *.
  ipso (Identity.reflexivity _).
Qed.

(* One member read, its name and value as [quote] and [generator.utf8.string] write
 * them.
 *)
(* Json.reading.members.step *)
Lemma step
  : forall (n : Utf8.String) (w : Json) (N : Nat.Fast) (R : List Utf8),
      read.value N (Utf8.String.convert.into.list (generator.utf8.string w) ++ R) = Result.Ok (w, R)%prod ->
      read.members (++ N)%nat_fast
        (Utf8.String.convert.into.list (quote n) ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string w) ++ R))
      = match List.drop.while test.whitespace R with
        | []        => Result.Error (Error.UnexpectedEnd, [])%prod
        | d :: r''' =>
            match Utf8.test.code.unit d 0x2c%byte with
            | true  =>
                Result.map
                  (Product.map.first
                    (fun (ms : List (Utf8.String * Json)) . (n, w)%prod :: ms))
                  (read.members N r''')
            | false =>
                match Utf8.test.code.unit d 0x7d%byte with
                | true  => Result.Ok ((n, w)%prod :: [], r''')%prod
                | false => Result.Error (Error.UnexpectedCharacter, d :: r''')%prod
                end
            end
        end.
Proof.
  intros n w N R h.
  leibniz
    (reading.members.unfolding &N
      (Utf8.String.convert.into.list (quote &n) ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ &R)))
    in |- *.
  lemma skipped
    : List.drop.while test.whitespace
        (Utf8.String.convert.into.list (quote &n) ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ &R))
      = Utf8.String.convert.into.list (quote &n) ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ &R).
  { ipso (Identity.reflexivity _). }
  leibniz &skipped in |- *.
  leibniz
    (reading.string.inversion &n (":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ &R)))
    in |- *.
  simpl in |- *.
  leibniz &h in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* The members of an object read back, given that each value is: [X] is what
 * follows the opening brace of the object's text.
 *)
(* Json.reading.members.inversion *)
Lemma inversion
  : forall (ms : List (Utf8.String * Json)),
      List.All
        (fun (p : Utf8.String * Json) .
          forall (f : Nat.Fast) (l : List Utf8),
            read.digits l = (Literal.DEC.Unsigned.End, l)%prod ->
            read.fraction l = Result.Ok (None, l)%prod ->
            read.exponent l = Result.Ok (Bin.Signed.Zero, l)%prod ->
            read.value
              (fuel f (Utf8.String.convert.into.list (generator.utf8.string (Product.second p)) ++ l))
              (Utf8.String.convert.into.list (generator.utf8.string (Product.second p)) ++ l)
            = Result.Ok (Product.second p, l)%prod)
        ms ->
      forall (n : Utf8.String) (w : Json),
        (forall (f : Nat.Fast) (l : List Utf8),
          read.digits l = (Literal.DEC.Unsigned.End, l)%prod ->
          read.fraction l = Result.Ok (None, l)%prod ->
          read.exponent l = Result.Ok (Bin.Signed.Zero, l)%prod ->
          read.value (fuel f (Utf8.String.convert.into.list (generator.utf8.string w) ++ l))
            (Utf8.String.convert.into.list (generator.utf8.string w) ++ l)
          = Result.Ok (w, l)%prod) ->
        forall (f : Nat.Fast) (l : List Utf8) (X : List Utf8),
          Utf8.String.convert.into.list (generator.utf8.string (Json.Object ((n, w)%prod :: ms))) ++ l
          = Utf8.OneByte 0x7b%byte I :: X ->
          read.members (++ (fuel f X))%nat_fast X
          = Result.Ok ((n, w)%prod :: ms, l)%prod.
Proof.
  intro ms.
  match &ms with | | q ms' by IH end per List.induction.
  - intros all n w Pw f l X H.
    simpl in &H.
    match (List.cons.injectivity &H) with | _ eX end.
    lemma eX'
      : &X
        = Utf8.String.convert.into.list (quote &n)
            ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l).
    {
      leibniz <- &eX in |- *.
      ipso
        (congru (List.Cons """"%utf8c),
          (trans (List.concatenation.associativity _ _ _),
            (List.concatenation.associativity _ _ _))).
    }
    leibniz &eX' in |- *.
    lemma value
      : read.value
          (fuel &f
            (Utf8.String.convert.into.list (quote &n)
              ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l)))
          (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l)
        = Result.Ok (&w, "}"%utf8c :: &l)%prod.
    {
      leibniz
        (fuel.concatenation &f (Utf8.String.convert.into.list (quote &n))
          (":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l))),
        (fuel.unfolding (fuel &f (Utf8.String.convert.into.list (quote &n))) ":"%utf8c
          (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l)),
        <- (fuel.successor (fuel &f (Utf8.String.convert.into.list (quote &n)))
            (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l)),
        <- (fuel.successor (++ (fuel &f (Utf8.String.convert.into.list (quote &n))))%nat_fast
            (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l))
        in |- *.
      ipso
        (&Pw (++ (++ (fuel &f (Utf8.String.convert.into.list (quote &n)))))%nat_fast
          ("}"%utf8c :: &l) (Identity.reflexivity _) (Identity.reflexivity _)
          (Identity.reflexivity _)).
    }
    leibniz (reading.members.step &n &w _ ("}"%utf8c :: &l) &value) in |- *.
    ipso (Identity.reflexivity _).
  - intros all n w Pw f l X H.
    match &q with | k u end.
    match &all with | Pu all' end.
    match (Utf8.String.convert.into.list (generator.utf8.string (Json.Object ((&k, &u)%prod :: &ms'))) ++ &l) with
    | | c X'' end |- H'.
    + simpl in &H'.
      ex &H' quodlibet.
    + let proof H0 := &H'.
      simpl in &H, &H'.
      match (List.cons.injectivity &H) with | _ eX end.
      match (List.cons.injectivity &H') with | ec e2 end.
      leibniz <- &ec in &H0.
      lemma eXa
        : &X
          = Utf8.String.convert.into.list (quote &n)
              ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X'').
      {
        leibniz <- &eX, <- &e2 in |- *.
        ipso
          (congru (List.Cons """"%utf8c),
            (trans (List.concatenation.associativity _ _ _),
              (List.concatenation.associativity _ _ _))).
      }
      leibniz &eXa in |- *.
      lemma value
        : read.value
            (fuel &f
              (Utf8.String.convert.into.list (quote &n)
                ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X'')))
            (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X'')
          = Result.Ok (&w, ","%utf8c :: &X'')%prod.
      {
        leibniz
          (fuel.concatenation &f (Utf8.String.convert.into.list (quote &n))
            (":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X''))),
          (fuel.unfolding (fuel &f (Utf8.String.convert.into.list (quote &n))) ":"%utf8c
            (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X'')),
          <- (fuel.successor (fuel &f (Utf8.String.convert.into.list (quote &n)))
              (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X'')),
          <- (fuel.successor (++ (fuel &f (Utf8.String.convert.into.list (quote &n))))%nat_fast
              (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X''))
          in |- *.
        ipso
          (&Pw (++ (++ (fuel &f (Utf8.String.convert.into.list (quote &n)))))%nat_fast
            (","%utf8c :: &X'') (Identity.reflexivity _) (Identity.reflexivity _)
            (Identity.reflexivity _)).
      }
      lemma remaining
        : fuel &f
            (Utf8.String.convert.into.list (quote &n)
              ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X''))
          = (++
              (fuel
                (++ (++ (++
                  (fuel (fuel &f (Utf8.String.convert.into.list (quote &n)))
                    (Utf8.String.convert.into.list (generator.utf8.string &w))))))
                &X''))%nat_fast.
      {
        leibniz
          (fuel.concatenation &f (Utf8.String.convert.into.list (quote &n))
            (":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X''))),
          (fuel.unfolding (fuel &f (Utf8.String.convert.into.list (quote &n))) ":"%utf8c
            (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X'')),
          (fuel.concatenation (fuel &f (Utf8.String.convert.into.list (quote &n)))
            (Utf8.String.convert.into.list (generator.utf8.string &w)) (","%utf8c :: &X'')),
          (fuel.unfolding
            (fuel (fuel &f (Utf8.String.convert.into.list (quote &n))) (Utf8.String.convert.into.list (generator.utf8.string &w)))
            ","%utf8c &X'')
          in |- *.
        leibniz
          (fuel.successor
            (++ (++
              (fuel (fuel &f (Utf8.String.convert.into.list (quote &n)))
                (Utf8.String.convert.into.list (generator.utf8.string &w)))))%nat_fast
            &X''),
          (fuel.successor
            (++
              (fuel (fuel &f (Utf8.String.convert.into.list (quote &n)))
                (Utf8.String.convert.into.list (generator.utf8.string &w))))%nat_fast
            &X''),
          (fuel.successor
            (fuel (fuel &f (Utf8.String.convert.into.list (quote &n))) (Utf8.String.convert.into.list (generator.utf8.string &w)))
            &X'')
          in |- *.
        quod idem est.
      }
      leibniz (reading.members.step &n &w _ (","%utf8c :: &X'') &value) in |- *.
      ipso
        (congru
          (Result.map
            (Product.map.first
              (fun (ms : List (Utf8.String * Json)) . (&n, &w)%prod :: ms))),
          (trans
            (congru (fun (N : Nat.Fast) . read.members N &X''), &remaining),
            (&IH &all' &k &u &Pu _ &l &X'' &H0))).
Qed.

End members. (* Json.reading.members *)

Module value. (* Json.reading.value *)

(* Json.reading.value.unfolding *)
Lemma unfolding
  : forall (n : Nat.Fast) (l : List Utf8),
      read.value (++ n)%nat_fast l
      = match List.drop.while test.whitespace l with
        | []     => Result.Error (Error.UnexpectedEnd, [])%prod
        | c :: r =>
            match Utf8.test.code.unit c 0x5b%byte with
            | true  =>
                match List.drop.while test.whitespace r with
                | []      => Result.Error (Error.UnexpectedEnd, [])%prod
                | d :: r' =>
                    match Utf8.test.code.unit d 0x5d%byte with
                    | true  => Result.Ok (Json.Array [], r')%prod
                    | false =>
                        Result.map (Product.map.first Json.Array) (read.elements n r)
                    end
                end
            | false =>
                match Utf8.test.code.unit c 0x7b%byte with
                | true  =>
                    match List.drop.while test.whitespace r with
                    | []      => Result.Error (Error.UnexpectedEnd, [])%prod
                    | d :: r' =>
                        match Utf8.test.code.unit d 0x7d%byte with
                        | true  => Result.Ok (Json.Object [], r')%prod
                        | false =>
                            Result.map (Product.map.first Json.Object)
                              (read.members n r)
                        end
                    end
                | false => read.primitive (List.drop.while test.whitespace l)
                end
            end
        end.
Proof.
  intros n l.
  simpl read.value at 1 in |- *.
  leibniz (fuel.succession &n) in |- *.
  ipso (Identity.reflexivity _).
Qed.

(* The three readers of a fuel at once, as each calls the others. *)
(* Json.reading.value.consumption *)
Theorem consumption
  : forall (f : Nat.Fast),
      (forall (l : List Utf8) (v : Json) (r : List Utf8),
        read.value f l = Result.Ok (v, r)%prod ->
        forsome (p : List Utf8), l = p ++ r)
      /\ (forall (l : List Utf8) (vs : List Json) (r : List Utf8),
            read.elements f l = Result.Ok (vs, r)%prod ->
            forsome (p : List Utf8), l = p ++ r)
      /\ (forall (l : List Utf8) (ms : List (Utf8.String * Json)) (r : List Utf8),
            read.members f l = Result.Ok (ms, r)%prod ->
            forsome (p : List Utf8), l = p ++ r).
Proof.
  lemma base
    : (forall (l : List Utf8) (v : Json) (r : List Utf8),
        read.Readers.value read.exhausted l = Result.Ok (v, r)%prod ->
        forsome (p : List Utf8), l = p ++ r)
      /\ (forall (l : List Utf8) (vs : List Json) (r : List Utf8),
            read.Readers.elements read.exhausted l = Result.Ok (vs, r)%prod ->
            forsome (p : List Utf8), l = p ++ r)
      /\ (forall (l : List Utf8) (ms : List (Utf8.String * Json)) (r : List Utf8),
            read.Readers.members read.exhausted l = Result.Ok (ms, r)%prod ->
            forsome (p : List Utf8), l = p ++ r).
  {
    divide et impera.
    + intros l v r e.
      simpl in &e.
      match (List.drop.while test.whitespace &l) with | | c r0 end.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + divide et impera.
      * intros l vs r e.
        simpl in &e.
        ex &e quodlibet.
      * intros l ms r e.
        simpl in &e.
        ex &e quodlibet.
  }
  lemma step
    : forall (R : read.Readers),
        ((forall (l : List Utf8) (v : Json) (r : List Utf8),
           read.Readers.value R l = Result.Ok (v, r)%prod ->
           forsome (p : List Utf8), l = p ++ r)
         /\ (forall (l : List Utf8) (vs : List Json) (r : List Utf8),
               read.Readers.elements R l = Result.Ok (vs, r)%prod ->
               forsome (p : List Utf8), l = p ++ r)
         /\ (forall (l : List Utf8) (ms : List (Utf8.String * Json)) (r : List Utf8),
               read.Readers.members R l = Result.Ok (ms, r)%prod ->
               forsome (p : List Utf8), l = p ++ r)) ->
        (forall (l : List Utf8) (v : Json) (r : List Utf8),
          read.Readers.value (read.step R) l = Result.Ok (v, r)%prod ->
          forsome (p : List Utf8), l = p ++ r)
        /\ (forall (l : List Utf8) (vs : List Json) (r : List Utf8),
              read.Readers.elements (read.step R) l = Result.Ok (vs, r)%prod ->
              forsome (p : List Utf8), l = p ++ r)
        /\ (forall (l : List Utf8) (ms : List (Utf8.String * Json)) (r : List Utf8),
              read.Readers.members (read.step R) l = Result.Ok (ms, r)%prod ->
              forsome (p : List Utf8), l = p ++ r).
  {
    intros R IH.
    match &IH with | IV IEM end.
    match &IEM with | IE IM end.
    divide et impera.
    + intros l v r e.
      simpl in &e.
      let proof w := reading.whitespace.consumption &l.
      match (List.drop.while test.whitespace &l) with | | c r0 end.
      * ex &e quodlibet.
      * let proof w1 : forsome (q : List Utf8), &c :: &r0 = q ++ &r0
          := Exists.introduction (&c :: []) (Identity.reflexivity _).
        match (Utf8.test.code.unit &c 0x5b%byte) with | | end.
        -- let proof w0 := reading.whitespace.consumption &r0.
          match (List.drop.while test.whitespace &r0) with | | d r1 end.
          ++ ex &e quodlibet.
          ++ match (Utf8.test.code.unit &d 0x5d%byte) with | | end.
              ** match (Product.introduction.injectivity (Result.ok.injectivity &e)) with
                | _ er end.
                leibniz <- &er in |- *.
                ipso
                  (List.concatenation.suffix.transitivity &l (&c :: &r0) &r1 &w
                    (List.concatenation.suffix.transitivity (&c :: &r0) &r0 &r1 &w1
                      (List.concatenation.suffix.transitivity &r0 (&d :: &r1) &r1 &w0
                        (Exists.introduction (&d :: []) (Identity.reflexivity _))))).
              ** match (read.Readers.elements &R &r0) with | q | g end |- E.
                { match &q with | vs r2 end.
                  simpl in &e.
                  match (Product.introduction.injectivity (Result.ok.injectivity &e)) with
                  | _ er end.
                  leibniz <- &er in |- *.
                  ipso
                    (List.concatenation.suffix.transitivity &l (&c :: &r0) &r2 &w
                      (List.concatenation.suffix.transitivity (&c :: &r0) &r0 &r2 &w1
                        (&IE &r0 &vs &r2 &E))). }
                simpl in &e.
                ex &e quodlibet.
        -- match (Utf8.test.code.unit &c 0x7b%byte) with | | end.
          ++ let proof w0 := reading.whitespace.consumption &r0.
              match (List.drop.while test.whitespace &r0) with | | d r1 end.
              ** ex &e quodlibet.
              ** match (Utf8.test.code.unit &d 0x7d%byte) with | | end.
                { match (Product.introduction.injectivity (Result.ok.injectivity &e)) with
                  | _ er end.
                  leibniz <- &er in |- *.
                  ipso
                    (List.concatenation.suffix.transitivity &l (&c :: &r0) &r1 &w
                      (List.concatenation.suffix.transitivity (&c :: &r0) &r0 &r1 &w1
                        (List.concatenation.suffix.transitivity &r0 (&d :: &r1) &r1 &w0
                          (Exists.introduction (&d :: []) (Identity.reflexivity _))))). }
                match (read.Readers.members &R &r0) with | q | g end |- E.
                { match &q with | ms r2 end.
                  simpl in &e.
                  match (Product.introduction.injectivity (Result.ok.injectivity &e)) with
                  | _ er end.
                  leibniz <- &er in |- *.
                  ipso
                    (List.concatenation.suffix.transitivity &l (&c :: &r0) &r2 &w
                      (List.concatenation.suffix.transitivity (&c :: &r0) &r0 &r2 &w1
                        (&IM &r0 &ms &r2 &E))). }
                simpl in &e.
                ex &e quodlibet.
          ++ ipso
                (List.concatenation.suffix.transitivity &l (&c :: &r0) &r &w
                  (reading.primitive.consumption (&c :: &r0) &v &r &e)).
    + divide et impera.
      * intros l vs r e.
        simpl in &e.
        match (read.Readers.value &R &l) with | q | g end |- E.
        { match &q with | v r0 end.
          let proof w := &IV &l &v &r0 &E.
          let proof w0 := reading.whitespace.consumption &r0.
          match (List.drop.while test.whitespace &r0) with | | c r1 end.
          { ex &e quodlibet. }
          let proof w1 : forsome (q : List Utf8), &c :: &r1 = q ++ &r1
            := Exists.introduction (&c :: []) (Identity.reflexivity _).
          match (Utf8.test.code.unit &c 0x2c%byte) with | | end.
          -- match (read.Readers.elements &R &r1) with | q' | g end |- E'.
            { match &q' with | vs' r2 end.
              simpl in &e.
              match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
              leibniz <- &er in |- *.
              ipso
                (List.concatenation.suffix.transitivity &l &r0 &r2 &w
                  (List.concatenation.suffix.transitivity &r0 (&c :: &r1) &r2 &w0
                    (List.concatenation.suffix.transitivity (&c :: &r1) &r1 &r2 &w1
                      (&IE &r1 &vs' &r2 &E')))). }
            simpl in &e.
            ex &e quodlibet.
          -- match (Utf8.test.code.unit &c 0x5d%byte) with | | end.
            ++ match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
              leibniz <- &er in |- *.
              ipso
                (List.concatenation.suffix.transitivity &l &r0 &r1 &w
                  (List.concatenation.suffix.transitivity &r0 (&c :: &r1) &r1 &w0 &w1)).
            ++ ex &e quodlibet. }
        ex &e quodlibet.
      * intros l ms r e.
        simpl in &e.
        let proof w := reading.whitespace.consumption &l.
        match (read.string (List.drop.while test.whitespace &l)) with | q | g end |- Es.
        { match &q with | n r0 end.
          let proof a0
            := List.concatenation.suffix.transitivity &l (List.drop.while test.whitespace &l) &r0 &w
                (reading.string.consumption (List.drop.while test.whitespace &l) &n &r0 &Es).
          let proof w0 := reading.whitespace.consumption &r0.
          match (List.drop.while test.whitespace &r0) with | | c r1 end.
          { ex &e quodlibet. }
          let proof w1 : forsome (q : List Utf8), &c :: &r1 = q ++ &r1
            := Exists.introduction (&c :: []) (Identity.reflexivity _).
          let proof a1
            := List.concatenation.suffix.transitivity &l &r0 &r1 &a0
                (List.concatenation.suffix.transitivity &r0 (&c :: &r1) &r1 &w0 &w1).
          match (Utf8.test.code.unit &c 0x3a%byte) with | | end.
          -- match (read.Readers.value &R &r1) with | q' | g end |- Ev.
            { match &q' with | v r2 end.
              let proof a2
                := List.concatenation.suffix.transitivity &l &r1 &r2 &a1 (&IV &r1 &v &r2 &Ev).
              let proof w2 := reading.whitespace.consumption &r2.
              match (List.drop.while test.whitespace &r2) with | | d r3 end.
              { ex &e quodlibet. }
              let proof w3 : forsome (q : List Utf8), &d :: &r3 = q ++ &r3
                := Exists.introduction (&d :: []) (Identity.reflexivity _).
              let proof a3
                := List.concatenation.suffix.transitivity &l &r2 &r3 &a2
                    (List.concatenation.suffix.transitivity &r2 (&d :: &r3) &r3 &w2 &w3).
              match (Utf8.test.code.unit &d 0x2c%byte) with | | end.
              ++ match (read.Readers.members &R &r3) with | q'' | g end |- Em.
                { match &q'' with | ms' r4 end.
                  simpl in &e.
                  match (Product.introduction.injectivity (Result.ok.injectivity &e)) with
                  | _ er end.
                  leibniz <- &er in |- *.
                  ipso
                    (List.concatenation.suffix.transitivity &l &r3 &r4 &a3
                      (&IM &r3 &ms' &r4 &Em)). }
                simpl in &e.
                ex &e quodlibet.
              ++ match (Utf8.test.code.unit &d 0x7d%byte) with | | end.
                ** match (Product.introduction.injectivity (Result.ok.injectivity &e)) with
                  | _ er end.
                  leibniz <- &er in |- *.
                  ipso &a3.
                ** ex &e quodlibet. }
            ex &e quodlibet.
          -- ex &e quodlibet. }
        ex &e quodlibet.
  }
  lemma iteration
    : forall (g : Nat.Fast) (R : read.Readers),
        ((forall (l : List Utf8) (v : Json) (r : List Utf8),
           read.Readers.value R l = Result.Ok (v, r)%prod ->
           forsome (p : List Utf8), l = p ++ r)
         /\ (forall (l : List Utf8) (vs : List Json) (r : List Utf8),
               read.Readers.elements R l = Result.Ok (vs, r)%prod ->
               forsome (p : List Utf8), l = p ++ r)
         /\ (forall (l : List Utf8) (ms : List (Utf8.String * Json)) (r : List Utf8),
               read.Readers.members R l = Result.Ok (ms, r)%prod ->
               forsome (p : List Utf8), l = p ++ r)) ->
        (forall (l : List Utf8) (v : Json) (r : List Utf8),
          read.Readers.value (read.iterate g R) l = Result.Ok (v, r)%prod ->
          forsome (p : List Utf8), l = p ++ r)
        /\ (forall (l : List Utf8) (vs : List Json) (r : List Utf8),
              read.Readers.elements (read.iterate g R) l = Result.Ok (vs, r)%prod ->
              forsome (p : List Utf8), l = p ++ r)
        /\ (forall (l : List Utf8) (ms : List (Utf8.String * Json)) (r : List Utf8),
              read.Readers.members (read.iterate g R) l = Result.Ok (ms, r)%prod ->
              forsome (p : List Utf8), l = p ++ r).
  {
    intro g.
    match &g with | | g' by IH | g' by IH end per Nat.Fast.induction.
    - intros R h.
      ipso (&step &R &h).
    - intros R h.
      ipso (&IH (read.iterate &g' &R) (&IH &R &h)).
    - intros R h.
      ipso (&step (read.iterate &g' (read.iterate &g' &R)) (&IH (read.iterate &g' &R) (&IH &R &h))).
  }
  intro f.
  ipso (&iteration &f read.exhausted &base).
Qed.

Module opening. (* Json.reading.value.opening *)

(* After the opening bracket of an array that holds [v] first, nothing but
 * its elements is left to read, whatever [v] is.
 *)
(* Json.reading.value.opening.array *)
Lemma array
  : forall (v : Json) (Y : List Utf8) (n : Nat.Fast),
      read.value (++ n)%nat_fast
        (Utf8.OneByte 0x5b%byte I :: (Utf8.String.convert.into.list (generator.utf8.string v) ++ Y))
      = Result.map (Product.map.first Json.Array)
          (read.elements n (Utf8.String.convert.into.list (generator.utf8.string v) ++ Y)).
Proof.
  intros v Y n.
  leibniz
    (reading.value.unfolding &n
      (Utf8.OneByte 0x5b%byte I
        :: (Utf8.String.convert.into.list (generator.utf8.string &v) ++ &Y)))
    in |- *.
  match &v with | | b | m x | s | l | l end.
  - ipso (Identity.reflexivity _).
  - match &b with | | end; ipso (Identity.reflexivity _).
  - match &m with | p | | p end.
    + match &x with | q | | q end; ipso (Identity.reflexivity _).
    + match &x with | q | | q end; ipso (Identity.reflexivity _).
    + let proof positive := Nat.Fast.dec.leading.positivity &p.
      match &x with | q | | q end;
        simpl in |- *;
        match (Nat.Fast.convert.into.dec &p) with | | d | d | d | d | d | d | d | d | d | d end.
      * ex &positive quodlibet.
      * ex &positive quodlibet.
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ex &positive quodlibet.
      * ex &positive quodlibet.
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ex &positive quodlibet.
      * ex &positive quodlibet.
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - match &l with | | a l' end; ipso (Identity.reflexivity _).
  - match &l with | | a l' end.
    + ipso (Identity.reflexivity _).
    + match &a with | k w end.
      ipso (Identity.reflexivity _).
Qed.

(* Json.reading.value.opening.object *)
Lemma object
  : forall (n : Nat.Fast) (X : List Utf8),
      read.value (++ n)%nat_fast (Utf8.OneByte 0x7b%byte I :: """"%utf8c :: X)
      = Result.map (Product.map.first Json.Object) (read.members n (""""%utf8c :: X)).
Proof.
  intros n X.
  leibniz (reading.value.unfolding &n (Utf8.OneByte 0x7b%byte I :: """"%utf8c :: &X)) in |- *.
  ipso (Identity.reflexivity _).
Qed.

End opening. (* Json.reading.value.opening *)

(* A number is read by [read.number], whatever its first character. *)
(* Json.reading.value.number *)
Lemma number
  : forall (m : Bin.Signed) (x : Bin.Signed) (f : Nat.Fast) (l : List Utf8),
      read.value (fuel f (Utf8.String.convert.into.list (generator.utf8.string (Json.Number m x)) ++ l))
        (Utf8.String.convert.into.list (generator.utf8.string (Json.Number m x)) ++ l)
      = match read.number (Utf8.String.convert.into.list (generator.utf8.string (Json.Number m x)) ++ l) with
        | Result.Error e => Result.Error e
        | Result.Ok (Product.introduction (Product.introduction m' x') r) =>
            Result.Ok (Json.Number m' x', r)%prod
        end.
Proof.
  intros m x f l.
  match
    (fuel.decomposition
      (fuel &f (Utf8.String.convert.into.list (generator.utf8.string (Json.Number &m &x)) ++ &l))
      read.exhausted)
  with | introduction R e end.
  simpl read.value in |- *.
  leibniz &e in |- *.
  rm &e.
  match &m with | p | | p end.
  - match &x with | q | | q end; ipso (Identity.reflexivity _).
  - match &x with | q | | q end; ipso (Identity.reflexivity _).
  - let proof positive := Nat.Fast.dec.leading.positivity &p.
    match &x with | q | | q end;
      simpl in |- *;
      match (Nat.Fast.convert.into.dec &p) with | | d | d | d | d | d | d | d | d | d | d end.
    + ex &positive quodlibet.
    + ex &positive quodlibet.
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ex &positive quodlibet.
    + ex &positive quodlibet.
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ex &positive quodlibet.
    + ex &positive quodlibet.
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
Qed.

(* [read.value] reads back every value [generator.utf8.string] writes, on
 * any fuel from [fuel 1] on, when no digit, point or exponent follows the
 * text.
 *)
(* Json.reading.value.inversion *)
Theorem inversion
  : forall (v : Json) (f : Nat.Fast) (l : List Utf8),
      read.digits l = (Literal.DEC.Unsigned.End, l)%prod ->
      read.fraction l = Result.Ok (None, l)%prod ->
      read.exponent l = Result.Ok (Bin.Signed.Zero, l)%prod ->
      read.value (fuel f (Utf8.String.convert.into.list (generator.utf8.string v) ++ l))
        (Utf8.String.convert.into.list (generator.utf8.string v) ++ l)
      = Result.Ok (v, l)%prod.
Proof.
  intro v.
  match &v with | | b | m x | s | vs all | ms all end per Json.induction.
  - intros f l hd hf he.
    match
      (fuel.decomposition
        (fuel &f (Utf8.String.convert.into.list (generator.utf8.string Json.Null) ++ &l))
        read.exhausted)
    with | introduction R e end.
    simpl read.value in |- *.
    leibniz &e in |- *.
    ipso (Identity.reflexivity _).
  - intros f l hd hf he.
    match
      (fuel.decomposition
        (fuel &f (Utf8.String.convert.into.list (generator.utf8.string (Json.Boolean &b)) ++ &l))
        read.exhausted)
    with | introduction R e end.
    simpl read.value in |- *.
    leibniz &e in |- *.
    rm &e.
    match &b with | | end; ipso (Identity.reflexivity _).
  - intros f l hd hf he.
    leibniz (reading.value.number &m &x &f &l), (reading.number.inversion &m &x &l &hd &hf &he)
      in |- *.
    ipso (Identity.reflexivity _).
  - intros f l hd hf he.
    lemma string
      : read.value
          (fuel &f (Utf8.String.convert.into.list (generator.utf8.string (Json.String &s)) ++ &l))
          (Utf8.String.convert.into.list (generator.utf8.string (Json.String &s)) ++ &l)
        = Result.map (Product.map.first Json.String)
            (read.string (Utf8.String.convert.into.list (quote &s) ++ &l)).
    {
      match
        (fuel.decomposition
          (fuel &f (Utf8.String.convert.into.list (generator.utf8.string (Json.String &s)) ++ &l))
          read.exhausted)
      with | introduction R e end.
      simpl read.value in |- *.
      leibniz &e in |- *.
      ipso (Identity.reflexivity _).
    }
    leibniz &string, (reading.string.inversion &s &l) in |- *.
    ipso (Identity.reflexivity _).
  - intros f l hd hf he.
    match &vs with | | a vs' end.
    + match
        (fuel.decomposition
          (fuel &f (Utf8.String.convert.into.list (generator.utf8.string (Json.Array [])) ++ &l))
          read.exhausted)
      with | introduction R e end.
      simpl read.value in |- *.
      leibniz &e in |- *.
      ipso (Identity.reflexivity _).
    + match &all with | Pa all' end.
      match (Utf8.String.convert.into.list (generator.utf8.string (Json.Array (&a :: &vs'))) ++ &l) with
      | | c X end |- H.
      * simpl in &H.
        ex &H quodlibet.
      * let proof H0 := &H.
        simpl in &H.
        match (List.cons.injectivity &H) with | ec eX end.
        leibniz <- &ec in &H0 |- *.
        leibniz (fuel.unfolding &f (Utf8.OneByte 0x5b%byte I) &X) in |- *.
        let proof eA
          : forsome (Y : List Utf8), &X = Utf8.String.convert.into.list (generator.utf8.string &a) ++ Y
          := Exists.introduction _ (trans (symm &eX), (List.concatenation.associativity _ _ _)).
        match &eA with | introduction Y eY end.
        leibniz &eY in |- *.
        leibniz
          (reading.value.opening.array &a &Y
            (++
              (fuel &f (Utf8.String.convert.into.list (generator.utf8.string &a) ++ &Y)))%nat_fast)
          in |- *.
        leibniz <- &eY in |- *.
        leibniz (reading.elements.inversion &vs' &all' &a &Pa &f &l &X &H0) in |- *.
        ipso (Identity.reflexivity _).
  - intros f l hd hf he.
    match &ms with | | p ms' end.
    + match
        (fuel.decomposition
          (fuel &f (Utf8.String.convert.into.list (generator.utf8.string (Json.Object [])) ++ &l))
          read.exhausted)
      with | introduction R e end.
      simpl read.value in |- *.
      leibniz &e in |- *.
      ipso (Identity.reflexivity _).
    + match &p with | n w end.
      match &all with | Pw all' end.
      match (Utf8.String.convert.into.list (generator.utf8.string (Json.Object ((&n, &w)%prod :: &ms'))) ++ &l)
      with | | c X end |- H.
      * simpl in &H.
        ex &H quodlibet.
      * let proof H0 := &H.
        simpl in &H.
        match (List.cons.injectivity &H) with | ec eX end.
        leibniz <- &ec in &H0 |- *.
        match &X with | | x X1 end.
        -- ex &eX quodlibet.
        -- match (List.cons.injectivity &eX) with | ex _ end.
          leibniz <- &ex in &H0 |- *.
          leibniz (fuel.unfolding &f (Utf8.OneByte 0x7b%byte I) (""""%utf8c :: &X1)) in |- *.
          leibniz
            (reading.value.opening.object (++ (fuel &f (""""%utf8c :: &X1)))%nat_fast &X1)
            in |- *.
          leibniz
            (reading.members.inversion &ms' &all' &n &w &Pw &f &l (""""%utf8c :: &X1) &H0)
            in |- *.
          ipso (Identity.reflexivity _).
Qed.

(* Each reader gives one answer on every fuel from [fuel 1 s] on; the
 * three hold together, each reader calling the others on a suffix.
 *)
Module invariance. (* Json.reading.value.invariance *)

(* Json.reading.value.invariance.value *)
Lemma value
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (f : Nat.Fast) (g : Nat.Fast),
          read.value (fuel f s) s = read.value (fuel g s) s)
        /\ (forall (f : Nat.Fast) (g : Nat.Fast),
              read.elements (++ (fuel f s))%nat_fast s
              = read.elements (++ (fuel g s))%nat_fast s)
        /\ (forall (f : Nat.Fast) (g : Nat.Fast),
              read.members (++ (fuel f s))%nat_fast s
              = read.members (++ (fuel g s))%nat_fast s)) ->
      forall (f : Nat.Fast) (g : Nat.Fast),
        read.value (fuel f (c0 :: l0)) (c0 :: l0)
        = read.value (fuel g (c0 :: l0)) (c0 :: l0).
Proof.
  intros c0 l0 IH f g.
  leibniz (fuel.unfolding &f &c0 &l0), (fuel.unfolding &g &c0 &l0) in |- *.
  leibniz
    (reading.value.unfolding (++ (fuel &f &l0))%nat_fast (&c0 :: &l0)),
    (reading.value.unfolding (++ (fuel &g &l0))%nat_fast (&c0 :: &l0))
    in |- *.
  let proof w := reading.whitespace.consumption (&c0 :: &l0).
  match (List.drop.while test.whitespace (&c0 :: &l0)) with | | c r end.
  - quod idem est.
  - match (List.concatenation.suffix.descent &c0 &l0 &c &r &w) with | introduction q0 e0 end.
    match (&IH &r (Exists.introduction &q0 &e0)) with | _ EM end.
    match &EM with | E M end.
    leibniz &e0 in |- *.
    leibniz (fuel.concatenation &f &q0 &r), (fuel.concatenation &g &q0 &r) in |- *.
    leibniz (&E (fuel &f &q0) (fuel &g &q0)) in |- *.
    leibniz (&M (fuel &f &q0) (fuel &g &q0)) in |- *.
    quod idem est.
Qed.

(* Json.reading.value.invariance.elements *)
Lemma elements
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (f : Nat.Fast) (g : Nat.Fast),
          read.value (fuel f s) s = read.value (fuel g s) s)
        /\ (forall (f : Nat.Fast) (g : Nat.Fast),
              read.elements (++ (fuel f s))%nat_fast s
              = read.elements (++ (fuel g s))%nat_fast s)
        /\ (forall (f : Nat.Fast) (g : Nat.Fast),
              read.members (++ (fuel f s))%nat_fast s
              = read.members (++ (fuel g s))%nat_fast s)) ->
      forall (f : Nat.Fast) (g : Nat.Fast),
        read.elements (++ (fuel f (c0 :: l0)))%nat_fast (c0 :: l0)
        = read.elements (++ (fuel g (c0 :: l0)))%nat_fast (c0 :: l0).
Proof.
  intros c0 l0 IH f g.
  leibniz
    (reading.elements.unfolding (fuel &f (&c0 :: &l0)) (&c0 :: &l0)),
    (reading.elements.unfolding (fuel &g (&c0 :: &l0)) (&c0 :: &l0))
    in |- *.
  leibniz (reading.value.invariance.value &c0 &l0 &IH &g &f) in |- *.
  match (read.value (fuel &f (&c0 :: &l0)) (&c0 :: &l0)) with
  | q | e end |- Ev.
  - match &q with | v r end.
    match (reading.value.consumption (fuel &f (&c0 :: &l0))) with | CV _ end.
    let proof cv := &CV (&c0 :: &l0) &v &r &Ev.
    let proof w := reading.whitespace.consumption &r.
    match (List.drop.while test.whitespace &r) with | | c r' end.
    + quod idem est.
    + match
        (List.concatenation.suffix.descent &c0 &l0 &c &r'
          (List.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &cv &w))
      with | introduction q0 e0 end.
      match (&IH &r' (Exists.introduction &q0 &e0)) with | _ EM end.
      match &EM with | E _ end.
      leibniz (fuel.unfolding &f &c0 &l0), (fuel.unfolding &g &c0 &l0), &e0 in |- *.
      leibniz (fuel.concatenation &f &q0 &r'), (fuel.concatenation &g &q0 &r') in |- *.
      leibniz <- (fuel.successor (fuel &f &q0) &r') in |- *.
      leibniz <- (fuel.successor (fuel &g &q0) &r') in |- *.
      leibniz (&E (++ (fuel &f &q0))%nat_fast (++ (fuel &g &q0))%nat_fast) in |- *.
      quod idem est.
  - quod idem est.
Qed.

(* Json.reading.value.invariance.members *)
Lemma members
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (f : Nat.Fast) (g : Nat.Fast),
          read.value (fuel f s) s = read.value (fuel g s) s)
        /\ (forall (f : Nat.Fast) (g : Nat.Fast),
              read.elements (++ (fuel f s))%nat_fast s
              = read.elements (++ (fuel g s))%nat_fast s)
        /\ (forall (f : Nat.Fast) (g : Nat.Fast),
              read.members (++ (fuel f s))%nat_fast s
              = read.members (++ (fuel g s))%nat_fast s)) ->
      forall (f : Nat.Fast) (g : Nat.Fast),
        read.members (++ (fuel f (c0 :: l0)))%nat_fast (c0 :: l0)
        = read.members (++ (fuel g (c0 :: l0)))%nat_fast (c0 :: l0).
Proof.
  intros c0 l0 IH f g.
  leibniz
    (reading.members.unfolding (fuel &f (&c0 :: &l0)) (&c0 :: &l0)),
    (reading.members.unfolding (fuel &g (&c0 :: &l0)) (&c0 :: &l0))
    in |- *.
  let proof w := reading.whitespace.consumption (&c0 :: &l0).
  match (read.string (List.drop.while test.whitespace (&c0 :: &l0))) with | q | e end |- Es.
  - match &q with | n r end.
    let proof a0
      := List.concatenation.suffix.transitivity (&c0 :: &l0) (List.drop.while test.whitespace (&c0 :: &l0)) &r
          &w (reading.string.consumption (List.drop.while test.whitespace (&c0 :: &l0)) &n &r &Es).
    let proof w0 := reading.whitespace.consumption &r.
    match (List.drop.while test.whitespace &r) with | | c r' end.
    + quod idem est.
    + match
        (List.concatenation.suffix.descent &c0 &l0 &c &r'
          (List.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &a0 &w0))
      with | introduction q0 e0 end.
      match (&IH &r' (Exists.introduction &q0 &e0)) with | V _ end.
      leibniz (fuel.unfolding &f &c0 &l0), (fuel.unfolding &g &c0 &l0), &e0 in |- *.
      leibniz (fuel.concatenation &f &q0 &r'), (fuel.concatenation &g &q0 &r') in |- *.
      leibniz <- (fuel.successor (fuel &f &q0) &r') in |- *.
      leibniz <- (fuel.successor (fuel &g &q0) &r') in |- *.
      leibniz <- (fuel.successor (++ (fuel &f &q0))%nat_fast &r') in |- *.
      leibniz <- (fuel.successor (++ (fuel &g &q0))%nat_fast &r') in |- *.
      leibniz
        (&V (++ (++ (fuel &g &q0)))%nat_fast
          (++ (++ (fuel &f &q0)))%nat_fast)
        in |- *.
      match
        (read.value (fuel (++ (++ (fuel &f &q0)))%nat_fast &r')
          &r')
      with | q' | e end |- Ev.
      * match &q' with | v r2 end.
        match (reading.value.consumption
                (fuel (++ (++ (fuel &f &q0)))%nat_fast &r'))
        with | CV _ end.
        let proof cv := &CV &r' &v &r2 &Ev.
        let proof w2 := reading.whitespace.consumption &r2.
        match (List.drop.while test.whitespace &r2) with | | d r3 end.
        -- quod idem est.
        -- match (List.concatenation.suffix.transitivity &r' &r2 (&d :: &r3) &cv &w2) with
          | introduction q1 e1 end.
          let proof below
            := List.concatenation.suffix.transitivity &l0 &r' &r3
                  (Exists.introduction &q0 &e0)
                  (List.concatenation.suffix.transitivity &r' (&d :: &r3) &r3
                    (Exists.introduction &q1 &e1)
                    (Exists.introduction (&d :: []) (Identity.reflexivity _))).
          match (&IH &r3 &below) with | _ EM end.
          match &EM with | _ M end.
          leibniz &e1 in |- *.
          leibniz
            (fuel.concatenation (++ (++ (fuel &f &q0)))%nat_fast &q1
                (&d :: &r3)),
            (fuel.concatenation (++ (++ (fuel &g &q0)))%nat_fast &q1
                (&d :: &r3))
            in |- *.
          leibniz
            (fuel.unfolding (fuel (++ (++ (fuel &f &q0)))%nat_fast &q1)
                &d &r3),
            (fuel.unfolding (fuel (++ (++ (fuel &g &q0)))%nat_fast &q1)
                &d &r3)
            in |- *.
          leibniz
            <- (fuel.successor
                  (fuel (++ (++ (fuel &f &q0)))%nat_fast &q1) &r3),
            <- (fuel.successor
                  (fuel (++ (++ (fuel &g &q0)))%nat_fast &q1) &r3)
            in |- *.
          leibniz
            (&M
              (++
                (fuel (++ (++ (fuel &f &q0)))%nat_fast &q1))%nat_fast
              (++
                (fuel (++ (++ (fuel &g &q0)))%nat_fast &q1))%nat_fast)
            in |- *.
          quod idem est.
      * quod idem est.
  - quod idem est.
Qed.

End invariance. (* Json.reading.value.invariance *)

(* Json.reading.value.invariance *)
Lemma invariance
  : forall (l : List Utf8) (s : List Utf8), (forsome (q : List Utf8), l = q ++ s) ->
      (forall (f : Nat.Fast) (g : Nat.Fast),
        read.value (fuel f s) s = read.value (fuel g s) s)
      /\ (forall (f : Nat.Fast) (g : Nat.Fast),
            read.elements (++ (fuel f s))%nat_fast s
            = read.elements (++ (fuel g s))%nat_fast s)
      /\ (forall (f : Nat.Fast) (g : Nat.Fast),
            read.members (++ (fuel f s))%nat_fast s
            = read.members (++ (fuel g s))%nat_fast s).
Proof.
  intro l.
  match &l with | | c0 l0 by IH end per List.induction.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + simpl in &e.
      leibniz <- &e in |- *.
      divide et impera.
      * intros f g.
        match (fuel.decomposition (fuel &f []) read.exhausted) with | introduction R d end.
        match (fuel.decomposition (fuel &g []) read.exhausted) with | introduction R' d' end.
        simpl read.value in |- *.
        leibniz &d, &d' in |- *.
        simpl in |- *.
        quod idem est.
      * divide et impera.
        -- intros f g.
          leibniz
            (reading.elements.unfolding (fuel &f []) []),
            (reading.elements.unfolding (fuel &g []) [])
            in |- *.
          match (fuel.decomposition (fuel &f []) read.exhausted) with | introduction R d end.
          match (fuel.decomposition (fuel &g []) read.exhausted) with | introduction R' d' end.
          simpl read.value in |- *.
          leibniz &d, &d' in |- *.
          simpl in |- *.
          quod idem est.
        -- intros f g.
          leibniz
            (reading.members.unfolding (fuel &f []) []),
            (reading.members.unfolding (fuel &g []) [])
            in |- *.
          simpl in |- *.
          quod idem est.
    + simpl in &e.
      ex &e quodlibet.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + simpl in &e.
      leibniz <- &e in |- *.
      divide et impera.
      * ipso (reading.value.invariance.value &c0 &l0 &IH).
      * divide et impera.
        -- ipso (reading.value.invariance.elements &c0 &l0 &IH).
        -- ipso (reading.value.invariance.members &c0 &l0 &IH).
    + simpl in &e.
      match (List.cons.injectivity &e) with | _ e' end.
      ipso (&IH &s (Exists.introduction &q' &e')).
Qed.

(* Every fuel from [fuel 1 l] on gives the answer that one gives, so a
 * text it refuses is refused on any fuel.
 *)
(* Json.reading.value.sufficiency *)
Theorem sufficiency
  : forall (f : Nat.Fast) (l : List Utf8),
      read.value (fuel f l) l = read.value (fuel 1%nat_fast l) l.
Proof.
  intros f l.
  match (reading.value.invariance &l &l (Exists.introduction [] (Identity.reflexivity _))) with
  | V _ end.
  ipso (&V &f 1%nat_fast).
Qed.

(* None of the three readers refuses for want of fuel on a fuel of
 * [fuel], each calling the others on a suffix.
 *)
Module inexhaustibility. (* Json.reading.value.inexhaustibility *)

(* Json.reading.value.inexhaustibility.value *)
Lemma value
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (f : Nat.Fast) (r : List Utf8),
          ~ (read.value (fuel f s) s
            = Result.Error (Error.OutOfFuel, r)%prod))
        /\ (forall (f : Nat.Fast) (r : List Utf8),
              ~ (read.elements (++ (fuel f s))%nat_fast s
                = Result.Error (Error.OutOfFuel, r)%prod))
        /\ (forall (f : Nat.Fast) (r : List Utf8),
              ~ (read.members (++ (fuel f s))%nat_fast s
                = Result.Error (Error.OutOfFuel, r)%prod))) ->
      forall (f : Nat.Fast) (r : List Utf8),
        ~ (read.value (fuel f (c0 :: l0)) (c0 :: l0)
          = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros c0 l0 IH f r e.
  leibniz (fuel.unfolding &f &c0 &l0) in &e.
  leibniz (reading.value.unfolding (++ (fuel &f &l0))%nat_fast (&c0 :: &l0)) in &e.
  let proof w := reading.whitespace.consumption (&c0 :: &l0).
  match (List.drop.while test.whitespace (&c0 :: &l0)) with | | c r0 end.
  - ex (refusal.reason &e) quodlibet.
  - match (List.concatenation.suffix.descent &c0 &l0 &c &r0 &w) with | introduction q0 e0 end.
    match (&IH &r0 (Exists.introduction &q0 &e0)) with | _ EM end.
    match &EM with | E M end.
    leibniz &e0 in &e.
    leibniz (fuel.concatenation &f &q0 &r0) in &e.
    match (Utf8.test.code.unit &c 0x5b%byte) with | | end.
    + match (List.drop.while test.whitespace &r0) with | | d r1 end.
      * ex (refusal.reason &e) quodlibet.
      * match (Utf8.test.code.unit &d 0x5d%byte) with | | end.
        -- ex &e quodlibet.
        -- match (read.elements (++ (fuel (fuel &f &q0) &r0))%nat_fast &r0)
          with | q | g end |- Ee.
          ++ simpl in &e.
            ex &e quodlibet.
          ++ simpl in &e.
            leibniz (Result.error.injectivity &e) in &Ee.
            ipso (&E (fuel &f &q0) &r &Ee).
    + match (Utf8.test.code.unit &c 0x7b%byte) with | | end.
      * match (List.drop.while test.whitespace &r0) with | | d r1 end.
        -- ex (refusal.reason &e) quodlibet.
        -- match (Utf8.test.code.unit &d 0x7d%byte) with | | end.
          ++ ex &e quodlibet.
          ++ match (read.members (++ (fuel (fuel &f &q0) &r0))%nat_fast &r0)
            with | q | g end |- Em.
            ** simpl in &e.
              ex &e quodlibet.
            ** simpl in &e.
              leibniz (Result.error.injectivity &e) in &Em.
              ipso (&M (fuel &f &q0) &r &Em).
      * ipso (reading.primitive.inexhaustibility (&c :: &r0) &r &e).
Qed.

(* Json.reading.value.inexhaustibility.elements *)
Lemma elements
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (f : Nat.Fast) (r : List Utf8),
          ~ (read.value (fuel f s) s
            = Result.Error (Error.OutOfFuel, r)%prod))
        /\ (forall (f : Nat.Fast) (r : List Utf8),
              ~ (read.elements (++ (fuel f s))%nat_fast s
                = Result.Error (Error.OutOfFuel, r)%prod))
        /\ (forall (f : Nat.Fast) (r : List Utf8),
              ~ (read.members (++ (fuel f s))%nat_fast s
                = Result.Error (Error.OutOfFuel, r)%prod))) ->
      forall (f : Nat.Fast) (r : List Utf8),
        ~ (read.elements (++ (fuel f (c0 :: l0)))%nat_fast (c0 :: l0)
          = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros c0 l0 IH f r e.
  leibniz (reading.elements.unfolding (fuel &f (&c0 :: &l0)) (&c0 :: &l0)) in &e.
  match (read.value (fuel &f (&c0 :: &l0)) (&c0 :: &l0)) with | q | g end |- Ev.
  - match &q with | v r0 end.
    match (reading.value.consumption (fuel &f (&c0 :: &l0))) with | CV _ end.
    let proof cv := &CV (&c0 :: &l0) &v &r0 &Ev.
    let proof w := reading.whitespace.consumption &r0.
    match (List.drop.while test.whitespace &r0) with | | c r' end.
    + ex (refusal.reason &e) quodlibet.
    + match (Utf8.test.code.unit &c 0x2c%byte) with | | end.
      * match
          (List.concatenation.suffix.descent &c0 &l0 &c &r'
            (List.concatenation.suffix.transitivity (&c0 :: &l0) &r0 (&c :: &r') &cv &w))
        with | introduction q0 e0 end.
        match (&IH &r' (Exists.introduction &q0 &e0)) with | _ EM end.
        match &EM with | E _ end.
        leibniz (fuel.unfolding &f &c0 &l0), &e0 in &e.
        leibniz (fuel.concatenation &f &q0 &r') in &e.
        leibniz <- (fuel.successor (fuel &f &q0) &r') in &e.
        match
          (read.elements (++ (fuel (++ (fuel &f &q0))%nat_fast &r'))%nat_fast
            &r')
        with | q' | g end |- Ee.
        -- simpl in &e.
          ex &e quodlibet.
        -- simpl in &e.
          leibniz (Result.error.injectivity &e) in &Ee.
          ipso (&E (++ (fuel &f &q0))%nat_fast &r &Ee).
      * match (Utf8.test.code.unit &c 0x5d%byte) with | | end.
        -- ex &e quodlibet.
        -- ex (refusal.reason &e) quodlibet.
  - leibniz (Result.error.injectivity &e) in &Ev.
    ipso (reading.value.inexhaustibility.value &c0 &l0 &IH &f &r &Ev).
Qed.

(* Json.reading.value.inexhaustibility.members *)
Lemma members
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (f : Nat.Fast) (r : List Utf8),
          ~ (read.value (fuel f s) s
            = Result.Error (Error.OutOfFuel, r)%prod))
        /\ (forall (f : Nat.Fast) (r : List Utf8),
              ~ (read.elements (++ (fuel f s))%nat_fast s
                = Result.Error (Error.OutOfFuel, r)%prod))
        /\ (forall (f : Nat.Fast) (r : List Utf8),
              ~ (read.members (++ (fuel f s))%nat_fast s
                = Result.Error (Error.OutOfFuel, r)%prod))) ->
      forall (f : Nat.Fast) (r : List Utf8),
        ~ (read.members (++ (fuel f (c0 :: l0)))%nat_fast (c0 :: l0)
          = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros c0 l0 IH f r e.
  leibniz (reading.members.unfolding (fuel &f (&c0 :: &l0)) (&c0 :: &l0)) in &e.
  let proof w := reading.whitespace.consumption (&c0 :: &l0).
  match (read.string (List.drop.while test.whitespace (&c0 :: &l0))) with | q | g end |- Es.
  - match &q with | n r0 end.
    let proof a0
      := List.concatenation.suffix.transitivity (&c0 :: &l0) (List.drop.while test.whitespace (&c0 :: &l0)) &r0
          &w (reading.string.consumption (List.drop.while test.whitespace (&c0 :: &l0)) &n &r0 &Es).
    let proof w0 := reading.whitespace.consumption &r0.
    match (List.drop.while test.whitespace &r0) with | | c r' end.
    + ex (refusal.reason &e) quodlibet.
    + match (Utf8.test.code.unit &c 0x3a%byte) with | | end.
      * match
          (List.concatenation.suffix.descent &c0 &l0 &c &r'
            (List.concatenation.suffix.transitivity (&c0 :: &l0) &r0 (&c :: &r') &a0 &w0))
        with | introduction q0 e0 end.
        match (&IH &r' (Exists.introduction &q0 &e0)) with | V _ end.
        leibniz (fuel.unfolding &f &c0 &l0), &e0 in &e.
        leibniz (fuel.concatenation &f &q0 &r') in &e.
        leibniz <- (fuel.successor (fuel &f &q0) &r') in &e.
        leibniz <- (fuel.successor (++ (fuel &f &q0))%nat_fast &r') in &e.
        match
          (read.value (fuel (++ (++ (fuel &f &q0)))%nat_fast &r')
            &r')
        with | q' | g end |- Ev.
        -- match &q' with | v r2 end.
          match
            (reading.value.consumption
              (fuel (++ (++ (fuel &f &q0)))%nat_fast &r'))
          with | CV _ end.
          let proof cv := &CV &r' &v &r2 &Ev.
          let proof w2 := reading.whitespace.consumption &r2.
          match (List.drop.while test.whitespace &r2) with | | d r3 end.
          ++ ex (refusal.reason &e) quodlibet.
          ++ match (Utf8.test.code.unit &d 0x2c%byte) with | | end.
            ** match (List.concatenation.suffix.transitivity &r' &r2 (&d :: &r3) &cv &w2) with
              | introduction q1 e1 end.
              let proof below
                := List.concatenation.suffix.transitivity &l0 &r' &r3
                    (Exists.introduction &q0 &e0)
                    (List.concatenation.suffix.transitivity &r' (&d :: &r3) &r3
                      (Exists.introduction &q1 &e1)
                      (Exists.introduction (&d :: []) (Identity.reflexivity _))).
              match (&IH &r3 &below) with | _ EM end.
              match &EM with | _ M end.
              leibniz &e1 in &e.
              leibniz
                (fuel.concatenation (++ (++ (fuel &f &q0)))%nat_fast &q1
                  (&d :: &r3))
                in &e.
              leibniz
                (fuel.unfolding (fuel (++ (++ (fuel &f &q0)))%nat_fast &q1)
                  &d &r3)
                in &e.
              leibniz
                <- (fuel.successor
                    (fuel (++ (++ (fuel &f &q0)))%nat_fast &q1) &r3)
                in &e.
              match
                (read.members
                  (++
                    (fuel
                      (++
                        (fuel (++ (++ (fuel &f &q0)))%nat_fast &q1))%nat_fast
                      &r3))%nat_fast
                  &r3)
              with | q'' | g end |- Em.
              --- simpl in &e.
                ex &e quodlibet.
              --- simpl in &e.
                leibniz (Result.error.injectivity &e) in &Em.
                ipso
                  (&M
                    (++
                      (fuel (++ (++ (fuel &f &q0)))%nat_fast &q1))%nat_fast
                    &r &Em).
            ** match (Utf8.test.code.unit &d 0x7d%byte) with | | end.
              --- ex &e quodlibet.
              --- ex (refusal.reason &e) quodlibet.
        -- leibniz (Result.error.injectivity &e) in &Ev.
          ipso (&V (++ (++ (fuel &f &q0)))%nat_fast &r &Ev).
      * ex (refusal.reason &e) quodlibet.
  - leibniz (Result.error.injectivity &e) in &Es.
    ipso (reading.string.inexhaustibility (List.drop.while test.whitespace (&c0 :: &l0)) &r &Es).
Qed.

End inexhaustibility. (* Json.reading.value.inexhaustibility *)

(* Json.reading.value.inexhaustibility *)
Lemma inexhaustibility
  : forall (l : List Utf8) (s : List Utf8), (forsome (q : List Utf8), l = q ++ s) ->
      (forall (f : Nat.Fast) (r : List Utf8),
        ~ (read.value (fuel f s) s
          = Result.Error (Error.OutOfFuel, r)%prod))
      /\ (forall (f : Nat.Fast) (r : List Utf8),
            ~ (read.elements (++ (fuel f s))%nat_fast s
              = Result.Error (Error.OutOfFuel, r)%prod))
      /\ (forall (f : Nat.Fast) (r : List Utf8),
            ~ (read.members (++ (fuel f s))%nat_fast s
              = Result.Error (Error.OutOfFuel, r)%prod)).
Proof.
  intro l.
  match &l with | | c0 l0 by IH end per List.induction.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + simpl in &e.
      leibniz <- &e in |- *.
      divide et impera.
      * intros f r e'.
        match (fuel.decomposition (fuel &f []) read.exhausted) with | introduction R d end.
        simpl read.value in &e'.
        leibniz &d in &e'.
        simpl in &e'.
        ex (refusal.reason &e') quodlibet.
      * divide et impera.
        -- intros f r e'.
          leibniz (reading.elements.unfolding (fuel &f []) []) in &e'.
          match (fuel.decomposition (fuel &f []) read.exhausted) with | introduction R d end.
          simpl read.value in &e'.
          leibniz &d in &e'.
          simpl in &e'.
          ex (refusal.reason &e') quodlibet.
        -- intros f r e'.
          leibniz (reading.members.unfolding (fuel &f []) []) in &e'.
          simpl in &e'.
          ex (refusal.reason &e') quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + simpl in &e.
      leibniz <- &e in |- *.
      divide et impera.
      * ipso (reading.value.inexhaustibility.value &c0 &l0 &IH).
      * divide et impera.
        -- ipso (reading.value.inexhaustibility.elements &c0 &l0 &IH).
        -- ipso (reading.value.inexhaustibility.members &c0 &l0 &IH).
    + simpl in &e.
      match (List.cons.injectivity &e) with | _ e' end.
      ipso (&IH &s (Exists.introduction &q' &e')).
Qed.

End value. (* Json.reading.value *)

End reading. (* Json.reading *)

(* Reading without fuel. The three readers become one descent, on which of
 * them runs and on what: [Coproduct.left l] reads a value of [l],
 * [Coproduct.right (Coproduct.left l)] the elements after an opening bracket,
 * [Coproduct.right (Coproduct.right l)] the members after an opening brace.
 * A call is measured by twice the length of its list, and one more for the
 * elements, which read their first value on the same list. Each answer comes
 * with the evidence that what follows it is a suffix of [l], which is what
 * lets the next call descend; the readers stand after the laws that evidence
 * is taken from.
 *)

Local Abbreviation Key := (Coproduct (List Utf8) (Coproduct (List Utf8) (List Utf8))).

(* What follows the answer [q] of a reader given [l] is a suffix of [l]. *)
(* Json.Suffix *)
(* [forall {A : Type}, List Utf8 -> Result (A * List Utf8) (Error * List Utf8) -> Prop] *)
Definition Suffix := fun {A : Type} (l : List Utf8)
    (q : Result (A * List Utf8) (Error * List Utf8)) .
  forall (v : A) (r : List Utf8),
    q = Result.Ok (v, r)%prod -> forsome (p : List Utf8), l = p ++ r.

(* Json.measure *)
(* [Key -> Nat0] *)
Definition measure := fun (k : Key) .
  match k with
  | Coproduct.left l                    =>
      (Nat0.Fast.convert.into.nat0 (List.length l) + Nat0.Fast.convert.into.nat0 (List.length l))%n0
  | Coproduct.right (Coproduct.left l)  =>
      (++ (Nat0.Fast.convert.into.nat0 (List.length l)
           + Nat0.Fast.convert.into.nat0 (List.length l)))%n0
  | Coproduct.right (Coproduct.right l) =>
      (Nat0.Fast.convert.into.nat0 (List.length l) + Nat0.Fast.convert.into.nat0 (List.length l))%n0
  end.

(* The answer of each reader with the evidence about what follows it. *)
(* Json.Answer *)
(* [Key -> Type] *)
Definition Answer := fun (k : Key) .
  match k return Type with
  | Coproduct.left l =>
      Sigma (Result (Json * List Utf8) (Error * List Utf8)) (Suffix l)
  | Coproduct.right (Coproduct.left l) =>
      Sigma (Result (List Json * List Utf8) (Error * List Utf8)) (Suffix l)
  | Coproduct.right (Coproduct.right l) =>
      Sigma (Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8)) (Suffix l)
  end.

Module suffix. (* Json.suffix *)

(* Json.suffix.refusal *)
Lemma refusal
  : forall {A : Type} (l : List Utf8) (w : Error * List Utf8),
      @Suffix A l (Result.Error w).
Proof.
  intros A l w.
  simpl Suffix in |- *.
  intros v r e.
  ex &e quodlibet.
Qed.

(* Json.suffix.acceptance *)
Lemma acceptance
  : forall {A : Type} (l : List Utf8) (v : A) (r : List Utf8),
      (forsome (p : List Utf8), l = p ++ r) -> Suffix l (Result.Ok (v, r)%prod).
Proof.
  intros A l v r h.
  simpl Suffix in |- *.
  intros v' r' e.
  match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
  leibniz <- &er in |- *.
  ipso &h.
Qed.

(* Json.suffix.widening *)
Lemma widening
  : forall {A : Type} (l : List Utf8) (m : List Utf8)
      (q : Result (A * List Utf8) (Error * List Utf8)),
      (forsome (p : List Utf8), l = p ++ m) -> Suffix m q -> Suffix l q.
Proof.
  intros A l m q h s.
  simpl Suffix in &s |- *.
  intros v r e.
  ipso (List.concatenation.suffix.transitivity &l &m &r &h (&s &v &r &e)).
Qed.

(* Json.suffix.mapping *)
Lemma mapping
  : forall {A : Type} {B : Type} (f : A -> B) (l : List Utf8) (m : List Utf8)
      (q : Result (A * List Utf8) (Error * List Utf8)),
      (forsome (p : List Utf8), l = p ++ m) -> Suffix m q ->
      Suffix l (Result.map (Product.map.first f) q).
Proof.
  intros A B f l m q h s.
  simpl Suffix in &s |- *.
  intros v r e.
  match &q with | q' | g end.
  - match &q' with | a r0 end.
    simpl in &e.
    match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso
      (List.concatenation.suffix.transitivity &l &m &r0 &h
        (&s &a &r0 (Identity.reflexivity _))).
  - simpl in &e.
    ex &e quodlibet.
Qed.

End suffix. (* Json.suffix *)

Module measure. (* Json.measure *)

Module value. (* Json.measure.value *)

(* Json.measure.value.elements *)
Lemma elements
  : forall (l : List Utf8) (c : Utf8) (r : List Utf8),
      (forsome (p : List Utf8), l = p ++ c :: r) ->
      Induced (<)%n0 measure (Coproduct.right (Coproduct.left r)) (Coproduct.left l).
Proof.
  intros l c r h.
  let proof shorter := List.length.suffix.strictness &l &c &r &h.
  mutatis mutandis in &shorter.
  ipso (Induced.introduction (Nat0.order.doubling _ _ &shorter)).
Qed.

(* Json.measure.value.members *)
Lemma members
  : forall (l : List Utf8) (c : Utf8) (r : List Utf8),
      (forsome (p : List Utf8), l = p ++ c :: r) ->
      Induced (<)%n0 measure (Coproduct.right (Coproduct.right r)) (Coproduct.left l).
Proof.
  intros l c r h.
  let proof shorter := List.length.suffix.strictness &l &c &r &h.
  mutatis mutandis in &shorter.
  ipso
    (Induced.introduction
      (Nat0.order.strict.transitivity
        (Nat0.incrementation.order.extensivity
          (Nat0.Fast.convert.into.nat0 (List.length &r)
           + Nat0.Fast.convert.into.nat0 (List.length &r))%n0)
        (Nat0.order.doubling _ _ &shorter))).
Qed.

End value. (* Json.measure.value *)

Module elements. (* Json.measure.elements *)

(* Json.measure.elements.value *)
Lemma value
  : forall (l : List Utf8),
      Induced (<)%n0 measure (Coproduct.left l) (Coproduct.right (Coproduct.left l)).
Proof.
  intros l.
  ipso
    (Induced.introduction
      (Nat0.incrementation.order.extensivity
        (Nat0.Fast.convert.into.nat0 (List.length &l)
         + Nat0.Fast.convert.into.nat0 (List.length &l))%n0)).
Qed.

(* Json.measure.elements.elements *)
Lemma elements
  : forall (l : List Utf8) (c : Utf8) (r : List Utf8),
      (forsome (p : List Utf8), l = p ++ c :: r) ->
      Induced (<)%n0 measure
        (Coproduct.right (Coproduct.left r)) (Coproduct.right (Coproduct.left l)).
Proof.
  intros l c r h.
  let proof shorter := List.length.suffix.strictness &l &c &r &h.
  mutatis mutandis in &shorter.
  let proof double
    := Nat0.order.strict.transitivity
        (Nat0.incrementation.order.extensivity
          (Nat0.Fast.convert.into.nat0 (List.length &r)
           + Nat0.Fast.convert.into.nat0 (List.length &r))%n0)
        (Nat0.order.doubling _ _ &shorter).
  let proof raised
    := Nat0.addition.order.strict.monotonicity (Nat0.Positive Nat.One) _ _ &double.
  leibniz
    <- (Nat0.incrementation.specification
          (Nat0.Fast.convert.into.nat0 (List.length &r)
           + Nat0.Fast.convert.into.nat0 (List.length &r))%n0),
    <- (Nat0.incrementation.specification
          (Nat0.Fast.convert.into.nat0 (List.length &l)
           + Nat0.Fast.convert.into.nat0 (List.length &l))%n0)
    in &raised.
  ipso (Induced.introduction &raised).
Qed.

End elements. (* Json.measure.elements *)

Module members. (* Json.measure.members *)

(* Json.measure.members.value *)
Lemma value
  : forall (l : List Utf8) (c : Utf8) (r : List Utf8),
      (forsome (p : List Utf8), l = p ++ c :: r) ->
      Induced (<)%n0 measure (Coproduct.left r) (Coproduct.right (Coproduct.right l)).
Proof.
  intros l c r h.
  let proof shorter := List.length.suffix.strictness &l &c &r &h.
  mutatis mutandis in &shorter.
  ipso
    (Induced.introduction
      (Nat0.order.strict.transitivity
        (Nat0.incrementation.order.extensivity
          (Nat0.Fast.convert.into.nat0 (List.length &r)
           + Nat0.Fast.convert.into.nat0 (List.length &r))%n0)
        (Nat0.order.doubling _ _ &shorter))).
Qed.

(* Json.measure.members.members *)
Lemma members
  : forall (l : List Utf8) (c : Utf8) (r : List Utf8),
      (forsome (p : List Utf8), l = p ++ c :: r) ->
      Induced (<)%n0 measure
        (Coproduct.right (Coproduct.right r)) (Coproduct.right (Coproduct.right l)).
Proof.
  intros l c r h.
  let proof shorter := List.length.suffix.strictness &l &c &r &h.
  mutatis mutandis in &shorter.
  ipso
    (Induced.introduction
      (Nat0.order.strict.transitivity
        (Nat0.incrementation.order.extensivity
          (Nat0.Fast.convert.into.nat0 (List.length &r)
           + Nat0.Fast.convert.into.nat0 (List.length &r))%n0)
        (Nat0.order.doubling _ _ &shorter))).
Qed.

End members. (* Json.measure.members *)

End measure. (* Json.measure *)

Module descend. (* Json.descend *)

Module step. (* Json.descend.step *)

(* Json.descend.step.value *)
(* [forall (l : List Utf8),
 *    (forall (y : Key), Induced (<)%n0 measure y (Coproduct.left l) -> Answer y) ->
 *    Answer (Coproduct.left l)]
 *)
Definition value := fun (l : List Utf8)
    (recurse : forall (y : Key), Induced (<)%n0 measure y (Coproduct.left l) -> Answer y) .
  match List.drop.while test.whitespace l as m
    return
      (forsome (p : List Utf8), l = p ++ m) ->
      Sigma (Result (Json * List Utf8) (Error * List Utf8)) (Suffix l)
  with
  | [] =>
      fun (_ : forsome (p : List Utf8), l = p ++ []) .
        Sigma.introduction (Result.Error (Error.UnexpectedEnd, [])%prod)
          (suffix.refusal l _)
  | c :: r =>
      fun (w : forsome (p : List Utf8), l = p ++ c :: r) .
        let below := List.concatenation.suffix.transitivity l (c :: r) r w
                      (Exists.introduction (c :: []) (Identity.reflexivity _)) in
        match Utf8.test.code.unit c 0x5b%byte with
        | true =>
            match List.drop.while test.whitespace r as m
              return
                (forsome (p : List Utf8), r = p ++ m) ->
                Sigma (Result (Json * List Utf8) (Error * List Utf8)) (Suffix l)
            with
            | [] =>
                fun (_ : forsome (p : List Utf8), r = p ++ []) .
                  Sigma.introduction (Result.Error (Error.UnexpectedEnd, [])%prod)
                    (suffix.refusal l _)
            | d :: r' =>
                fun (w' : forsome (p : List Utf8), r = p ++ d :: r') .
                  match Utf8.test.code.unit d 0x5d%byte with
                  | true =>
                      Sigma.introduction (Result.Ok (Json.Array [], r')%prod)
                        (suffix.acceptance l (Json.Array []) r'
                          (List.concatenation.suffix.transitivity l (d :: r') r'
                            (List.concatenation.suffix.transitivity l r (d :: r') below w')
                            (Exists.introduction (d :: []) (Identity.reflexivity _))))
                  | false =>
                      let s := recurse (Coproduct.right (Coproduct.left r))
                                (measure.value.elements l c r w) in
                      Sigma.introduction
                        (Result.map (Product.map.first Json.Array) (Sigma.witness s))
                        (suffix.mapping Json.Array l r (Sigma.witness s) below
                          (Sigma.evidence s))
                  end
            end (reading.whitespace.consumption r)
        | false =>
            match Utf8.test.code.unit c 0x7b%byte with
            | true =>
                match List.drop.while test.whitespace r as m
                  return
                    (forsome (p : List Utf8), r = p ++ m) ->
                    Sigma (Result (Json * List Utf8) (Error * List Utf8)) (Suffix l)
                with
                | [] =>
                    fun (_ : forsome (p : List Utf8), r = p ++ []) .
                      Sigma.introduction (Result.Error (Error.UnexpectedEnd, [])%prod)
                        (suffix.refusal l _)
                | d :: r' =>
                    fun (w' : forsome (p : List Utf8), r = p ++ d :: r') .
                      match Utf8.test.code.unit d 0x7d%byte with
                      | true =>
                          Sigma.introduction (Result.Ok (Json.Object [], r')%prod)
                            (suffix.acceptance l (Json.Object []) r'
                              (List.concatenation.suffix.transitivity l (d :: r') r'
                                (List.concatenation.suffix.transitivity l r (d :: r') below w')
                                (Exists.introduction (d :: []) (Identity.reflexivity _))))
                      | false =>
                          let s := recurse (Coproduct.right (Coproduct.right r))
                                    (measure.value.members l c r w) in
                          Sigma.introduction
                            (Result.map (Product.map.first Json.Object) (Sigma.witness s))
                            (suffix.mapping Json.Object l r (Sigma.witness s) below
                              (Sigma.evidence s))
                      end
                end (reading.whitespace.consumption r)
            | false =>
                Sigma.introduction (read.primitive (c :: r))
                  (suffix.widening l (c :: r) (read.primitive (c :: r)) w
                    (reading.primitive.consumption (c :: r)))
            end
        end
  end (reading.whitespace.consumption l).

(* Json.descend.step.elements *)
(* [forall (l : List Utf8),
 *    (forall (y : Key),
 *      Induced (<)%n0 measure y (Coproduct.right (Coproduct.left l)) -> Answer y) ->
 *    Answer (Coproduct.right (Coproduct.left l))]
 *)
Definition elements := fun (l : List Utf8)
    (recurse
      : forall (y : Key),
          Induced (<)%n0 measure y (Coproduct.right (Coproduct.left l)) -> Answer y) .
  let s := recurse (Coproduct.left l) (measure.elements.value l) in
  match Sigma.witness s as q
    return
      Suffix l q -> Sigma (Result (List Json * List Utf8) (Error * List Utf8)) (Suffix l)
  with
  | Result.Error e =>
      fun (_ : Suffix l (Result.Error e)) . Sigma.introduction (Result.Error e) (suffix.refusal l e)
  | Result.Ok (Product.introduction v r) =>
      fun (h : Suffix l (Result.Ok (v, r)%prod)) .
        let hr := h v r (Identity.reflexivity _) in
        match List.drop.while test.whitespace r as m
          return
            (forsome (p : List Utf8), r = p ++ m) ->
            Sigma (Result (List Json * List Utf8) (Error * List Utf8)) (Suffix l)
        with
        | [] =>
            fun (_ : forsome (p : List Utf8), r = p ++ []) .
              Sigma.introduction (Result.Error (Error.UnexpectedEnd, [])%prod)
                (suffix.refusal l _)
        | c :: r' =>
            fun (w : forsome (p : List Utf8), r = p ++ c :: r') .
              let hc := List.concatenation.suffix.transitivity l r (c :: r') hr w in
              let below := List.concatenation.suffix.transitivity l (c :: r') r' hc
                            (Exists.introduction (c :: []) (Identity.reflexivity _)) in
              match Utf8.test.code.unit c 0x2c%byte with
              | true =>
                  let s' := recurse (Coproduct.right (Coproduct.left r'))
                              (measure.elements.elements l c r' hc) in
                  Sigma.introduction
                    (Result.map (Product.map.first (fun (vs : List Json) . v :: vs))
                      (Sigma.witness s'))
                    (suffix.mapping (fun (vs : List Json) . v :: vs) l r' (Sigma.witness s')
                      below (Sigma.evidence s'))
              | false =>
                  match Utf8.test.code.unit c 0x5d%byte with
                  | true =>
                      Sigma.introduction (Result.Ok (v :: [], r')%prod)
                        (suffix.acceptance l (v :: []) r' below)
                  | false =>
                      Sigma.introduction
                        (Result.Error (Error.UnexpectedCharacter, c :: r')%prod)
                        (suffix.refusal l _)
                  end
              end
        end (reading.whitespace.consumption r)
  end (Sigma.evidence s).

(* Json.descend.step.members *)
(* [forall (l : List Utf8),
 *    (forall (y : Key),
 *      Induced (<)%n0 measure y (Coproduct.right (Coproduct.right l)) -> Answer y) ->
 *    Answer (Coproduct.right (Coproduct.right l))]
 *)
Definition members := fun (l : List Utf8)
    (recurse
      : forall (y : Key),
          Induced (<)%n0 measure y (Coproduct.right (Coproduct.right l)) -> Answer y) .
  match read.string (List.drop.while test.whitespace l) as q
    return
      Suffix (List.drop.while test.whitespace l) q ->
      Sigma (Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8)) (Suffix l)
  with
  | Result.Error e =>
      fun (_ : Suffix (List.drop.while test.whitespace l) (Result.Error e)) .
        Sigma.introduction (Result.Error e) (suffix.refusal l e)
  | Result.Ok (Product.introduction n r) =>
      fun (h : Suffix (List.drop.while test.whitespace l) (Result.Ok (n, r)%prod)) .
        let hr := List.concatenation.suffix.transitivity l (List.drop.while test.whitespace l) r
                    (reading.whitespace.consumption l) (h n r (Identity.reflexivity _)) in
        match List.drop.while test.whitespace r as m
          return
            (forsome (p : List Utf8), r = p ++ m) ->
            Sigma (Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8)) (Suffix l)
        with
        | [] =>
            fun (_ : forsome (p : List Utf8), r = p ++ []) .
              Sigma.introduction (Result.Error (Error.UnexpectedEnd, [])%prod)
                (suffix.refusal l _)
        | c :: r' =>
            fun (w : forsome (p : List Utf8), r = p ++ c :: r') .
              let hc := List.concatenation.suffix.transitivity l r (c :: r') hr w in
              match Utf8.test.code.unit c 0x3a%byte with
              | false =>
                  Sigma.introduction
                    (Result.Error (Error.UnexpectedCharacter, c :: r')%prod)
                    (suffix.refusal l _)
              | true =>
                  let s := recurse (Coproduct.left r') (measure.members.value l c r' hc) in
                  let below := List.concatenation.suffix.transitivity l (c :: r') r' hc
                                (Exists.introduction (c :: []) (Identity.reflexivity _)) in
                  match Sigma.witness s as q
                    return
                      Suffix r' q ->
                      Sigma (Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8))
                        (Suffix l)
                  with
                  | Result.Error e =>
                      fun (_ : Suffix r' (Result.Error e)) .
                        Sigma.introduction (Result.Error e) (suffix.refusal l e)
                  | Result.Ok (Product.introduction v r'') =>
                      fun (h' : Suffix r' (Result.Ok (v, r'')%prod)) .
                        let hv := List.concatenation.suffix.transitivity l r' r'' below
                                    (h' v r'' (Identity.reflexivity _)) in
                        match List.drop.while test.whitespace r'' as m
                          return
                            (forsome (p : List Utf8), r'' = p ++ m) ->
                            Sigma
                              (Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8))
                              (Suffix l)
                        with
                        | [] =>
                            fun (_ : forsome (p : List Utf8), r'' = p ++ []) .
                              Sigma.introduction
                                (Result.Error (Error.UnexpectedEnd, [])%prod)
                                (suffix.refusal l _)
                        | d :: r''' =>
                            fun (w' : forsome (p : List Utf8), r'' = p ++ d :: r''') .
                              let hd := List.concatenation.suffix.transitivity l r'' (d :: r''')
                                          hv w' in
                              let rest := List.concatenation.suffix.transitivity l (d :: r''')
                                            r''' hd
                                            (Exists.introduction (d :: [])
                                              (Identity.reflexivity _)) in
                              match Utf8.test.code.unit d 0x2c%byte with
                              | true =>
                                  let s' := recurse (Coproduct.right (Coproduct.right r'''))
                                              (measure.members.members l d r''' hd) in
                                  Sigma.introduction
                                    (Result.map
                                      (Product.map.first
                                        (fun (ms : List (Utf8.String * Json)) . (n, v)%prod :: ms))
                                      (Sigma.witness s'))
                                    (suffix.mapping
                                      (fun (ms : List (Utf8.String * Json)) . (n, v)%prod :: ms)
                                      l r''' (Sigma.witness s') rest (Sigma.evidence s'))
                              | false =>
                                  match Utf8.test.code.unit d 0x7d%byte with
                                  | true =>
                                      Sigma.introduction
                                        (Result.Ok ((n, v)%prod :: [], r''')%prod)
                                        (suffix.acceptance l ((n, v)%prod :: []) r''' rest)
                                  | false =>
                                      Sigma.introduction
                                        (Result.Error
                                          (Error.UnexpectedCharacter, d :: r''')%prod)
                                        (suffix.refusal l _)
                                  end
                              end
                        end (reading.whitespace.consumption r'')
                  end (Sigma.evidence s)
              end
        end (reading.whitespace.consumption r)
  end (reading.string.consumption (List.drop.while test.whitespace l)).

End step. (* Json.descend.step *)

(* Json.descend.step *)
(* [Induction.Step (Induced (<)%n0 measure) Answer] *)
Definition step := fun (k : Key)
    (recurse : forall (y : Key), Induced (<)%n0 measure y k -> Answer y) .
  match k as k0
    return (forall (y : Key), Induced (<)%n0 measure y k0 -> Answer y) -> Answer k0
  with
  | Coproduct.left l =>
      fun (recurse' : forall (y : Key), Induced (<)%n0 measure y (Coproduct.left l) -> Answer y) .
        descend.step.value l recurse'
  | Coproduct.right (Coproduct.left l) =>
      fun (recurse'
        : forall (y : Key),
            Induced (<)%n0 measure y (Coproduct.right (Coproduct.left l)) -> Answer y) .
        descend.step.elements l recurse'
  | Coproduct.right (Coproduct.right l) =>
      fun (recurse'
        : forall (y : Key),
            Induced (<)%n0 measure y (Coproduct.right (Coproduct.right l)) -> Answer y) .
        descend.step.members l recurse'
  end recurse.

(* A value at the front of [l] after its whitespace, and what follows it,
 * read by descent: the answer of [read.value] with no fuel.
 *)
(* Json.descend.value *)
(* [List Utf8 -> Result (Json * List Utf8) (Error * List Utf8)] *)
Definition value := fun (l : List Utf8) .
  Sigma.witness
    (@WF.recursion Key (Induced (<)%n0 measure) Answer
      (WF.induced.preservation (<)%n0 measure Nat0_less_than_well_founded)
      descend.step (Coproduct.left l)).

(* Json.descend.elements *)
(* [List Utf8 -> Result (List Json * List Utf8) (Error * List Utf8)] *)
Definition elements := fun (l : List Utf8) .
  Sigma.witness
    (@WF.recursion Key (Induced (<)%n0 measure) Answer
      (WF.induced.preservation (<)%n0 measure Nat0_less_than_well_founded)
      descend.step (Coproduct.right (Coproduct.left l))).

(* Json.descend.members *)
(* [List Utf8 -> Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8)] *)
Definition members := fun (l : List Utf8) .
  Sigma.witness
    (@WF.recursion Key (Induced (<)%n0 measure) Answer
      (WF.induced.preservation (<)%n0 measure Nat0_less_than_well_founded)
      descend.step (Coproduct.right (Coproduct.right l))).

End descend. (* Json.descend *)

Module convert. (* Json.convert *)

Module into := generator. (* Json.convert.into *)

Module from. (* Json.convert.from *)

Module utf8. (* Json.convert.from.utf8 *)

Module string. (* Json.convert.from.utf8.string *)

(* The value of the text [s] as RFC 8259 reads one: whitespace, a value and
 * whitespace, on a fuel of two for each character of [s] and one more. A
 * refusal holds its reason and the number of characters of [s] before the
 * point it stopped at. The fuel makes it the faster to compute in Rocq;
 * [convert.from.utf8.string] reads the same text by descent, with no fuel.
 *)
(* Json.convert.from.utf8.string.fast *)
(* [Utf8.String -> Result Json (Error * Nat0.Fast)] *)
Definition fast := fun (s : Utf8.String) .
  let l := Utf8.String.convert.into.list s in
  let position := fun (r : List Utf8) . Nat0.Fast.sub.saturating (List.length l) (List.length r) in
  match read.value (fuel 1%nat_fast l) l with
  | Result.Error (Product.introduction e r) => Result.Error (e, position r)%prod
  | Result.Ok (Product.introduction v r)    =>
      match List.drop.while test.whitespace r with
      | []      => Result.Ok v
      | c :: r' => Result.Error (Error.TrailingInput, position (c :: r'))%prod
      end
  end.

End string. (* Json.convert.from.utf8.string *)

(* The value of the text [s] as RFC 8259 reads one, as
 * [convert.from.utf8.string.fast] reads it, but by descent: no fuel, so no
 * [Error.OutOfFuel].
 *)
(* Json.convert.from.utf8.string *)
(* [Utf8.String -> Result Json (Error * Nat0.Fast)] *)
Definition string := fun (s : Utf8.String) .
  let l := Utf8.String.convert.into.list s in
  let position := fun (r : List Utf8) . Nat0.Fast.sub.saturating (List.length l) (List.length r) in
  match descend.value l with
  | Result.Error (Product.introduction e r) => Result.Error (e, position r)%prod
  | Result.Ok (Product.introduction v r)    =>
      match List.drop.while test.whitespace r with
      | []      => Result.Ok v
      | c :: r' => Result.Error (Error.TrailingInput, position (c :: r'))%prod
      end
  end.

End utf8. (* Json.convert.from.utf8 *)

End from. (* Json.convert.from *)

End convert. (* Json.convert *)

Module descent. (* Json.descent *)

(* The descent gives what the readers on fuel give, on every accessibility
 * proof and every fuel of [fuel]: the three at once, each calling the
 * others on a suffix, as [reading.value.invariance] runs.
 *)
Module agreement. (* Json.descent.agreement *)

(* Json.descent.agreement.value *)
Lemma value
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.left s)) (f : Nat.Fast),
          Sigma.witness (Accessible.recursion descend.step (Coproduct.left s) a)
          = read.value (fuel f s) s)
        /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.left s)))
              (f : Nat.Fast),
              Sigma.witness (Accessible.recursion descend.step (Coproduct.right (Coproduct.left s)) a)
              = read.elements (++ (fuel f s))%nat_fast s)
        /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.right s)))
              (f : Nat.Fast),
              Sigma.witness (Accessible.recursion descend.step (Coproduct.right (Coproduct.right s)) a)
              = read.members (++ (fuel f s))%nat_fast s)) ->
      forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.left (c0 :: l0))) (f : Nat.Fast),
        Sigma.witness (Accessible.recursion descend.step (Coproduct.left (c0 :: l0)) a)
        = read.value (fuel f (c0 :: l0)) (c0 :: l0).
Proof.
  intros c0 l0 IH a f.
  leibniz (Accessible.recursion.unfolding descend.step (Coproduct.left (&c0 :: &l0)) &a) in |- *.
  leibniz (fuel.unfolding &f &c0 &l0) in |- *.
  leibniz (reading.value.unfolding (++ (fuel &f &l0))%nat_fast (&c0 :: &l0)) in |- *.
  simpl descend.step at 1 in |- *.
  simpl descend.step.value in |- *.
  let w := reading.whitespace.consumption (&c0 :: &l0) in |- *.
  let proof w := &w.
  extro &w.
  match (List.drop.while test.whitespace (&c0 :: &l0)) with | | c r end.
  - intro w.
    simpl Sigma.witness at 1 in |- *.
    quod idem est.
  - intro w.
    match (List.concatenation.suffix.descent &c0 &l0 &c &r &w) with | introduction q0 e0 end.
    match (&IH &r (Exists.introduction &q0 &e0)) with | _ EM end.
    match &EM with | E M end.
    lemma supply : fuel &f &l0 = fuel (fuel &f &q0) &r.
    {
      leibniz &e0 in |- *.
      ipso (fuel.concatenation &f &q0 &r).
    }
    leibniz &supply in |- *.
    match (Utf8.test.code.unit &c 0x5b%byte) with | | end.
    + let w' := reading.whitespace.consumption &r in |- *.
      let proof w' := &w'.
      extro &w'.
      match (List.drop.while test.whitespace &r) with | | d r' end.
      * intro w'.
        simpl Sigma.witness at 1 in |- *.
        quod idem est.
      * intro w'.
        match (Utf8.test.code.unit &d 0x5d%byte) with | | end.
        -- simpl Sigma.witness at 1 in |- *.
          quod idem est.
        -- simpl Sigma.witness at 1 in |- *.
          leibniz
            (&E (Accessible.descend &a (measure.value.elements (&c0 :: &l0) &c &r &w))
              (fuel &f &q0))
            in |- *.
          quod idem est.
    + match (Utf8.test.code.unit &c 0x7b%byte) with | | end.
      * let w' := reading.whitespace.consumption &r in |- *.
        let proof w' := &w'.
        extro &w'.
        match (List.drop.while test.whitespace &r) with | | d r' end.
        -- intro w'.
          simpl Sigma.witness at 1 in |- *.
          quod idem est.
        -- intro w'.
          match (Utf8.test.code.unit &d 0x7d%byte) with | | end.
          ++ simpl Sigma.witness at 1 in |- *.
            quod idem est.
          ++ simpl Sigma.witness at 1 in |- *.
            leibniz
              (&M (Accessible.descend &a (measure.value.members (&c0 :: &l0) &c &r &w))
                (fuel &f &q0))
              in |- *.
            quod idem est.
      * simpl Sigma.witness at 1 in |- *.
        quod idem est.
Qed.

(* Json.descent.agreement.elements *)
Lemma elements
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.left s)) (f : Nat.Fast),
          Sigma.witness (Accessible.recursion descend.step (Coproduct.left s) a)
          = read.value (fuel f s) s)
        /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.left s)))
              (f : Nat.Fast),
              Sigma.witness (Accessible.recursion descend.step (Coproduct.right (Coproduct.left s)) a)
              = read.elements (++ (fuel f s))%nat_fast s)
        /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.right s)))
              (f : Nat.Fast),
              Sigma.witness (Accessible.recursion descend.step (Coproduct.right (Coproduct.right s)) a)
              = read.members (++ (fuel f s))%nat_fast s)) ->
      forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.left (c0 :: l0))))
        (f : Nat.Fast),
        Sigma.witness (Accessible.recursion descend.step (Coproduct.right (Coproduct.left (c0 :: l0))) a)
        = read.elements (++ (fuel f (c0 :: l0)))%nat_fast (c0 :: l0).
Proof.
  intros c0 l0 IH a f.
  let proof V := descent.agreement.value &c0 &l0 &IH.
  leibniz
    (Accessible.recursion.unfolding descend.step (Coproduct.right (Coproduct.left (&c0 :: &l0))) &a)
    in |- *.
  leibniz (reading.elements.unfolding (fuel &f (&c0 :: &l0)) (&c0 :: &l0)) in |- *.
  simpl descend.step at 1 in |- *.
  simpl descend.step.elements in |- *.
  leibniz <- (&V (Accessible.descend &a (measure.elements.value (&c0 :: &l0))) &f) in |- *.
  match
    (Accessible.recursion descend.step (Coproduct.left (&c0 :: &l0))
      (Accessible.descend &a (measure.elements.value (&c0 :: &l0))))
  with
  | q e
  end.
  match &q with | q' | g end.
  - match &q' with | v r end.
    symm in |- *.
    simpl Sigma.witness at 1 in |- *.
    symm in |- *.
    simpl Sigma.witness at 2 in |- *.
    let w := reading.whitespace.consumption &r in |- *.
    let proof w := &w.
    extro &w.
    match (List.drop.while test.whitespace &r) with | | c r' end.
    + intro w.
      simpl Sigma.witness at 1 in |- *.
      quod idem est.
    + intro w.
      let hr
        := Sigma.evidence
            (@Sigma.introduction _ (Suffix (&c0 :: &l0)) (Result.Ok (&v, &r)%prod) &e)
            &v &r (Identity.reflexivity (Result.Ok (&v, &r)%prod))
        in |- *.
      match (Utf8.test.code.unit &c 0x2c%byte) with | | end.
      * let proof hc := List.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &hr &w.
        match (List.concatenation.suffix.descent &c0 &l0 &c &r' &hc) with
        | introduction q0 e0
        end.
        match (&IH &r' (Exists.introduction &q0 &e0)) with | _ EM end.
        match &EM with | E _ end.
        lemma supply
          : fuel &f (&c0 :: &l0)
            = (++ (fuel (++ (fuel &f &q0))%nat_fast &r'))%nat_fast.
        {
          leibniz (fuel.unfolding &f &c0 &l0), &e0 in |- *.
          leibniz (fuel.concatenation &f &q0 &r') in |- *.
          leibniz <- (fuel.successor (fuel &f &q0) &r') in |- *.
          quod idem est.
        }
        simpl Sigma.witness at 1 in |- *.
        leibniz &supply in |- *.
        leibniz
          (&E
            (Accessible.descend &a
              (measure.elements.elements (&c0 :: &l0) &c &r'
                (List.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &hr &w)))
            (++ (fuel &f &q0))%nat_fast)
          in |- *.
        quod idem est.
      * match (Utf8.test.code.unit &c 0x5d%byte) with | | end.
        -- simpl Sigma.witness at 1 in |- *.
          quod idem est.
        -- simpl Sigma.witness at 1 in |- *.
          quod idem est.
  - symm in |- *.
    simpl Sigma.witness at 1 in |- *.
    symm in |- *.
    simpl Sigma.witness at 2 in |- *.
    simpl Sigma.witness at 1 in |- *.
    quod idem est.
Qed.

(* Json.descent.agreement.members *)
Lemma members
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.left s)) (f : Nat.Fast),
          Sigma.witness (Accessible.recursion descend.step (Coproduct.left s) a)
          = read.value (fuel f s) s)
        /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.left s)))
              (f : Nat.Fast),
              Sigma.witness (Accessible.recursion descend.step (Coproduct.right (Coproduct.left s)) a)
              = read.elements (++ (fuel f s))%nat_fast s)
        /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.right s)))
              (f : Nat.Fast),
              Sigma.witness (Accessible.recursion descend.step (Coproduct.right (Coproduct.right s)) a)
              = read.members (++ (fuel f s))%nat_fast s)) ->
      forall
        (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.right (c0 :: l0))))
        (f : Nat.Fast),
        Sigma.witness
          (Accessible.recursion descend.step (Coproduct.right (Coproduct.right (c0 :: l0))) a)
        = read.members (++ (fuel f (c0 :: l0)))%nat_fast (c0 :: l0).
Proof.
  intros c0 l0 IH a f.
  leibniz
    (Accessible.recursion.unfolding descend.step (Coproduct.right (Coproduct.right (&c0 :: &l0))) &a)
    in |- *.
  leibniz (reading.members.unfolding (fuel &f (&c0 :: &l0)) (&c0 :: &l0)) in |- *.
  simpl descend.step at 1 in |- *.
  simpl descend.step.members in |- *.
  let w := reading.string.consumption (List.drop.while test.whitespace (&c0 :: &l0)) in |- *.
  let proof w := &w.
  extro &w.
  match (read.string (List.drop.while test.whitespace (&c0 :: &l0))) with | q | g end.
  - match &q with | n r end.
    intro w.
    let w' := reading.whitespace.consumption &r in |- *.
    let proof w' := &w'.
    extro &w'.
    match (List.drop.while test.whitespace &r) with | | c r' end.
    + intro w'.
      simpl Sigma.witness at 1 in |- *.
      quod idem est.
    + intro w'.
      let hr
        := List.concatenation.suffix.transitivity (&c0 :: &l0) (List.drop.while test.whitespace (&c0 :: &l0)) &r
            (reading.whitespace.consumption (&c0 :: &l0))
            (&w &n &r (Identity.reflexivity (Result.Ok (&n, &r)%prod)))
        in |- *.
      let hc := List.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &hr &w' in |- *.
      match (Utf8.test.code.unit &c 0x3a%byte) with | | end.
      * match (List.concatenation.suffix.descent &c0 &l0 &c &r' &hc) with
        | introduction q0 e0
        end.
        match (&IH &r' (Exists.introduction &q0 &e0)) with | V _ end.
        lemma supply
          : fuel &f (&c0 :: &l0)
            = fuel (++ (++ (fuel &f &q0)))%nat_fast &r'.
        {
          leibniz (fuel.unfolding &f &c0 &l0), &e0 in |- *.
          leibniz (fuel.concatenation &f &q0 &r') in |- *.
          leibniz <- (fuel.successor (fuel &f &q0) &r') in |- *.
          leibniz <- (fuel.successor (++ (fuel &f &q0))%nat_fast &r') in |- *.
          quod idem est.
        }
        leibniz &supply in |- *.
        leibniz
          <- (&V (Accessible.descend &a (measure.members.value (&c0 :: &l0) &c &r' &hc))
              (++ (++ (fuel &f &q0)))%nat_fast)
          in |- *.
        match
          (Accessible.recursion descend.step (Coproduct.left &r')
            (Accessible.descend &a (measure.members.value (&c0 :: &l0) &c &r' &hc)))
        with
        | s e
        end.
        match &s with | s' | g end.
        -- match &s' with | v r'' end.
          symm in |- *.
          simpl Sigma.witness at 1 in |- *.
          symm in |- *.
          simpl Sigma.witness at 2 in |- *.
          let w2 := reading.whitespace.consumption &r'' in |- *.
          let proof w2 := &w2.
          extro &w2.
          match (List.drop.while test.whitespace &r'') with | | d r''' end.
          ++ intro w2.
            simpl Sigma.witness at 1 in |- *.
            quod idem est.
          ++ intro w2.
            let below
              := List.concatenation.suffix.transitivity (&c0 :: &l0) (&c :: &r') &r' &hc
                  (Exists.introduction (&c :: []) (Identity.reflexivity (&c :: &r')))
              in |- *.
            let hv
              := List.concatenation.suffix.transitivity (&c0 :: &l0) &r' &r'' &below
                  (Sigma.evidence
                    (@Sigma.introduction _ (Suffix &r') (Result.Ok (&v, &r'')%prod) &e)
                    &v &r'' (Identity.reflexivity (Result.Ok (&v, &r'')%prod)))
              in |- *.
            let hd
              := List.concatenation.suffix.transitivity (&c0 :: &l0) &r'' (&d :: &r''') &hv &w2
              in |- *.
            match (Utf8.test.code.unit &d 0x2c%byte) with | | end.
            ** match (List.concatenation.suffix.descent &c0 &l0 &d &r''' &hd) with
              | introduction q1 e1
              end.
              match (&IH &r''' (Exists.introduction &q1 &e1)) with | _ EM end.
              match &EM with | _ M end.
              let proof hp
                := List.concatenation.suffix.transitivity &r' &r'' (&d :: &r''')
                    (&e &v &r'' (Identity.reflexivity _)) &w2.
              match &hp with | introduction p3 e3 end.
              lemma supply'
                : fuel (++ (++ (fuel &f &q0)))%nat_fast &r'
                  = (++
                      (fuel
                        (++
                          (fuel (++ (++ (fuel &f &q0)))%nat_fast &p3))%nat_fast
                        &r'''))%nat_fast.
              {
                leibniz &e3 in |- *.
                leibniz
                  (fuel.concatenation (++ (++ (fuel &f &q0)))%nat_fast &p3
                    (&d :: &r'''))
                  in |- *.
                leibniz
                  (fuel.unfolding
                    (fuel (++ (++ (fuel &f &q0)))%nat_fast &p3) &d &r''')
                  in |- *.
                leibniz
                  <- (fuel.successor
                      (fuel (++ (++ (fuel &f &q0)))%nat_fast &p3) &r''')
                  in |- *.
                quod idem est.
              }
              simpl Sigma.witness at 1 in |- *.
              leibniz &supply' in |- *.
              leibniz
                (&M (Accessible.descend &a (measure.members.members (&c0 :: &l0) &d &r''' &hd))
                  (++
                    (fuel (++ (++ (fuel &f &q0)))%nat_fast &p3))%nat_fast)
                in |- *.
              quod idem est.
            ** match (Utf8.test.code.unit &d 0x7d%byte) with | | end.
              --- simpl Sigma.witness at 1 in |- *.
                quod idem est.
              --- simpl Sigma.witness at 1 in |- *.
                quod idem est.
        -- symm in |- *.
          simpl Sigma.witness at 1 in |- *.
          symm in |- *.
          simpl Sigma.witness at 2 in |- *.
          simpl Sigma.witness at 1 in |- *.
          quod idem est.
      * simpl Sigma.witness at 1 in |- *.
        quod idem est.
  - intro w.
    simpl Sigma.witness at 1 in |- *.
    quod idem est.
Qed.

End agreement. (* Json.descent.agreement *)

(* Json.descent.agreement *)
Lemma agreement
  : forall (l : List Utf8) (s : List Utf8), (forsome (q : List Utf8), l = q ++ s) ->
      (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.left s)) (f : Nat.Fast),
        Sigma.witness (Accessible.recursion descend.step (Coproduct.left s) a)
        = read.value (fuel f s) s)
      /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.left s)))
            (f : Nat.Fast),
            Sigma.witness (Accessible.recursion descend.step (Coproduct.right (Coproduct.left s)) a)
            = read.elements (++ (fuel f s))%nat_fast s)
      /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.right s)))
            (f : Nat.Fast),
            Sigma.witness (Accessible.recursion descend.step (Coproduct.right (Coproduct.right s)) a)
            = read.members (++ (fuel f s))%nat_fast s).
Proof.
  intro l.
  match &l with | | c0 l0 by IH end per List.induction.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + simpl in &e.
      leibniz <- &e in |- *.
      divide et impera.
      * intros a f.
        leibniz (Accessible.recursion.unfolding descend.step (Coproduct.left []) &a) in |- *.
        match (fuel.decomposition (fuel &f []) read.exhausted) with | introduction R d end.
        simpl read.value in |- *.
        leibniz &d in |- *.
        simpl in |- *.
        quod idem est.
      * divide et impera.
        -- intros a f.
          leibniz
            (Accessible.recursion.unfolding descend.step (Coproduct.right (Coproduct.left [])) &a)
            in |- *.
          simpl descend.step at 1 in |- *.
          simpl descend.step.elements in |- *.
          leibniz
            (Accessible.recursion.unfolding descend.step (Coproduct.left [])
              (Accessible.descend &a (measure.elements.value [])))
            in |- *.
          leibniz (reading.elements.unfolding (fuel &f []) []) in |- *.
          match (fuel.decomposition (fuel &f []) read.exhausted) with | introduction R d end.
          simpl read.value in |- *.
          leibniz &d in |- *.
          simpl in |- *.
          quod idem est.
        -- intros a f.
          leibniz
            (Accessible.recursion.unfolding descend.step (Coproduct.right (Coproduct.right [])) &a)
            in |- *.
          leibniz (reading.members.unfolding (fuel &f []) []) in |- *.
          simpl in |- *.
          quod idem est.
    + simpl in &e.
      ex &e quodlibet.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + simpl in &e.
      leibniz <- &e in |- *.
      divide et impera.
      * ipso (descent.agreement.value &c0 &l0 &IH).
      * divide et impera.
        -- ipso (descent.agreement.elements &c0 &l0 &IH).
        -- ipso (descent.agreement.members &c0 &l0 &IH).
    + simpl in &e.
      match (List.cons.injectivity &e) with | _ e' end.
      ipso (&IH &s (Exists.introduction &q' &e')).
Qed.

End descent. (* Json.descent *)

Module conversion. (* Json.conversion *)

Module utf8. (* Json.conversion.utf8 *)

Module string. (* Json.conversion.utf8.string *)

Module fast. (* Json.conversion.utf8.string.fast *)

(* Json.conversion.utf8.string.fast.section *)
Theorem section : forall (v : Json), convert.from.utf8.string.fast (convert.into.utf8.string v) = Result.Ok v.
Proof.
  intro v.
  lemma unfolded
    : convert.from.utf8.string.fast (convert.into.utf8.string &v)
      = match
          read.value (fuel 1%nat_fast (Utf8.String.convert.into.list (convert.into.utf8.string &v)))
            (Utf8.String.convert.into.list (convert.into.utf8.string &v))
        with
        | Result.Error (Product.introduction e r) =>
            Result.Error
              (e,
                Nat0.Fast.sub.saturating
                  (List.length (Utf8.String.convert.into.list (convert.into.utf8.string &v)))
                  (List.length r))%prod
        | Result.Ok (Product.introduction w r) =>
            match List.drop.while test.whitespace r with
            | []      => Result.Ok w
            | c :: r' =>
                Result.Error
                  (Error.TrailingInput,
                    Nat0.Fast.sub.saturating
                      (List.length (Utf8.String.convert.into.list (convert.into.utf8.string &v)))
                      (List.length (c :: r')))%prod
            end
        end.
  { ipso (Identity.reflexivity _). }
  leibniz &unfolded in |- *.
  leibniz <- (List.concatenation.right.identity (Utf8.String.convert.into.list (convert.into.utf8.string &v))) in |- *.
  leibniz
    (reading.value.inversion &v 1%nat_fast [] (Identity.reflexivity _) (Identity.reflexivity _)
      (Identity.reflexivity _))
    in |- *.
  ipso (Identity.reflexivity _).
Qed.

(* The fuel [convert.from.utf8.string.fast] reads on is always enough: no text is
 * refused for want of it.
 *)
(* Json.conversion.utf8.string.fast.inexhaustibility *)
Theorem inexhaustibility
  : forall (s : Utf8.String) (n : Nat0.Fast),
      ~ (convert.from.utf8.string.fast s = Result.Error (Error.OutOfFuel, n)%prod).
Proof.
  intros s n e.
  lemma unfolded
    : convert.from.utf8.string.fast &s
      = match
          read.value (fuel 1%nat_fast (Utf8.String.convert.into.list &s))
            (Utf8.String.convert.into.list &s)
        with
        | Result.Error (Product.introduction e r) =>
            Result.Error
              (e,
                Nat0.Fast.sub.saturating
                  (List.length (Utf8.String.convert.into.list &s)) (List.length r))%prod
        | Result.Ok (Product.introduction w r) =>
            match List.drop.while test.whitespace r with
            | []      => Result.Ok w
            | c :: r' =>
                Result.Error
                  (Error.TrailingInput,
                    Nat0.Fast.sub.saturating
                      (List.length (Utf8.String.convert.into.list &s))
                      (List.length (c :: r')))%prod
            end
        end.
  { ipso (Identity.reflexivity _). }
  leibniz &unfolded in &e.
  match
    (reading.value.inexhaustibility (Utf8.String.convert.into.list &s) (Utf8.String.convert.into.list &s)
      (Exists.introduction [] (Identity.reflexivity _)))
  with
  | V _
  end.
  match
    (read.value (fuel 1%nat_fast (Utf8.String.convert.into.list &s))
      (Utf8.String.convert.into.list &s))
  with | q | g end |- E.
  - match &q with | w r end.
    match (List.drop.while test.whitespace &r) with | | c r' end.
    + ex &e quodlibet.
    + ex (refusal.reason &e) quodlibet.
  - match &g with | a r end.
    leibniz (refusal.reason &e) in &E.
    ipso (&V 1%nat_fast &r &E).
Qed.

End fast. (* Json.conversion.utf8.string.fast *)

(* The descent and the fuel read every text alike. *)
(* Json.conversion.utf8.string.agreement *)
Theorem agreement : forall (s : Utf8.String), convert.from.utf8.string s = convert.from.utf8.string.fast s.
Proof.
  intro s.
  match
    (descent.agreement (Utf8.String.convert.into.list &s) (Utf8.String.convert.into.list &s)
      (Exists.introduction [] (Identity.reflexivity _)))
  with
  | V _
  end.
  lemma value
    : descend.value (Utf8.String.convert.into.list &s)
      = read.value (fuel 1%nat_fast (Utf8.String.convert.into.list &s))
          (Utf8.String.convert.into.list &s).
  {
    ipso
      (&V
        (@WF.accessibility _ _
          (WF.induced.preservation (<)%n0 measure Nat0_less_than_well_founded)
          (Coproduct.left (Utf8.String.convert.into.list &s)))
        1%nat_fast).
  }
  simpl convert.from.utf8.string, convert.from.utf8.string.fast in |- *.
  leibniz &value in |- *.
  quod idem est.
Qed.

(* Json.conversion.utf8.string.section *)
Theorem section : forall (v : Json), convert.from.utf8.string (convert.into.utf8.string v) = Result.Ok v.
Proof.
  intro v.
  ipso
    (trans (conversion.utf8.string.agreement (convert.into.utf8.string &v)),
      (conversion.utf8.string.fast.section &v)).
Qed.

(* The descent runs on no fuel, so no text is refused for want of it. *)
(* Json.conversion.utf8.string.inexhaustibility *)
Theorem inexhaustibility
  : forall (s : Utf8.String) (n : Nat0.Fast),
      ~ (convert.from.utf8.string s = Result.Error (Error.OutOfFuel, n)%prod).
Proof.
  intros s n e.
  leibniz (conversion.utf8.string.agreement &s) in &e.
  ipso (conversion.utf8.string.fast.inexhaustibility &s &n &e).
Qed.

End string. (* Json.conversion.utf8.string *)

End utf8. (* Json.conversion.utf8 *)

End conversion. (* Json.conversion *)

Instance Json_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Json. (* Json *)

Abbreviation Json := Json.T.

Existing Instance Json.Json_comparable.
