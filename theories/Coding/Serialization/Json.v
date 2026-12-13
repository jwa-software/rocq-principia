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
From Principia Require Import Types.Collection.Map.Avl.
From Principia Require Import Types.Former.Coproduct.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Former.Result.
From Principia Require Import Types.Former.Sigma.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Binary.Bin.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat.Fast.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Number.Nat0.Fast.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Emptiable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Increment.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Sized.
From Principia Require Import Types.Typeclass.Sub.

#[local]
Unset Elimination Schemes.

Module Json. (* Json *)

(* A JSON value. A number [Number m x] is the exact decimal [m] times ten
 * to the power [x], so one value has several terms. An object lists its
 * members in order and may repeat a name.
 *)
(* Json.T *)
Inductive T : \Universe :=
  | Null    : T
  | Boolean : \Bool -> T
  | Number  : Bin.Signed -> Bin.Signed -> T
  | String  : Utf8.String -> T
  | Array   : \List[T] -> T
  | Object  : \List[Utf8.String \Product T] -> T.

#[export]
Abbreviation Json := T.

#[local]
Open Scope principia_list_scope.

(* The eliminator that [match ... per] takes, written out. An array's step
 * takes [P] of every element and an object's step [P] of every member's
 * value, each as one [List.All] stated right after the list.
 *)
(* Json.induction *)
Definition induction
  : \forall (P : Json -> \Prop),
      P Json.Null ->
      (\forall (b : \Bool), P (Json.Boolean b)) ->
      (\forall (significand : Bin.Signed) (exponent : Bin.Signed),
        P (Json.Number significand exponent)) ->
      (\forall (s : Utf8.String), P (Json.String s)) ->
      (\forall (l : \List[Json]), List.All P l -> P (Json.Array l)) ->
      (\forall (l : \List[Utf8.String \Product Json]),
        List.All (\fun (p : Utf8.String \Product Json) . P (\pi_2 p)) l
        -> P (Json.Object l)) ->
      (\forall (j : Json), P j)
  := \fun (P : Json -> \Prop) (null : P Json.Null)
      (boolean : \forall (b : \Bool), P (Json.Boolean b))
      (number : \forall (significand : Bin.Signed) (exponent : Bin.Signed),
        P (Json.Number significand exponent))
      (string : \forall (s : Utf8.String), P (Json.String s))
      (array : \forall (l : \List[Json]), List.All P l -> P (Json.Array l))
      (object : \forall (l : \List[Utf8.String \Product Json]),
        List.All (\fun (p : Utf8.String \Product Json) . P (\pi_2 p)) l
        -> P (Json.Object l)) .
      fix go (j : Json) : P j :=
        match j with
        | Json.Null                     => null
        | Json.Boolean b                => boolean b
        | Json.Number significand exponent => number significand exponent
        | Json.String s                 => string s
        | Json.Array l                  =>
            array l
              ((fix all (l : \List[Json]) : List.All P l :=
                  match l with
                  | []      => \verum
                  | a :: l' => (go a) \conj (all l')
                  end) l)
        | Json.Object l                 =>
            object l
              ((fix all (l : \List[Utf8.String \Product Json])
                  : List.All (\fun (p : Utf8.String \Product Json) . P (\pi_2 p)) l :=
                  match l with
                  | []      => \verum
                  | p :: l' =>
                      (match p as q return P (\pi_2 q) with
                       | _ \product v => go v
                       end)
                      \conj (all l')
                  end) l)
        end.

Module test. (* Json.test *)

(* Json.test.null *)
(* [Json -> \Bool] *)
Definition null := \fun (j : Json) .
  match j with
  | Json.Null => true
  | _         => false
  end.

(* Json.test.boolean *)
(* [Json -> \Bool] *)
Definition boolean := \fun (j : Json) .
  match j with
  | Json.Boolean _ => true
  | _              => false
  end.

(* Json.test.number *)
(* [Json -> \Bool] *)
Definition number := \fun (j : Json) .
  match j with
  | Json.Number _ _ => true
  | _               => false
  end.

(* Json.test.string *)
(* [Json -> \Bool] *)
Definition string := \fun (j : Json) .
  match j with
  | Json.String _ => true
  | _             => false
  end.

(* Json.test.array *)
(* [Json -> \Bool] *)
Definition array := \fun (j : Json) .
  match j with
  | Json.Array _ => true
  | _            => false
  end.

(* Json.test.object *)
(* [Json -> \Bool] *)
Definition object := \fun (j : Json) .
  match j with
  | Json.Object _ => true
  | _             => false
  end.

(* [c] is a space, a tab, a line feed or a carriage return, the whitespace
 * RFC 8259 allows between the parts of a text.
 *)
(* Json.test.whitespace *)
(* [Utf8 -> \Bool] *)
Definition whitespace := \fun (c : Utf8) .
  (Utf8.test.code.unit c 0x20%byte \or Utf8.test.code.unit c 0x09%byte
    \or Utf8.test.code.unit c 0x0a%byte \or Utf8.test.code.unit c 0x0d%byte).

End test. (* Json.test *)

(* Json.boolean *)
(* [Json -> Option \Bool] *)
Definition boolean := \fun (j : Json) .
  match j with
  | Json.Boolean b => Some b
  | _              => None
  end.

(* The significand first, the exponent of ten second. *)
(* Json.number *)
(* [Json -> Option (Bin.Signed \Product Bin.Signed)] *)
Definition number := \fun (j : Json) .
  match j with
  | Json.Number significand exponent => Some (significand \product exponent)
  | _                                => None
  end.

(* Json.string *)
(* [Json -> Option Utf8.String] *)
Definition string := \fun (j : Json) .
  match j with
  | Json.String s => Some s
  | _             => None
  end.

(* Json.array *)
(* [Json -> Option (\List[Json])] *)
Definition array := \fun (j : Json) .
  match j with
  | Json.Array l => Some l
  | _            => None
  end.

(* Json.object *)
(* [Json -> Option (\List[Utf8.String \Product Json])] *)
Definition object := \fun (j : Json) .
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
Definition member := \fun (name : Utf8.String) (j : Json) .
  match j with
  | Json.Object l =>
      List.fold.right
        (\fun (p : Utf8.String \Product Json) (later : Option Json) .
          match later with
          | Some _ => later
          | None   =>
              match (name == (\pi_1 p)) with
              | true  => Some (\pi_2 p)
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
Inductive T : \Universe :=
  | Name  : Utf8.String -> T
  | Index : \Nat0.Fast -> T.

#[export]
Abbreviation Selector := T.

(* Json.Selector.induction *)
(* [\forall (P : Selector -> \Prop),
 *   (\forall (name : Utf8.String), P (Name name)) ->
 *   (\forall (index : \Nat0.Fast), P (Index index)) ->
 *   \forall (s : Selector), P s]
 *)
Definition induction
  : \forall (P : Selector -> \Prop),
      (\forall (name : Utf8.String), P (Selector.Name name)) ->
      (\forall (index : \Nat0.Fast), P (Selector.Index index)) ->
      \forall (s : Selector), P s
  := \fun (P : Selector -> \Prop)
      (by_name : \forall (name : Utf8.String), P (Selector.Name name))
      (by_index : \forall (index : \Nat0.Fast), P (Selector.Index index))
      (s : Selector) .
      match s with
      | Selector.Name name   => by_name name
      | Selector.Index index => by_index index
      end.

End Selector. (* Json.Selector *)

#[export]
Abbreviation Selector := Selector.T.

(* A path from a value down to one of its parts, a selector per step. *)
#[export]
Abbreviation Path := (\List[Selector]).

(* The part one selector picks: a member by [member], an element by
 * [List.nth]; [None] when the value has no such part.
 *)
(* Json.child *)
(* [Selector -> Json -> Option Json] *)
Definition child := \fun (s : Selector) (j : Json) .
  match s with
  | Selector.Name name   => member name j
  | Selector.Index index =>
      match j with
      | Json.Array l => List.nth index l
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
(* [Json -> Json -> \Bool] *)
Definition equal_to := \fun (j1 : Json) (j2 : Json) .
  (fix go (j1 : Json) (j2 : Json) (k : \Bool -> \Bool) : \Bool :=
    match j1, j2 with
    | Json.Null,         Json.Null         => k true
    | Json.Boolean b1,   Json.Boolean b2   => k (Bool.equal_to b1 b2)
    | Json.Number m1 x1, Json.Number m2 x2 => k ((m1 == m2) \and (x1 == x2))
    | Json.String s1,    Json.String s2    => k (s1 == s2)
    | Json.Array l1,     Json.Array l2     =>
        (fix walk (l1 : \List[Json]) (l2 : \List[Json]) (k : \Bool -> \Bool) : \Bool :=
          match l1, l2 with
          | [],        []        => k true
          | a1 :: l1', a2 :: l2' =>
              go a1 a2 (\fun (x : \Bool) .
                match x with
                | true  => walk l1' l2' k
                | false => k false
                end)
          | _,         _         => k false
          end) l1 l2 k
    | Json.Object l1,    Json.Object l2    =>
        (fix walk (l1 : \List[Utf8.String \Product Json]) (l2 : \List[Utf8.String \Product Json])
          (k : \Bool -> \Bool) : \Bool :=
          match l1, l2 with
          | [],                         []                         => k true
          | (n1 \product v1) :: l1', (n2 \product v2) :: l2' =>
              go v1 v2 (\fun (x : \Bool) .
                match (n1 == n2) \and x with
                | true  => walk l1' l2' k
                | false => k false
                end)
          | _,                          _                          => k false
          end) l1 l2 k
    | _,                 _                 => k false
    end)
    j1 j2 (\fun (b : \Bool) . b).

#[global]
Arguments equal_to : simpl never.

Module hash. (* Json.hash *)

(* [j] read into a hasher: three bits for the constructor, [Null] as 000 up
 * to [Object] as 101, then its contents. An array is read as a list of
 * values, an object as a list of pairs of a name and a value.
 *)
(* Json.hash.absorb *)
(* [\forall {S : \Universe} {Code : \Universe}, Hasher S Code -> Json -> S -> S] *)
Definition absorb
  := \fun {S : \Universe} {Code : \Universe} {H : Hasher S Code} (j : Json) (s : S) .
  (fix go (j : Json) (s : S) (k : S -> S) : S :=
    match j with
    | Json.Null =>
        k (Hasher.absorb false (Hasher.absorb false (Hasher.absorb false s)))
    | Json.Boolean b =>
        k (Hasher.absorb b (Hasher.absorb true (Hasher.absorb false (Hasher.absorb false s))))
    | Json.Number m x =>
        k (Bin.Signed.hash.absorb x (Bin.Signed.hash.absorb m
            (Hasher.absorb false (Hasher.absorb true (Hasher.absorb false s)))))
    | Json.String t =>
        k (Utf8.String.hash.absorb t
            (Hasher.absorb true (Hasher.absorb true (Hasher.absorb false s))))
    | Json.Array l =>
        (fix walk (l : \List[Json]) (s : S) (k : S -> S) : S :=
          match l with
          | []      => k (Hasher.absorb false s)
          | a :: l' => go a (Hasher.absorb true s) (\fun (s' : S) . walk l' s' k)
          end) l (Hasher.absorb false (Hasher.absorb false (Hasher.absorb true s))) k
    | Json.Object l =>
        (fix walk (l : \List[Utf8.String \Product Json]) (s : S) (k : S -> S) : S :=
          match l with
          | []                      => k (Hasher.absorb false s)
          | (n \product v) :: l' =>
              go v (Utf8.String.hash.absorb n (Hasher.absorb true s)) (\fun (s' : S) . walk l' s' k)
          end) l (Hasher.absorb true (Hasher.absorb false (Hasher.absorb true s))) k
    end)
    j s (\fun (s' : S) . s').

#[global]
Arguments absorb : simpl never.

End hash. (* Json.hash *)

#[local]
Open Scope principia_bit_scope.

(* [c] as RFC 8259 asks a character of a string to be written: the quotation
 * mark, the reverse solidus and the control characters U+0000 to U+001F
 * escaped, the five that have a short form by it and the others as [\u00xx],
 * and every other character as it is.
 *)
(* Json.escape *)
(* [Utf8 -> Utf8.String] *)
Definition escape := \fun (c : Utf8) .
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
(* [Utf8 -> Utf8 -> Utf8 -> Utf8 -> Option \Nat0.Fast] *)
Definition unit := \fun (h3 : Utf8) (h2 : Utf8) (h1 : Utf8) (h0 : Utf8) .
  match Utf8.convert.into.hex h3, Utf8.convert.into.hex h2, Utf8.convert.into.hex h1,
    Utf8.convert.into.hex h0
  with
  | Some d3, Some d2, Some d1, Some d0 =>
      Some (((d3 \mul 10000 \add d2) \mul 10000 \add d1) \mul 10000 \add d0)%nat0_fast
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
Definition unescape := \fun (e : Utf8) .
  match e with
  | Utf8.OneByte (Byte.introduction 0 0 1 0 0 0 1 0) _ => Some (Utf8.OneByte 0x22%byte \verum)
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _ => Some (Utf8.OneByte 0x5c%byte \verum)
  | Utf8.OneByte (Byte.introduction 0 0 1 0 1 1 1 1) _ => Some (Utf8.OneByte 0x2f%byte \verum)
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 0 1 0) _ => Some (Utf8.OneByte 0x08%byte \verum)
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 1 0) _ => Some (Utf8.OneByte 0x0c%byte \verum)
  | Utf8.OneByte (Byte.introduction 0 1 1 0 1 1 1 0) _ => Some (Utf8.OneByte 0x0a%byte \verum)
  | Utf8.OneByte (Byte.introduction 0 1 1 1 0 0 1 0) _ => Some (Utf8.OneByte 0x0d%byte \verum)
  | Utf8.OneByte (Byte.introduction 0 1 1 1 0 1 0 0) _ => Some (Utf8.OneByte 0x09%byte \verum)
  | _                                                  => None
  end.

(* [s] between quotation marks, each character as [escape] writes it. *)
(* Json.quote *)
(* [Utf8.String -> Utf8.String] *)
Definition quote := \fun (s : Utf8.String) .
  ("""" ++
    List.fold.right (\fun (c : Utf8) (rest : Utf8.String) . escape c ++ rest) Utf8.String.empty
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
Definition string := \fun (j : Json) .
  (fix go (j : Json) (k : Utf8.String -> Utf8.String) : Utf8.String :=
    match j with
    | Json.Null           => k "null"%utf8
    | Json.Boolean b      =>
        k (match b with
           | true  => "true"%utf8
           | false => "false"%utf8
           end)
    | Json.Number m x     =>
        let signed := \fun (n : Bin.Signed) .
          match n with
          | Bin.Signed.Negative p =>
              ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p))%utf8
          | Bin.Signed.Zero       => "0"%utf8
          | Bin.Signed.Positive p => Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p)
          end in
        k (match x with
           | Bin.Signed.Zero => signed m
           | _               => (signed m ++ "e" ++ signed x)%utf8
           end)
    | Json.String s       => k (quote s)
    | Json.Array []       => k "[]"%utf8
    | Json.Array (a :: l) =>
        go a (\fun (x : Utf8.String) .
          (fix others (l : \List[Json]) (k : Utf8.String -> Utf8.String) : Utf8.String :=
            match l with
            | []      => k "]"%utf8
            | b :: l' =>
                go b (\fun (y : Utf8.String) .
                  others l' (\fun (z : Utf8.String) . k ("," ++ y ++ z)%utf8))
            end) l (\fun (z : Utf8.String) . k ("[" ++ x ++ z)%utf8))
    | Json.Object []       => k "{}"%utf8
    | Json.Object (p :: l) =>
        match p with
        | n \product v =>
            go v (\fun (x : Utf8.String) .
              (fix others (l : \List[Utf8.String \Product Json]) (k : Utf8.String -> Utf8.String)
                : Utf8.String :=
                match l with
                | []      => k "}"%utf8
                | q :: l' =>
                    match q with
                    | n' \product v' =>
                        go v' (\fun (y : Utf8.String) .
                          others l' (\fun (z : Utf8.String) .
                            k ("," ++ (quote n' ++ ":" ++ y) ++ z)%utf8))
                    end
                end) l (\fun (z : Utf8.String) . k ("{" ++ (quote n ++ ":" ++ x) ++ z)%utf8))
        end
    end)
    j (\fun (s : Utf8.String) . s).

#[global]
Arguments string : simpl never.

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
Inductive T : \Universe :=
  | UnexpectedEnd       : T
  | UnexpectedCharacter : T
  | InvalidEscape       : T
  | LoneSurrogate       : T
  | ControlCharacter    : T
  | TrailingInput       : T
  | OutOfFuel           : T.

#[export]
Abbreviation Error := T.

(* Json.Error.induction *)
(* [\forall (P : Error -> \Prop),
 *    P UnexpectedEnd -> P UnexpectedCharacter -> P InvalidEscape -> P LoneSurrogate ->
 *    P ControlCharacter -> P TrailingInput -> P OutOfFuel -> \forall (e : Error), P e]
 *)
Definition induction
  : \forall (P : Error -> \Prop),
      P UnexpectedEnd ->
      P UnexpectedCharacter ->
      P InvalidEscape ->
      P LoneSurrogate ->
      P ControlCharacter ->
      P TrailingInput ->
      P OutOfFuel ->
      \forall (e : Error), P e
  := \fun (P : Error -> \Prop)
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

#[export]
Abbreviation Error := Error.T.

Module read. (* Json.read *)

(* What follows the characters of [w] at the front of [l], refused at the
 * first character of [l] that differs from [w], or at the end of [l].
 *)
(* Json.read.literal *)
(* [\List[Utf8] -> \List[Utf8] -> Result (Error \Product \List[Utf8]) (\List[Utf8])] *)
Fixpoint literal (w : \List[Utf8]) (l : \List[Utf8])
  : Result (Error \Product \List[Utf8]) (\List[Utf8]) :=
  match w with
  | []      => Result.Ok l
  | x :: w' =>
      match l with
      | []      => Result.Error (Error.UnexpectedEnd \product [])
      | c :: l' =>
          match (c == x) with
          | true  => literal w' l'
          | false => Result.Error (Error.UnexpectedCharacter \product (c :: l'))
          end
      end
  end.

(* The digits at the front of [l], as many as there are, and what follows
 * them.
 *)
(* Json.read.digits *)
(* [\List[Utf8] -> Literal.DEC.Unsigned \Product \List[Utf8]] *)
Definition digits := \fun (l : \List[Utf8]) .
  Product.map.first
    (List.fold.left
      (\fun (d : Literal.DEC.Unsigned) (digit : Literal.DEC.Unsigned -> Literal.DEC.Unsigned) .
        digit d)
      Literal.DEC.Unsigned.End)
    ((fix go (m : \List[Utf8]) (ds : \List[Literal.DEC.Unsigned -> Literal.DEC.Unsigned])
        : \List[Literal.DEC.Unsigned -> Literal.DEC.Unsigned] \Product \List[Utf8] :=
        match m with
        | []      => (ds \product [])
        | c :: m' =>
            match Utf8.convert.into.dec c with
            | Some digit => go m' (digit :: ds)
            | None       => (ds \product m)
            end
        end)
      l []).

(* The integer part of a number at the front of [l]: [0] alone, or digits
 * opening with one from 1.
 *)
(* Json.read.integer *)
(* [\List[Utf8]
 *    -> Result (Error \Product \List[Utf8]) (Literal.DEC.Unsigned \Product \List[Utf8])]
 *)
Definition integer := \fun (l : \List[Utf8]) .
  match l with
  | []      => Result.Error (Error.UnexpectedEnd \product [])
  | c :: l' =>
      match Utf8.test.code.unit c 0x30%byte with
      | true  => Result.Ok ((Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End) \product l')
      | false =>
          match read.digits l with
          | Literal.DEC.Unsigned.End \product _ =>
              Result.Error (Error.UnexpectedCharacter \product (c :: l'))
          | r => Result.Ok r
          end
      end
  end.

(* The digits after a [.] at the front of [l], or [None] when there is no
 * [.]; a [.] with no digit after it is refused where the digit should be.
 *)
(* Json.read.fraction *)
(* [\List[Utf8]
 *    -> Result (Error \Product \List[Utf8]) (Option Literal.DEC.Unsigned \Product \List[Utf8])]
 *)
Definition fraction := \fun (l : \List[Utf8]) .
  match l with
  | []      => Result.Ok (None \product l)
  | c :: l' =>
      match Utf8.test.code.unit c 0x2e%byte with
      | true  =>
          match read.digits l' with
          | Literal.DEC.Unsigned.End \product _ =>
              match l' with
              | []       => Result.Error (Error.UnexpectedEnd \product [])
              | d :: l'' => Result.Error (Error.UnexpectedCharacter \product (d :: l''))
              end
          | f \product l'' => Result.Ok ((Some f) \product l'')
          end
      | false => Result.Ok (None \product l)
      end
  end.

(* The exponent after an [e] or [E] at the front of [l], a sign or nothing
 * and digits, or 0 when there is no [e] or [E]; an exponent with no digit is
 * refused where the digit should be.
 *)
(* Json.read.exponent *)
(* [\List[Utf8] -> Result (Error \Product \List[Utf8]) (Bin.Signed \Product \List[Utf8])] *)
Definition exponent := \fun (l : \List[Utf8]) .
  let signed := \fun (l' : \List[Utf8]) .
    let sign := match l' with
                | []       => (false \product l')
                | c :: l'' =>
                    match Utf8.test.code.unit c 0x2d%byte with
                    | true  => (true \product l'')
                    | false =>
                        match Utf8.test.code.unit c 0x2b%byte with
                        | true  => (false \product l'')
                        | false => (false \product l')
                        end
                    end
                end in
    match read.digits (\pi_2 sign) with
    | Literal.DEC.Unsigned.End \product _ =>
        match \pi_2 sign with
        | []        => Result.Error (Error.UnexpectedEnd \product [])
        | d :: l''' => Result.Error (Error.UnexpectedCharacter \product (d :: l'''))
        end
    | x \product l'' =>
        Result.Ok
          (match \pi_1 sign with
           | true  =>
              \negate (Bin.Signed.convert.from.nat0.fast (Nat0.Fast.convert.from.dec 0%nat0_fast x))
           | false => Bin.Signed.convert.from.nat0.fast (Nat0.Fast.convert.from.dec 0%nat0_fast x)
           end \product
            l'')
    end in
  match l with
  | []      => Result.Ok (Bin.Signed.Zero \product l)
  | c :: l' =>
      match (Utf8.test.code.unit c 0x65%byte \or Utf8.test.code.unit c 0x45%byte) with
      | true  => signed l'
      | false => Result.Ok (Bin.Signed.Zero \product l)
      end
  end.

Module number. (* Json.read.number *)

(* A number with no sign at the front of [l]: an integer part, a fraction and
 * an exponent. The magnitude is every digit read, and the exponent is the one
 * written less the digits after the point, so [1.50] is [150] and [-2].
 *)
(* Json.read.number.unsigned *)
(* [\List[Utf8]
 *    -> Result (Error \Product \List[Utf8])
 *         ((\Nat0.Fast \Product Bin.Signed) \Product \List[Utf8])]
 *)
Definition unsigned := \fun (l : \List[Utf8]) .
  let count := fix count (d : Literal.DEC.Unsigned) (n : \Nat0.Fast) : \Nat0.Fast :=
    match d with
    | Literal.DEC.Unsigned.End      => n
    | Literal.DEC.Unsigned.Zero d'  => count d' (n \add 1)%nat0_fast
    | Literal.DEC.Unsigned.One d'   => count d' (n \add 1)%nat0_fast
    | Literal.DEC.Unsigned.Two d'   => count d' (n \add 1)%nat0_fast
    | Literal.DEC.Unsigned.Three d' => count d' (n \add 1)%nat0_fast
    | Literal.DEC.Unsigned.Four d'  => count d' (n \add 1)%nat0_fast
    | Literal.DEC.Unsigned.Five d'  => count d' (n \add 1)%nat0_fast
    | Literal.DEC.Unsigned.Six d'   => count d' (n \add 1)%nat0_fast
    | Literal.DEC.Unsigned.Seven d' => count d' (n \add 1)%nat0_fast
    | Literal.DEC.Unsigned.Eight d' => count d' (n \add 1)%nat0_fast
    | Literal.DEC.Unsigned.Nine d'  => count d' (n \add 1)%nat0_fast
    end in
  match read.integer l with
  | Result.Error e => Result.Error e
  | Result.Ok (i \product l1) =>
      match read.fraction l1 with
      | Result.Error e => Result.Error e
      | Result.Ok (f \product l2) =>
          match read.exponent l2 with
          | Result.Error e => Result.Error e
          | Result.Ok (x \product l3) =>
              match f with
              | None =>
                  Result.Ok
                    (((Nat0.Fast.convert.from.dec 0%nat0_fast i) \product x) \product l3)
              | Some f' =>
                  Result.Ok
                    (((Nat0.Fast.convert.from.dec
                          (Nat0.Fast.convert.from.dec 0%nat0_fast i) f') \product
                        (x \sub Bin.Signed.convert.from.nat0.fast (count f' 0%nat0_fast))) \product
                      l3)
              end
          end
      end
  end.

End number. (* Json.read.number *)

(* A number at the front of [l], as RFC 8259 writes one: a [-] or nothing,
 * then [read.number.unsigned].
 *)
(* Json.read.number *)
(* [\List[Utf8]
 *    -> Result (Error \Product \List[Utf8])
 *         ((Bin.Signed \Product Bin.Signed) \Product \List[Utf8])]
 *)
Definition number := \fun (l : \List[Utf8]) .
  let unsigned :=
    (Product.map.first (Product.map.first Bin.Signed.convert.from.nat0.fast))
      \map (read.number.unsigned l) in
  match l with
  | []      => unsigned
  | c :: l' =>
      match Utf8.test.code.unit c 0x2d%byte with
      | true  =>
          (Product.map.first
              (Product.map.first
                (\fun (n : \Nat0.Fast) . \negate (Bin.Signed.convert.from.nat0.fast n))))
            \map (read.number.unsigned l')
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
(* [\List[Utf8] -> Result (Error \Product \List[Utf8]) (\List[Utf8] \Product \List[Utf8])] *)
Definition characters := \fun (l : \List[Utf8]) .
  (fix go (m : \List[Utf8]) (r : \List[Utf8])
      : Result (Error \Product \List[Utf8]) (\List[Utf8] \Product \List[Utf8]) :=
    let prepend := \fun (c : Utf8) (l' : \List[Utf8]) . go l' (c :: r) in
    let unit := \fun (u : \Nat0.Fast) (l' : \List[Utf8]) .
      match Utf8.convert.from.u32 (U32.convert.from.nat0.fast u) with
      | Some c => prepend c l'
      | None   => Result.Error (Error.LoneSurrogate \product m)
      end in
    let pair := \fun (high : \Nat0.Fast) (l' : \List[Utf8]) .
      match l' with
      | b :: u :: k3 :: k2 :: k1 :: k0 :: l'' =>
          match
            (Utf8.test.code.unit b 0x5c%byte \and Utf8.test.code.unit u 0x75%byte)
          with
          | false => Result.Error (Error.LoneSurrogate \product m)
          | true  =>
              match unescape.code.unit k3 k2 k1 k0 with
              | None     => Result.Error (Error.LoneSurrogate \product m)
              | Some low =>
                  match
                    ((1101110000000000%nat0_fast \precedes_or_equal_to low)
                    \and (low \precedes_or_equal_to 1101111111111111%nat0_fast))
                  with
                  | false => Result.Error (Error.LoneSurrogate \product m)
                  | true  =>
                      unit
                        (10000000000000000
                          \add Nat0.Fast.sub.saturating high 1101100000000000 \mul 10000000000
                          \add Nat0.Fast.sub.saturating low 1101110000000000)%nat0_fast
                        l''
                  end
              end
          end
      | _ => Result.Error (Error.LoneSurrogate \product m)
      end in
    match m with
    | []      => Result.Error (Error.UnexpectedEnd \product [])
    | c :: l' =>
        match Utf8.test.code.unit c 0x22%byte with
        | true  => Result.Ok ((List.reverse r) \product l')
        | false =>
            match Utf8.test.code.unit c 0x5c%byte with
            | false =>
                match Utf8.test.c0.control c with
                | true  => Result.Error (Error.ControlCharacter \product (c :: l'))
                | false => prepend c l'
                end
            | true  =>
                match l' with
                | []       => Result.Error (Error.UnexpectedEnd \product [])
                | e :: l'' =>
                    match unescape e with
                    | Some c' => prepend c' l''
                    | None    =>
                        match Utf8.test.code.unit e 0x75%byte with
                        | false => Result.Error (Error.InvalidEscape \product (c :: l'))
                        | true  =>
                            match l'' with
                            | h3 :: h2 :: h1 :: h0 :: l''' =>
                                match unescape.code.unit h3 h2 h1 h0 with
                                | None      => Result.Error (Error.InvalidEscape \product (c :: l'))
                                | Some high =>
                                    match
                                      ((1101100000000000%nat0_fast \precedes_or_equal_to high)
                                        \and (high \precedes_or_equal_to 1101101111111111%nat0_fast))
                                    with
                                    | false => unit high l'''
                                    | true  => pair high l'''
                                    end
                                end
                            | _ => Result.Error (Error.InvalidEscape \product (c :: l'))
                            end
                        end
                    end
                end
            end
        end
    end)
    l [].

(* A string at the front of [l]: its opening quotation mark, then
 * [read.characters].
 *)
(* Json.read.string *)
(* [\List[Utf8] -> Result (Error \Product \List[Utf8]) (Utf8.String \Product \List[Utf8])] *)
Definition string := \fun (l : \List[Utf8]) .
  match l with
  | []      => Result.Error (Error.UnexpectedEnd \product [])
  | c :: l' =>
      match Utf8.test.code.unit c 0x22%byte with
      | true  => (Product.map.first Utf8.String.convert.from.list) \map (read.characters l')
      | false => Result.Error (Error.UnexpectedCharacter \product (c :: l'))
      end
  end.

(* A string, a number, a boolean or null at the front of [l], the four
 * primitive types of RFC 8259, and what follows it. The first character
 * chooses the reader, so a refusal is the chosen reader's own.
 *)
(* Json.read.primitive *)
(* [\List[Utf8] -> Result (Error \Product \List[Utf8]) (Json \Product \List[Utf8])] *)
Definition primitive := \fun (l : \List[Utf8]) .
  match l with
  | []     => Result.Error (Error.UnexpectedEnd \product [])
  | c :: _ =>
      match Utf8.test.code.unit c 0x22%byte with
      | true  => (Product.map.first Json.String) \map (read.string l)
      | false =>
          match Utf8.test.code.unit c 0x6e%byte with
          | true  =>
              (\fun (r : \List[Utf8]) . (Json.Null \product r))
                \map (read.literal (Utf8.String.convert.into.list "null"%utf8) l)
          | false =>
              match Utf8.test.code.unit c 0x74%byte with
              | true  =>
                  (\fun (r : \List[Utf8]) . ((Json.Boolean true) \product r))
                    \map (read.literal (Utf8.String.convert.into.list "true"%utf8) l)
              | false =>
                  match Utf8.test.code.unit c 0x66%byte with
                  | true  =>
                      (\fun (r : \List[Utf8]) . ((Json.Boolean false) \product r))
                        \map (read.literal (Utf8.String.convert.into.list "false"%utf8) l)
                  | false =>
                      match Utf8.convert.into.dec c, Utf8.test.code.unit c 0x2d%byte with
                      | None, false => Result.Error (Error.UnexpectedCharacter \product l)
                      | _,    _     =>
                          match read.number l with
                          | Result.Error e => Result.Error e
                          | Result.Ok ((m \product x) \product r) =>
                              Result.Ok ((Json.Number m x) \product r)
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
Inductive T : \Universe :=
  | introduction
    : \forall
        (value : \List[Utf8] -> Result (Error \Product \List[Utf8]) (Json \Product \List[Utf8]))
        (elements : \List[Utf8]
          -> Result (Error \Product \List[Utf8]) (\List[Json] \Product \List[Utf8]))
        (members
          : \List[Utf8] -> Result (Error \Product \List[Utf8])
            (\List[Utf8.String \Product Json] \Product \List[Utf8])),
        T.

#[export]
Abbreviation Readers := T.

(* Json.read.Readers.value *)
(* [Readers -> \List[Utf8] -> Result (Error \Product \List[Utf8]) (Json \Product \List[Utf8])] *)
Definition value := \fun (R : Readers) .
  match R with
  | read.Readers.introduction v _ _ => v
  end.

(* Json.read.Readers.elements *)
(* [Readers -> \List[Utf8]
 *    -> Result (Error \Product \List[Utf8]) (\List[Json] \Product \List[Utf8])]
 *)
Definition elements := \fun (R : Readers) .
  match R with
  | read.Readers.introduction _ e _ => e
  end.

(* Json.read.Readers.members *)
(* [Readers -> \List[Utf8]
 *    -> Result (Error \Product \List[Utf8])
 *         (\List[Utf8.String \Product Json] \Product \List[Utf8])]
 *)
Definition members := \fun (R : Readers) .
  match R with
  | read.Readers.introduction _ _ m => m
  end.

End Readers. (* Json.read.Readers *)

#[export]
Abbreviation Readers := Readers.T.

(* The readers with no fuel left: each refuses with [OutOfFuel] where it
 * stands, but a text that ends before its value is refused as cut short, as
 * on every fuel.
 *)
(* Json.read.exhausted *)
(* [Readers] *)
Definition exhausted : Readers :=
  read.Readers.introduction
    (\fun (l : \List[Utf8]) .
      match List.drop.while test.whitespace l with
      | []     => Result.Error (Error.UnexpectedEnd \product [])
      | c :: r => Result.Error (Error.OutOfFuel \product (c :: r))
      end)
    (\fun (l : \List[Utf8]) . Result.Error (Error.OutOfFuel \product l))
    (\fun (l : \List[Utf8]) . Result.Error (Error.OutOfFuel \product l)).

(* The three readers on one more unit of fuel, each calling the readers of
 * [R] for what it reads next.
 *)
(* Json.read.step *)
(* [Readers -> Readers] *)
Definition step := \fun (R : Readers) .
  read.Readers.introduction
    (\fun (l : \List[Utf8]) .
      let l' := List.drop.while test.whitespace l in
      match l' with
      | []     => Result.Error (Error.UnexpectedEnd \product [])
      | c :: r =>
          match Utf8.test.code.unit c 0x5b%byte with
          | true  =>
              match List.drop.while test.whitespace r with
              | []      => Result.Error (Error.UnexpectedEnd \product [])
              | d :: r' =>
                  match Utf8.test.code.unit d 0x5d%byte with
                  | true  => Result.Ok (Json.Array [] \product r')
                  | false =>
                      (Product.map.first Json.Array) \map (read.Readers.elements R r)
                  end
              end
          | false =>
              match Utf8.test.code.unit c 0x7b%byte with
              | true  =>
                  match List.drop.while test.whitespace r with
                  | []      => Result.Error (Error.UnexpectedEnd \product [])
                  | d :: r' =>
                      match Utf8.test.code.unit d 0x7d%byte with
                      | true  => Result.Ok (Json.Object [] \product r')
                      | false =>
                          (Product.map.first Json.Object)
                            \map (read.Readers.members R r)
                      end
                  end
              | false => read.primitive l'
              end
          end
      end)
    (\fun (l : \List[Utf8]) .
      match read.Readers.value R l with
      | Result.Error e           => Result.Error e
      | Result.Ok (v \product r) =>
          match List.drop.while test.whitespace r with
          | []      => Result.Error (Error.UnexpectedEnd \product [])
          | c :: r' =>
              match Utf8.test.code.unit c 0x2c%byte with
              | true  =>
                  (Product.map.first (\fun (vs : \List[Json]) . v :: vs))
                    \map (read.Readers.elements R r')
              | false =>
                  match Utf8.test.code.unit c 0x5d%byte with
                  | true  => Result.Ok ((v :: []) \product r')
                  | false => Result.Error (Error.UnexpectedCharacter \product (c :: r'))
                  end
              end
          end
      end)
    (\fun (l : \List[Utf8]) .
      match read.string (List.drop.while test.whitespace l) with
      | Result.Error e           => Result.Error e
      | Result.Ok (n \product r) =>
          match List.drop.while test.whitespace r with
          | []      => Result.Error (Error.UnexpectedEnd \product [])
          | c :: r' =>
              match Utf8.test.code.unit c 0x3a%byte with
              | false => Result.Error (Error.UnexpectedCharacter \product (c :: r'))
              | true  =>
                  match read.Readers.value R r' with
                  | Result.Error e                         => Result.Error e
                  | Result.Ok (v \product r'') =>
                      match List.drop.while test.whitespace r'' with
                      | []        => Result.Error (Error.UnexpectedEnd \product [])
                      | d :: r''' =>
                          match Utf8.test.code.unit d 0x2c%byte with
                          | true  =>
                              (Product.map.first
                                  (\fun (ms : \List[Utf8.String \Product Json]) .
                                    (n \product v) :: ms))
                                \map (read.Readers.members R r''')
                          | false =>
                              match Utf8.test.code.unit d 0x7d%byte with
                              | true  => Result.Ok (((n \product v) :: []) \product r''')
                              | false =>
                                  Result.Error (Error.UnexpectedCharacter \product (d :: r'''))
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
(* [\Nat.Fast -> Readers -> Readers] *)
Fixpoint iterate (fuel : \Nat.Fast) (R : Readers) : Readers :=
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
(* [\Nat.Fast -> \List[Utf8] -> Result (Error \Product \List[Utf8]) (Json \Product \List[Utf8])] *)
Definition value := \fun (fuel : \Nat.Fast) (l : \List[Utf8]) .
  read.Readers.value (read.iterate fuel read.exhausted) l.

(* The elements of an array after its opening bracket, each followed by a
 * comma or by the closing bracket, and what follows that bracket.
 *)
(* Json.read.elements *)
(* [\Nat.Fast -> \List[Utf8]
 *    -> Result (Error \Product \List[Utf8]) (\List[Json] \Product \List[Utf8])]
 *)
Definition elements := \fun (fuel : \Nat.Fast) (l : \List[Utf8]) .
  read.Readers.elements (read.iterate fuel read.exhausted) l.

(* The members of an object after its opening brace, each a name, a colon and
 * a value followed by a comma or by the closing brace, and what follows that
 * brace.
 *)
(* Json.read.members *)
(* [\Nat.Fast -> \List[Utf8]
 *    -> Result (Error \Product \List[Utf8])
 *         (\List[Utf8.String \Product Json] \Product \List[Utf8])]
 *)
Definition members := \fun (fuel : \Nat.Fast) (l : \List[Utf8]) .
  read.Readers.members (read.iterate fuel read.exhausted) l.

End read. (* Json.read *)

(* [base] and two more for each character of [l]. Every fuel from
 * [fuel 1 l] on is [fuel base l] for some [base].
 *)
(* Json.fuel *)
(* [\Nat.Fast -> \List[Utf8] -> \Nat.Fast] *)
Definition fuel := \fun (base : \Nat.Fast) (l : \List[Utf8]) .
  List.fold.right (\fun (_ : Utf8) (n : \Nat.Fast) . (\increment (\increment n))) base l.

(* Reading without fuel. The three readers become one descent, on which of
 * them runs and on what: [(l \coproduct _)] reads a value of [l],
 * [(_ \coproduct (l \coproduct _))] the elements after an opening bracket,
 * [(_ \coproduct (_ \coproduct l))] the members after an opening brace.
 * A call is measured by twice the length of its list, and one more for the
 * elements, which read their first value on the same list. Each answer comes
 * with the evidence that what follows it is a suffix of [l], which is what
 * lets the next call descend; the readers stand after the laws that evidence
 * is taken from.
 *)

#[local]
Abbreviation Key := ((\List[Utf8]) \Coproduct ((\List[Utf8]) \Coproduct (\List[Utf8]))).

(* What follows the answer [q] of a reader given [l] is a suffix of [l]. *)
(* Json.Suffix *)
(* [\forall {A : \Universe},
 *    \List[Utf8] -> Result (Error \Product \List[Utf8]) (A \Product \List[Utf8]) -> \Prop]
 *)
Definition Suffix := \fun {A : \Universe} (l : \List[Utf8])
    (q : Result (Error \Product \List[Utf8]) (A \Product \List[Utf8])) .
  \forall (v : A) (r : \List[Utf8]),
    q = Result.Ok (v \product r) -> \forsome (p : \List[Utf8]), l = p ++ r.

(* Json.measure *)
(* [Key -> \Nat0] *)
Definition measure := \fun (k : Key) .
  match k with
  | l \coproduct _                =>
      (Nat0.Fast.convert.into.nat0 (\cardinality l)
        \add Nat0.Fast.convert.into.nat0 (\cardinality l))
  | _ \coproduct (l \coproduct _) =>
      (\increment (Nat0.Fast.convert.into.nat0 (\cardinality l)
          \add Nat0.Fast.convert.into.nat0 (\cardinality l)))
  | _ \coproduct (_ \coproduct l) =>
      (Nat0.Fast.convert.into.nat0 (\cardinality l)
        \add Nat0.Fast.convert.into.nat0 (\cardinality l))
  end.

(* The answer of each reader with the evidence about what follows it. *)
(* Json.Answer *)
(* [Key -> \Universe] *)
Definition Answer := \fun (k : Key) .
  match k return \Universe with
  | l \coproduct _ =>
      \Sigma (r : Result (Error \Product \List[Utf8]) (Json \Product \List[Utf8])), Suffix l r
  | _ \coproduct (l \coproduct _) =>
      \Sigma (r : Result (Error \Product \List[Utf8]) (\List[Json] \Product \List[Utf8])), Suffix l
        r
  | _ \coproduct (_ \coproduct l) =>
      \Sigma
        (r : Result (Error \Product \List[Utf8])
          (\List[Utf8.String \Product Json] \Product \List[Utf8])),
        Suffix l r
  end.

Module Law1. (* Json.Law *)

Module refusal. (* Json.Law.refusal *)

(* A refusal that is one for want of fuel has [OutOfFuel] as its reason. *)
(* Json.Law.refusal.reason *)
Lemma reason
  : \forall {A : \Universe} {B : \Universe} {a : Error} {x : B} {r : B},
      @Result.Error (Error \Product B) A (a \product x)
      = Result.Error (Error.OutOfFuel \product r) ->
      a = Error.OutOfFuel.
Proof.
  intros A B a x r e.
  match (Product.Law.introduction.injectivity (Result.Law.error.injectivity &e)) with | ea _ end.
  ipso &ea.
Qed.

End refusal. (* Json.Law.refusal *)

Module classification. (* Json.Law.classification *)

Module null. (* Json.Law.classification.null *)

(* Json.Law.classification.null.specification *)
Theorem specification
  : \forall (j : Json), test.null j = true \Biconditional j = Json.Null.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l | l end.
    + quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    quod idem est.
Qed.

End null. (* Json.Law.classification.null *)

Module boolean. (* Json.Law.classification.boolean *)

(* Json.Law.classification.boolean.specification *)
Theorem specification
  : \forall (j : Json), test.boolean j = true \Biconditional \forsome (b : \Bool),
      j = Json.Boolean b.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l | l end.
    + ex &e quodlibet.
    + exists &b.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
  - intro h.
    match &h with | introduction b e end.
    leibniz &e in |- *.
    quod idem est.
Qed.

End boolean. (* Json.Law.classification.boolean *)

Module number. (* Json.Law.classification.number *)

(* Json.Law.classification.number.specification *)
Theorem specification
  : \forall (j : Json),
      test.number j = true
      \Biconditional \forsome (significand : Bin.Signed) (exponent : Bin.Signed),
            j = Json.Number significand exponent.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l | l end.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + exists &significand, &exponent.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
  - intro h.
    match &h with | introduction significand h' end.
    match &h' with | introduction exponent e end.
    leibniz &e in |- *.
    quod idem est.
Qed.

End number. (* Json.Law.classification.number *)

Module string. (* Json.Law.classification.string *)

(* Json.Law.classification.string.specification *)
Theorem specification
  : \forall (j : Json), test.string j = true \Biconditional \forsome (s : Utf8.String),
      j = Json.String s.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l | l end.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + exists &s.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
  - intro h.
    match &h with | introduction s e end.
    leibniz &e in |- *.
    quod idem est.
Qed.

End string. (* Json.Law.classification.string *)

Module array. (* Json.Law.classification.array *)

(* Json.Law.classification.array.specification *)
Theorem specification
  : \forall (j : Json), test.array j = true \Biconditional \forsome (l : \List[Json]),
      j = Json.Array l.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l | l end.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + exists &l.
      quod idem est.
    + ex &e quodlibet.
  - intro h.
    match &h with | introduction l e end.
    leibniz &e in |- *.
    quod idem est.
Qed.

End array. (* Json.Law.classification.array *)

Module object. (* Json.Law.classification.object *)

(* Json.Law.classification.object.specification *)
Theorem specification
  : \forall (j : Json),
      test.object j = true \Biconditional \forsome (l : \List[Utf8.String \Product Json]),
        j = Json.Object l.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l | l end.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + exists &l.
      quod idem est.
  - intro h.
    match &h with | introduction l e end.
    leibniz &e in |- *.
    quod idem est.
Qed.

End object. (* Json.Law.classification.object *)

End classification. (* Json.Law.classification *)

Module boolean. (* Json.Law.boolean *)

(* Json.Law.boolean.injectivity *)
Theorem injectivity
  : \forall {b1 : \Bool} {b2 : \Bool}, Json.Boolean b1 = Json.Boolean b2 -> b1 = b2.
Proof.
  intros b1 b2 e.
  congru boolean, e |- e'.
  simpl e'.
  ipso (Option.Law.some.injectivity e').
Qed.

(* Json.Law.boolean.specification *)
Theorem specification
  : \forall (j : Json) (b : \Bool), boolean j = Some b \Biconditional j = Json.Boolean b.
Proof.
  intros j b.
  divide et impera.
  - intro e.
    match &j with | | b' | significand exponent | s | l | l end.
    + ex &e quodlibet.
    + simpl &e.
      leibniz (Option.Law.some.injectivity &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    quod idem est.
Qed.

End boolean. (* Json.Law.boolean *)

Module number. (* Json.Law.number *)

(* Json.Law.number.injectivity *)
Theorem injectivity
  : \forall {significand1 : Bin.Signed} {exponent1 : Bin.Signed}
      {significand2 : Bin.Signed} {exponent2 : Bin.Signed},
      Json.Number significand1 exponent1 = Json.Number significand2 exponent2
      -> significand1 = significand2 \Conjunction exponent1 = exponent2.
Proof.
  intros significand1 exponent1 significand2 exponent2 e.
  congru number, e |- e'.
  simpl e'.
  ipso (Product.Law.introduction.injectivity (Option.Law.some.injectivity e')).
Qed.

(* Json.Law.number.specification *)
Theorem specification
  : \forall (j : Json) (significand : Bin.Signed) (exponent : Bin.Signed),
      number j = Some (significand \product exponent)
        \Biconditional j = Json.Number significand exponent.
Proof.
  intros j significand exponent.
  divide et impera.
  - intro e.
    match &j with | | b | significand' exponent' | s | l | l end.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + simpl &e.
      match (Product.Law.introduction.injectivity (Option.Law.some.injectivity &e)) with
      | em ex
      end.
      leibniz
        -> &em,
        -> &ex
        in |- *.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    quod idem est.
Qed.

End number. (* Json.Law.number *)

Module string. (* Json.Law.string *)

(* Json.Law.string.injectivity *)
Theorem injectivity
  : \forall {s1 : Utf8.String} {s2 : Utf8.String}, Json.String s1 = Json.String s2 -> s1 = s2.
Proof.
  intros s1 s2 e.
  congru string, e |- e'.
  simpl e'.
  ipso (Option.Law.some.injectivity e').
Qed.

(* Json.Law.string.specification *)
Theorem specification
  : \forall (j : Json) (s : Utf8.String), string j = Some s \Biconditional j = Json.String s.
Proof.
  intros j s.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s' | l | l end.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + simpl &e.
      leibniz (Option.Law.some.injectivity &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    quod idem est.
Qed.

End string. (* Json.Law.string *)

Module array. (* Json.Law.array *)

(* Json.Law.array.injectivity *)
Theorem injectivity
  : \forall {l1 : \List[Json]} {l2 : \List[Json]}, Json.Array l1 = Json.Array l2 -> l1 = l2.
Proof.
  intros l1 l2 e.
  congru array, e |- e'.
  simpl e'.
  ipso (Option.Law.some.injectivity e').
Qed.

(* Json.Law.array.specification *)
Theorem specification
  : \forall (j : Json) (l : \List[Json]), array j = Some l \Biconditional j = Json.Array l.
Proof.
  intros j l.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l' | l' end.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + simpl &e.
      leibniz (Option.Law.some.injectivity &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    quod idem est.
Qed.

End array. (* Json.Law.array *)

Module object. (* Json.Law.object *)

(* Json.Law.object.injectivity *)
Theorem injectivity
  : \forall {l1 : \List[Utf8.String \Product Json]} {l2 : \List[Utf8.String \Product Json]},
      Json.Object l1 = Json.Object l2 -> l1 = l2.
Proof.
  intros l1 l2 e.
  congru object, e |- e'.
  simpl e'.
  ipso (Option.Law.some.injectivity e').
Qed.

(* Json.Law.object.specification *)
Theorem specification
  : \forall (j : Json) (l : \List[Utf8.String \Product Json]),
      object j = Some l \Biconditional j = Json.Object l.
Proof.
  intros j l.
  divide et impera.
  - intro e.
    match &j with | | b | significand exponent | s | l' | l' end.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + simpl &e.
      leibniz (Option.Law.some.injectivity &e) in |- *.
      quod idem est.
  - intro e.
    leibniz &e in |- *.
    quod idem est.
Qed.

End object. (* Json.Law.object *)

Module member. (* Json.Law.member *)

(* Json.Law.member.absence *)
Theorem absence
  : \forall (name : Utf8.String) (j : Json), test.object j = false -> member name j = None.
Proof.
  intros name j e.
  match &j with | | b | significand exponent | s | l | l end.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ex &e quodlibet.
Qed.

(* The scan of the members answers what [Map.Avl.find] answers in the map
 * the members make. [Map.Avl.convert.from.list] folds the members into a
 * map from the left, so the proof runs over a map [m0] that stands for the
 * members already inserted.
 *)
(* Json.Law.member.projection *)
Theorem projection
  : \forall (name : Utf8.String) (l : \List[Utf8.String \Product Json]),
      member name (Json.Object l)
      = Map.Avl.find name (Map.Avl.convert.from.list l).
Proof.
  intros name l.
  let ins
    := \fun (m : Map.Avl Utf8.String Json) (p : Utf8.String \Product Json) .
        Map.Avl.insert ((\pi_1 p) \product (\pi_2 p)) m.
  lemma general
    : \forall (k : \List[Utf8.String \Product Json]) (m0 : Map.Avl Utf8.String Json),
        Map.Avl.find &name (List.fold.left &ins m0 k)
        = match member &name (Json.Object k) with
          | Some v => Some v
          | None   => Map.Avl.find &name m0
          end.
  {
    intro k.
    match &k with | | p k' by IH end per List.induction.
    - intro m0.
      quod idem est.
    - intro m0.
      lemma step
        : List.fold.left &ins &m0 (&p :: &k')%list = List.fold.left &ins (&ins &m0 &p) &k'.
      {
        quod idem est.
      }
      leibniz
        -> &step,
        -> (&IH (&ins &m0 &p))
        in |- *.
      lemma cons
        : member &name (Json.Object (&p :: &k')%list)
          = match member &name (Json.Object &k') with
            | Some v => Some v
            | None   =>
                match (&name == (\pi_1 &p)) with
                | true  => Some (\pi_2 &p)
                | false => None
                end
            end.
      {
        let proof u
          := List.Law.folding.right.case.recurrence
              (\fun (q : Utf8.String \Product Json) (later : Option Json) .
                match later with
                | Some _ => later
                | None   =>
                    match (&name == (\pi_1 q)) with
                    | true  => Some (\pi_2 q)
                    | false => None
                    end
                end)
              None &p &k'.
        match (member &name (Json.Object &k')) with | | v end |- e.
        + apply \delta-reduction member to &e |- *.
          apply \beta-reduction to &e |- *.
          apply \iota-reduction to &e |- *.
          leibniz
            -> &u,
            -> &e
            in |- *.
          quod idem est.
        + apply \delta-reduction member to &e |- *.
          apply \beta-reduction to &e |- *.
          apply \iota-reduction to &e |- *.
          leibniz
            -> &u,
            -> &e
            in |- *.
          quod idem est.
      }
      leibniz &cons in |- *.
      match (member &name (Json.Object &k')) with | | v end.
      + match (&name == (\pi_1 &p)) with | | end |- q.
        * let proof q'
            := modus aequans
                (Setoid.Decidable.reflection &name (\pi_1 &p)), &q.
          leibniz &q' in |- *.
          ipso (Map.Avl.Law.insertion.retrieval (\pi_1 &p) (\pi_2 &p) &m0).
        * let proof ne
            := modus aequans
                (Setoid.Decidable.Law.equality.refutation &name (\pi_1 &p)), &q.
          ipso
            (Map.Avl.Law.insertion.independence
              &name (\pi_1 &p) (\pi_2 &p) &m0 &ne).
      + quod idem est.
  }
  apply \delta-reduction Map.Avl.convert.from.list to |- *.
  apply \beta-reduction to |- *.
  let &ins in |- *.
  leibniz
    -> (&general &l (\empty : Map.Avl Utf8.String Json)),
    -> (Map.Avl.Law.emptiness Json &name)
    in |- *.
  match (member &name (Json.Object &l)) with | | v end; quod idem est.
Qed.

(* Json.Law.member.retrieval *)
Theorem retrieval
  : \forall (name : Utf8.String) (l : \List[Utf8.String \Product Json]) (v : Json),
      member name (Json.Object (List.append (name \product v) l)) = Some v.
Proof.
  intros name l v.
  leibniz (member.projection &name (List.append (&name \product &v) &l)) in |- *.
  ipso (Map.Avl.Law.conversion.list.retrieval &l &name &v).
Qed.

(* Json.Law.member.independence *)
Theorem independence
  : \forall (name : Utf8.String) (l : \List[Utf8.String \Product Json])
      (p : Utf8.String \Product Json),
      \neg (name = \pi_1 p) ->
      member name (Json.Object (List.append p l)) = member name (Json.Object l).
Proof.
  intros name l p ne.
  leibniz
    -> (member.projection &name (List.append &p &l)),
    -> (member.projection &name &l)
    in |- *.
  ipso (Map.Avl.Law.conversion.list.independence &l &p &name &ne).
Qed.

End member. (* Json.Law.member *)

Module selection. (* Json.Law.selection *)

(* Json.Law.selection.identity *)
Theorem identity : \forall (j : Json), select [] j = Some j.
Proof.
  intro j.
  quod idem est.
Qed.

Module composition. (* Json.Law.selection.composition *)

Module over. (* Json.Law.selection.composition.over *)

(* A path made of two selects what the second selects in what the first
 * selects.
 *)
(* Json.Law.selection.composition.over.concatenation *)
Theorem concatenation
  : \forall (p : Path) (q : Path) (j : Json),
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
    quod idem est.
  - intro j.
    leibniz (List.Law.concatenation.case.recurrence &s &p' &q) in |- *.
    simpl.
    match (child &s &j) with | | k end.
    + quod idem est.
    + ipso (&IH &k).
Qed.

End over. (* Json.Law.selection.composition.over *)

End composition. (* Json.Law.selection.composition *)

(* Json.Law.selection.name *)
Theorem name
  : \forall (n : Utf8.String) (j : Json), select (Selector.Name n :: []) j = member n j.
Proof.
  intros n j.
  unfold select, child in |- *.
  match (member &n &j) with | | k end; quod idem est.
Qed.

(* Json.Law.selection.index *)
Theorem index
  : \forall (i : \Nat0.Fast) (l : \List[Json]),
      select (Selector.Index i :: []) (Json.Array l) = List.nth i l.
Proof.
  intros i l.
  unfold select, child in |- *.
  match (List.nth &i &l) with | | k end; quod idem est.
Qed.

End selection. (* Json.Law.selection *)

Module equality. (* Json.Law.equality *)

(* A test that stops at [false] hands its continuation what the whole test would give. *)
#[local]
Lemma stop
  : \forall (c : \Bool) (x : \Bool) (y : \Bool) (k : \Bool -> \Bool),
      x = k y
      -> match c with
         | true  => x
         | false => k false
         end
         = k (match c with
              | true  => y
              | false => false
              end).
Proof.
  intros c x y k e.
  match &c with | true | false end.
  - ipso &e.
  - quod idem est.
Qed.

(* The loop of [equal_to] hands the answer [equal_to] gives to its continuation. *)
#[local]
Lemma loop
  : \forall (j1 : Json) (j2 : Json) (k : \Bool -> \Bool),
      (fix go (j1 : Json) (j2 : Json) (k : \Bool -> \Bool) : \Bool :=
        match j1, j2 with
        | Json.Null,         Json.Null         => k true
        | Json.Boolean b1,   Json.Boolean b2   => k (Bool.equal_to b1 b2)
        | Json.Number m1 x1, Json.Number m2 x2 => k ((m1 == m2) \and (x1 == x2))
        | Json.String s1,    Json.String s2    => k (s1 == s2)
        | Json.Array l1,     Json.Array l2     =>
            (fix walk (l1 : \List[Json]) (l2 : \List[Json]) (k : \Bool -> \Bool) : \Bool :=
              match l1, l2 with
              | [],        []        => k true
              | a1 :: l1', a2 :: l2' =>
                  go a1 a2 (\fun (x : \Bool) .
                    match x with
                    | true  => walk l1' l2' k
                    | false => k false
                    end)
              | _,         _         => k false
              end) l1 l2 k
        | Json.Object l1,    Json.Object l2    =>
            (fix walk (l1 : \List[Utf8.String \Product Json]) (l2 : \List[Utf8.String \Product Json])
              (k : \Bool -> \Bool) : \Bool :=
              match l1, l2 with
              | [],                         []                         => k true
              | (n1 \product v1) :: l1', (n2 \product v2) :: l2' =>
                  go v1 v2 (\fun (x : \Bool) .
                    match (n1 == n2) \and x with
                    | true  => walk l1' l2' k
                    | false => k false
                    end)
              | _,                          _                          => k false
              end) l1 l2 k
        | _,                 _                 => k false
        end)
        j1 j2 k
      = k (equal_to j1 j2).
Proof.
  intro j1.
  match &j1 with
  | Null | Boolean b | Number m x | String s | Array l all | Object l all
  end per Json.induction.
  - intros j2 k.
    match &j2 with | | b' | m' x' | s' | l' | l' end; quod idem est.
  - intros j2 k.
    match &j2 with | | b' | m' x' | s' | l' | l' end; quod idem est.
  - intros j2 k.
    match &j2 with | | b' | m' x' | s' | l' | l' end; quod idem est.
  - intros j2 k.
    match &j2 with | | b' | m' x' | s' | l' | l' end; quod idem est.
  - extro &all.
    match &l with | Nil | Cons a (l1 by IH) end per List.induction.
    + intros all j2 k.
      match &j2 with | | b' | m' x' | s' | l' | l' end; try? [quod idem est].
      match &l' with | Nil | Cons a' l1' end; quod idem est.
    + intros all j2 k.
      match &all with | at_a all1 end.
      match &j2 with | | b' | m' x' | s' | l' | l' end; try? [quod idem est].
      match &l' with | Nil | Cons a' l1' end; try? [quod idem est].
      ipso
        (trans (&at_a &a' _),
          (trans (equality.stop _ _ _ _ (&IH &all1 (Json.Array &l1') &k)),
            (symm (congru &k, (&at_a &a' _))))).
  - extro &all.
    match &l with | Nil | Cons p (l1 by IH) end per List.induction.
    + intros all j2 k.
      match &j2 with | | b' | m' x' | s' | l' | l' end; try? [quod idem est].
      match &l' with | Nil | Cons p' l1' end; quod idem est.
    + intros all j2 k.
      match &all with | at_p all1 end.
      match &p with | introduction n v end.
      match &j2 with | | b' | m' x' | s' | l' | l' end; try? [quod idem est].
      match &l' with | Nil | Cons p' l1' end; try? [quod idem est].
      match &p' with | introduction n' v' end.
      ipso
        (trans (&at_p &v' _),
          (trans (equality.stop _ _ _ _ (&IH &all1 (Json.Object &l1') &k)),
            (symm (congru &k, (&at_p &v' _))))).
Qed.

Module case. (* Json.Law.equality.case *)

Module base. (* Json.Law.equality.case.base *)

(* Json.Law.equality.case.base.null *)
Theorem null : equal_to Json.Null Json.Null = true.
Proof.
  quod idem est.
Qed.

(* Json.Law.equality.case.base.boolean *)
Theorem boolean
  : \forall (b1 : \Bool) (b2 : \Bool),
      equal_to (Json.Boolean b1) (Json.Boolean b2) = Bool.equal_to b1 b2.
Proof.
  intros b1 b2.
  quod idem est.
Qed.

(* Json.Law.equality.case.base.number *)
Theorem number
  : \forall (m1 : Bin.Signed) (x1 : Bin.Signed) (m2 : Bin.Signed) (x2 : Bin.Signed),
      equal_to (Json.Number m1 x1) (Json.Number m2 x2) = ((m1 == m2) \and (x1 == x2)).
Proof.
  intros m1 x1 m2 x2.
  quod idem est.
Qed.

(* Json.Law.equality.case.base.string *)
Theorem string
  : \forall (s1 : Utf8.String) (s2 : Utf8.String),
      equal_to (Json.String s1) (Json.String s2) = (s1 == s2).
Proof.
  intros s1 s2.
  quod idem est.
Qed.

End base. (* Json.Law.equality.case.base *)

Module recurrence. (* Json.Law.equality.case.recurrence *)

(* Json.Law.equality.case.recurrence.array *)
Theorem array
  : \forall (l1 : \List[Json]) (l2 : \List[Json]),
      equal_to (Json.Array l1) (Json.Array l2) = List.equal_to equal_to l1 l2.
Proof.
  intro l1.
  match &l1 with | Nil | Cons a (l by IH) end per List.induction;
    intro l2;
    match &l2 with | Nil | Cons b m end; try? [quod idem est].
  let proof facto
    := congru (\fun (x : \Bool) .
          match equal_to &a &b with
          | true  => x
          | false => false
          end),
        (&IH &m).
  ipso (trans (equality.loop &a &b _), &facto).
Qed.

(* Json.Law.equality.case.recurrence.object *)
Theorem object
  : \forall (l1 : \List[Utf8.String \Product Json]) (l2 : \List[Utf8.String \Product Json]),
      equal_to (Json.Object l1) (Json.Object l2)
      = List.equal_to (Product.equal_to ((==) \product equal_to)) l1 l2.
Proof.
  intro l1.
  match &l1 with | Nil | Cons p (l by IH) end per List.induction;
    intro l2.
  - match &l2 with | Nil | Cons q m end; quod idem est.
  - match &p with | introduction n v end.
    match &l2 with | Nil | Cons q m end; try? [quod idem est].
    match &q with | introduction n' v' end.
    let proof facto
      := congru (\fun (x : \Bool) .
            match (&n == &n') \and (equal_to &v &v') with
            | true  => x
            | false => false
            end),
          (&IH &m).
    ipso (trans (equality.loop &v &v' _), &facto).
Qed.

End recurrence. (* Json.Law.equality.case.recurrence *)

End case. (* Json.Law.equality.case *)

(* Json.Law.equality.reflection *)
Theorem reflection
  : \forall (j : Json) (k : Json), equal_to j k = true \Biconditional j = k.
Proof.
  intro j.
  match &j with
  | Null | Boolean b | Number significand exponent | String s | Array l all | Object l all
  end per Json.induction.
  - intro k.
    match &k with | | b' | significand' exponent' | s' | l' | l' end.
    + divide et impera; intro e; quod idem est.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | significand' exponent' | s' | l' | l' end.
    + divide et impera; intro e; ex &e quodlibet.
    + let proof rb := Bool.Law.equality.reflection &b &b'.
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
    match &k with | | b' | significand' exponent' | s' | l' | l' end.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + leibniz (equality.case.base.number &significand &exponent &significand' &exponent') in |- *.
      let proof rm
        : (&significand == &significand') = true \Biconditional &significand = &significand'
        := Setoid.Decidable.reflection &significand &significand'.
      let proof rx
        : (&exponent == &exponent') = true \Biconditional &exponent = &exponent'
        := Setoid.Decidable.reflection &exponent &exponent'.
      match (&significand == &significand') with | | end.
      * apply \delta-reduction (_ \and _) to |- *.
        apply \beta-reduction to |- *.
        let proof em := modus aequans &rm, (Identity.reflexivity true).
        divide et impera.
        --
          intro e.
          let proof ee := modus aequans &rx, &e.
          leibniz
            -> &em,
            -> &ee
            in |- *.
          quod idem est.
        --
          intro e.
          match (number.injectivity &e) with | _ ee end.
          ipso (modus aequans &rx, &ee).
      * apply \delta-reduction (_ \and _) to |- *.
        apply \beta-reduction to |- *.
        divide et impera.
        --
          quod est absurdum.
        --
          intro e.
          match (number.injectivity &e) with | em _ end.
          let proof t := modus aequans &rm, &em.
          ex &t quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | significand' exponent' | s' | l' | l' end.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + let proof rs
        : (&s == &s') = true \Biconditional &s = &s'
        := Setoid.Decidable.reflection &s &s'.
      divide et impera.
      * intro e.
        leibniz (modus aequans &rs, &e) in |- *.
        quod idem est.
      * intro e.
        ipso (modus aequans &rs, (string.injectivity &e)).
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | significand' exponent' | s' | l' | l' end.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + leibniz (equality.case.recurrence.array &l &l') in |- *.
      let proof r := List.Law.equality.local.reflection equal_to &l &all &l'.
      divide et impera.
      * intro e.
        leibniz (modus aequans &r, &e) in |- *.
        quod idem est.
      * intro e.
        ipso (modus aequans &r, (array.injectivity &e)).
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | significand' exponent' | s' | l' | l' end.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + lemma members
        : List.All
            (\fun (p : Utf8.String \Product Json) .
              \forall (q : Utf8.String \Product Json),
                Product.equal_to ((==) \product equal_to) p q = true \Biconditional p = q)
            &l.
      {
        ipso
          (List.Law.quantification.all.monotonicity
            (\fun (p : Utf8.String \Product Json)
              (h : \forall (k : Json),
                      equal_to (\pi_2 p) k = true \Biconditional \pi_2 p = k) .
              Product.Law.equality.local.reflection ((==) \product equal_to) p
                (\fun (n : Utf8.String) .
                  Setoid.Decidable.reflection (\pi_1 p) n)
                h)
            &all).
      }
      leibniz (equality.case.recurrence.object &l &l') in |- *.
      let proof r
        :=
          List.Law.equality.local.reflection (Product.equal_to ((==) \product equal_to)) &l &members
            &l'.
      divide et impera.
      * intro e.
        leibniz (modus aequans &r, &e) in |- *.
        quod idem est.
      * intro e.
        ipso (modus aequans &r, (object.injectivity &e)).
Qed.

End equality. (* Json.Law.equality *)

Module absorbing. (* Json.Law.absorbing *)

(* The walk over an array's elements hands what the list's reading gives to its
 * continuation, for any [g] that hands each element's reading to its continuation.
 *)
#[local]
Lemma elements
  : \forall {S : \Universe} {Code : \Universe} {H : Hasher S Code}
      (g : Json -> S -> (S -> S) -> S) (l : \List[Json]),
      List.All
        (\fun (b : Json) . \forall (s : S) (k : S -> S), g b s k = k (hash.absorb b s))
        l
      -> \forall (s : S) (k : S -> S),
        (fix walk (l : \List[Json]) (s : S) (k : S -> S) : S :=
          match l with
          | []      => k (Hasher.absorb false s)
          | a :: l' => g a (Hasher.absorb true s) (\fun (s' : S) . walk l' s' k)
          end) l s k
        = k (List.hash.absorb hash.absorb l s).
Proof.
  intros S Code H g l.
  match &l with | Nil | Cons a (l' by IH) end per List.induction;
    intros all s k.
  - quod idem est.
  - match &all with | at_a all' end.
    ipso (trans (&at_a _ _), (&IH &all' _ _)).
Qed.

(* The walk over an object's members hands what the list's reading gives to its
 * continuation, for any [g] that hands each value's reading to its continuation.
 *)
#[local]
Lemma members
  : \forall {S : \Universe} {Code : \Universe} {H : Hasher S Code}
      (g : Json -> S -> (S -> S) -> S) (l : \List[Utf8.String \Product Json]),
      List.All
        (\fun (p : Utf8.String \Product Json) .
          \forall (s : S) (k : S -> S), g (\pi_2 p) s k = k (hash.absorb (\pi_2 p) s))
        l
      -> \forall (s : S) (k : S -> S),
        (fix walk (l : \List[Utf8.String \Product Json]) (s : S) (k : S -> S) : S :=
          match l with
          | []                      => k (Hasher.absorb false s)
          | (n \product v) :: l' =>
              g v (Utf8.String.hash.absorb n (Hasher.absorb true s)) (\fun (s' : S) . walk l' s' k)
          end) l s k
        = k (List.hash.absorb
              (Product.hash.absorb (Utf8.String.hash.absorb \product hash.absorb)) l s).
Proof.
  intros S Code H g l.
  match &l with | Nil | Cons q (l' by IH) end per List.induction;
    intros all s k.
  - quod idem est.
  - match &all with | at_q all' end.
    match &q with | introduction n v end.
    ipso (trans (&at_q _ _), (&IH &all' _ _)).
Qed.

(* The loop of [hash.absorb] hands what [hash.absorb] gives to its continuation. *)
#[local]
Lemma loop
  : \forall {S : \Universe} {Code : \Universe} {H : Hasher S Code} (j : Json) (s : S) (k : S -> S),
      (fix go (j : Json) (s : S) (k : S -> S) : S :=
        match j with
        | Json.Null =>
            k (Hasher.absorb false (Hasher.absorb false (Hasher.absorb false s)))
        | Json.Boolean b =>
            k (Hasher.absorb b (Hasher.absorb true (Hasher.absorb false (Hasher.absorb false s))))
        | Json.Number m x =>
            k (Bin.Signed.hash.absorb x (Bin.Signed.hash.absorb m
                (Hasher.absorb false (Hasher.absorb true (Hasher.absorb false s)))))
        | Json.String t =>
            k (Utf8.String.hash.absorb t
                (Hasher.absorb true (Hasher.absorb true (Hasher.absorb false s))))
        | Json.Array l =>
            (fix walk (l : \List[Json]) (s : S) (k : S -> S) : S :=
              match l with
              | []      => k (Hasher.absorb false s)
              | a :: l' => go a (Hasher.absorb true s) (\fun (s' : S) . walk l' s' k)
              end) l (Hasher.absorb false (Hasher.absorb false (Hasher.absorb true s))) k
        | Json.Object l =>
            (fix walk (l : \List[Utf8.String \Product Json]) (s : S) (k : S -> S) : S :=
              match l with
              | []                      => k (Hasher.absorb false s)
              | (n \product v) :: l' =>
                  go v (Utf8.String.hash.absorb n (Hasher.absorb true s)) (\fun (s' : S) . walk l' s' k)
              end) l (Hasher.absorb true (Hasher.absorb false (Hasher.absorb true s))) k
        end)
        j s k
      = k (hash.absorb j s).
Proof.
  intros S Code H j.
  match &j with
  | Null | Boolean b | Number m x | String t | Array l all | Object l all
  end per Json.induction;
    intros s k; try? [quod idem est].
  - ipso (trans (absorbing.elements _ &l &all _ _),
      (symm (congru &k, (absorbing.elements _ &l &all _ _)))).
  - ipso (trans (absorbing.members _ &l &all _ _),
      (symm (congru &k, (absorbing.members _ &l &all _ _)))).
Qed.

Module case. (* Json.Law.absorbing.case *)

Module base. (* Json.Law.absorbing.case.base *)

(* Json.Law.absorbing.case.base.null *)
Theorem null
  : \forall {S : \Universe} {Code : \Universe} {H : Hasher S Code} (s : S),
      hash.absorb Json.Null s = Hasher.absorb false (Hasher.absorb false (Hasher.absorb false s)).
Proof.
  intros S Code H s.
  quod idem est.
Qed.

(* Json.Law.absorbing.case.base.boolean *)
Theorem boolean
  : \forall {S : \Universe} {Code : \Universe} {H : Hasher S Code} (b : \Bool) (s : S),
      hash.absorb (Json.Boolean b) s
      = Hasher.absorb b (Hasher.absorb true (Hasher.absorb false (Hasher.absorb false s))).
Proof.
  intros S Code H b s.
  quod idem est.
Qed.

(* Json.Law.absorbing.case.base.number *)
Theorem number
  : \forall {S : \Universe} {Code : \Universe} {H : Hasher S Code} (m : Bin.Signed) (x : Bin.Signed)
      (s : S),
      hash.absorb (Json.Number m x) s
      = Bin.Signed.hash.absorb x (Bin.Signed.hash.absorb m
          (Hasher.absorb false (Hasher.absorb true (Hasher.absorb false s)))).
Proof.
  intros S Code H m x s.
  quod idem est.
Qed.

(* Json.Law.absorbing.case.base.string *)
Theorem string
  : \forall {S : \Universe} {Code : \Universe} {H : Hasher S Code} (t : Utf8.String) (s : S),
      hash.absorb (Json.String t) s
      = Utf8.String.hash.absorb t (Hasher.absorb true (Hasher.absorb true (Hasher.absorb false s))).
Proof.
  intros S Code H t s.
  quod idem est.
Qed.

End base. (* Json.Law.absorbing.case.base *)

Module recurrence. (* Json.Law.absorbing.case.recurrence *)

(* Json.Law.absorbing.case.recurrence.array *)
Theorem array
  : \forall {S : \Universe} {Code : \Universe} {H : Hasher S Code} (l : \List[Json]) (s : S),
      hash.absorb (Json.Array l) s
      = List.hash.absorb hash.absorb l
          (Hasher.absorb false (Hasher.absorb false (Hasher.absorb true s))).
Proof.
  intros S Code H l s.
  let proof all
    := List.Law.quantification.all.backward.specification (l := &l)
        (\fun (b : Json) _ . absorbing.loop (H := &H) b).
  ipso (absorbing.elements _ &l &all _ _).
Qed.

(* Json.Law.absorbing.case.recurrence.object *)
Theorem object
  : \forall {S : \Universe} {Code : \Universe} {H : Hasher S Code}
      (l : \List[Utf8.String \Product Json]) (s : S),
      hash.absorb (Json.Object l) s
      = List.hash.absorb (Product.hash.absorb (Utf8.String.hash.absorb \product hash.absorb)) l
          (Hasher.absorb true (Hasher.absorb false (Hasher.absorb true s))).
Proof.
  intros S Code H l s.
  let proof all
    := List.Law.quantification.all.backward.specification (l := &l)
        (\fun (p : Utf8.String \Product Json) _ . absorbing.loop (H := &H) (\pi_2 p)).
  ipso (absorbing.members _ &l &all _ _).
Qed.

End recurrence. (* Json.Law.absorbing.case.recurrence *)

End case. (* Json.Law.absorbing.case *)

End absorbing. (* Json.Law.absorbing *)

Module fuel. (* Json.Law.fuel *)

Module case. (* Json.Law.fuel.case *)

(* Json.Law.fuel.case.recurrence *)
Theorem recurrence
  : \forall (f : \Nat.Fast) (c : Utf8) (l : \List[Utf8]),
      fuel f (c :: l) = (\increment (\increment (fuel f l))).
Proof.
  intros f c l.
  ipso (List.Law.folding.right.case.recurrence _ _ _ _).
Qed.

End case. (* Json.Law.fuel.case *)

(* Json.Law.fuel.successor *)
Theorem successor
  : \forall (f : \Nat.Fast) (l : \List[Utf8]),
      fuel (\increment f) l = (\increment (fuel f l)).
Proof.
  intros f l.
  match &l with | | c l' by IH end per List.induction.
  - quod idem est.
  - leibniz
      -> (fuel.case.recurrence (\increment &f) &c &l'),
      -> (fuel.case.recurrence &f &c &l'),
      -> &IH
      in |- *.
    quod idem est.
Qed.

(* Json.Law.fuel.concatenation *)
Theorem concatenation
  : \forall (f : \Nat.Fast) (p : \List[Utf8]) (r : \List[Utf8]),
      fuel f (p ++ r) = fuel (fuel f p) r.
Proof.
  intros f p r.
  match &p with | | c p' by IH end per List.induction.
  - quod idem est.
  - lemma step
      : fuel &f ((&c :: &p') ++ &r)
        = (\increment (\increment (fuel &f (&p' ++ &r)))).
    {
      leibniz (List.Law.concatenation.case.recurrence &c &p' &r) in |- *.
      ipso (fuel.case.recurrence &f &c (&p' ++ &r)).
    }
    leibniz
      -> &step,
      -> &IH,
      -> (fuel.case.recurrence &f &c &p')
      in |- *.
    leibniz (fuel.successor (\increment (fuel &f &p')) &r) in |- *.
    leibniz (fuel.successor (fuel &f &p') &r) in |- *.
    quod idem est.
Qed.

(* One more unit of fuel is one more [read.step]. *)
(* Json.Law.fuel.succession *)
Theorem succession
  : \forall (f : \Nat.Fast),
      read.iterate (\increment f) read.exhausted = read.step (read.iterate f read.exhausted).
Proof.
  lemma commutation
    : \forall (b : \Nat.Fast) (R : read.Readers),
        read.iterate b (read.step R) = read.step (read.iterate b R).
  {
    intro b.
    match &b with | | b' by IH | b' by IH end per Nat.Fast.induction.
    - intro R.
      quod idem est.
    - intro R.
      lemma facto
        : read.iterate &b' (read.iterate &b' (read.step &R))
          = read.step (read.iterate &b' (read.iterate &b' &R)).
      {
        leibniz
          -> (&IH &R),
          -> (&IH (read.iterate &b' &R))
          in |- *.
        quod idem est.
      }
      ipso facto.
    - intro R.
      lemma facto
        : read.step (read.iterate &b' (read.iterate &b' (read.step &R)))
          = read.step (read.step (read.iterate &b' (read.iterate &b' &R))).
      {
        leibniz
          -> (&IH &R),
          -> (&IH (read.iterate &b' &R))
          in |- *.
        quod idem est.
      }
      ipso facto.
  }
  lemma general
    : \forall (f : \Nat.Fast) (R : read.Readers),
        read.iterate (\increment f) R = read.step (read.iterate f R).
  {
    intro f.
    match &f with | | f' by IH | f' by IH end per Nat.Fast.induction.
    - intro R.
      quod idem est.
    - intro R.
      quod idem est.
    - intro R.
      lemma facto
        : read.iterate (\increment &f') (read.iterate (\increment &f') &R)
          = read.step (read.step (read.iterate &f' (read.iterate &f' &R))).
      {
        euclid read.iterate (\increment &f') (read.iterate (\increment &f') &R)
          = read.iterate (\increment &f') (read.step (read.iterate &f' &R))   per &IH &R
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
(* Json.Law.fuel.decomposition *)
Theorem decomposition
  : \forall (g : \Nat.Fast) (R : read.Readers),
      \forsome (R' : read.Readers), read.iterate g R = read.step R'.
Proof.
  intro g.
  match &g with | | g' by IH | g' by IH end per Nat.Fast.induction.
  - intro R.
    exists &R.
    quod idem est.
  - intro R.
    ipso (&IH (read.iterate &g' &R)).
  - intro R.
    exists (read.iterate &g' (read.iterate &g' &R)).
    quod idem est.
Qed.

End fuel. (* Json.Law.fuel *)

Module quotation. (* Json.Law.quotation *)

(* The text of [quote s]: a quote, the characters of [s] escaped, and a quote. *)
(* Json.Law.quotation.specification *)
Theorem specification
  : \forall (s : Utf8.String),
      Utf8.String.convert.into.list (quote s)
      = """"%utf8c
        :: (Utf8.String.convert.into.list
              (List.fold.right (\fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
                Utf8.String.empty (Utf8.String.convert.into.list s))
            ++ """"%utf8c :: []).
Proof.
  intro s.
  quod idem est.
Qed.

End quotation. (* Json.Law.quotation *)

(* The characters of a numeral [K k] that open with [c], written before [l],
 * are [c] before the characters of [k] and [l].
 *)
(* Json.Law.dec_prefix *)
#[local]
Lemma dec_prefix
  : \forall {c : Utf8} {K : Literal.DEC.Unsigned -> Literal.DEC.Unsigned} {k : Literal.DEC.Unsigned}
        (l : \List[Utf8]),
      Utf8.String.convert.into.list (Utf8.String.convert.from.dec (K k))
      = c :: Utf8.String.convert.into.list (Utf8.String.convert.from.dec k)
      -> Utf8.String.convert.into.list (Utf8.String.convert.from.dec (K k)) ++ l
         = c :: (Utf8.String.convert.into.list (Utf8.String.convert.from.dec k) ++ l).
Proof.
  intros c K k l e.
  leibniz
    -> &e,
    -> (List.Law.concatenation.case.recurrence &c
          (Utf8.String.convert.into.list (Utf8.String.convert.from.dec &k)) &l)
    in |- *.
  quod idem est.
Qed.

(* A list that is [c :: t], before [l], is [c] before [t] and [l]. *)
(* Json.Law.head_exposure *)
#[local]
Lemma head_exposure
  : \forall (x : \List[Utf8]) (t : \List[Utf8]) (l : \List[Utf8]) (c : Utf8),
      x = c :: t -> x ++ l = c :: (t ++ l).
Proof.
  intros x t l c e.
  leibniz &e in |- *.
  ipso (List.Law.concatenation.case.recurrence &c &t &l).
Qed.

(* A text [t] of the one character [c], before [s] and [l], is [c] before the
 * characters of [s] and [l].
 *)
(* Json.Law.character_prefix *)
#[local]
Lemma character_prefix
  : \forall (t : Utf8.String) (c : Utf8) (s : Utf8.String) (l : \List[Utf8]),
      Utf8.String.convert.into.list t = c :: []
      -> Utf8.String.convert.into.list (t ++ s)%utf8 ++ l
         = c :: (Utf8.String.convert.into.list s ++ l).
Proof.
  intros t c s l e.
  let proof d
    : Utf8.String.convert.into.list (&t ++ &s)%utf8 ++ &l
      = (Utf8.String.convert.into.list &t ++ Utf8.String.convert.into.list &s) ++ &l
    := Identity.reflexivity _.
  leibniz
    -> &d,
    -> &e,
    -> (List.Law.concatenation.case.recurrence &c [] (Utf8.String.convert.into.list &s))
    in |- *.
  ipso (List.Law.concatenation.case.recurrence &c (Utf8.String.convert.into.list &s) &l).
Qed.

(* A reader that does not refuse hands back a suffix of what it was given,
 * [\forsome (p : \List[Utf8]), l = p ++ r]; the laws named [consumption] say
 * so for each reader.
 *)
Module generation. (* Json.Law.generation *)

Module utf8. (* Json.Law.generation.utf8 *)

Module string. (* Json.Law.generation.utf8.string *)

(* The walk over an array's elements after the first hands its text to its continuation,
 * for any [g] that hands each element's text to its continuation.
 *)
#[local]
Lemma elements
  : \forall (g : Json -> (Utf8.String -> Utf8.String) -> Utf8.String) (l : \List[Json]),
      List.All
        (\fun (b : Json) .
          \forall (k : Utf8.String -> Utf8.String), g b k = k (generator.utf8.string b))
        l
      -> \forall (k : Utf8.String -> Utf8.String),
        (fix others (l : \List[Json]) (k : Utf8.String -> Utf8.String) : Utf8.String :=
          match l with
          | []      => k "]"%utf8
          | b :: l' =>
              g b (\fun (y : Utf8.String) .
                others l' (\fun (z : Utf8.String) . k ("," ++ y ++ z)%utf8))
          end) l k
        = k ((fix others (l : \List[Json]) : Utf8.String :=
               match l with
               | []      => "]"%utf8
               | b :: l' => ("," ++ generator.utf8.string b ++ others l')%utf8
               end) l).
Proof.
  intros g l.
  match &l with | Nil | Cons b (l' by IH) end per List.induction;
    intros all k.
  - quod idem est.
  - match &all with | at_b all' end.
    ipso (trans (&at_b _), (&IH &all' _)).
Qed.

(* The walk over an object's members after the first hands its text to its
 * continuation, for any [g] that hands each value's text to its continuation.
 *)
#[local]
Lemma members
  : \forall (g : Json -> (Utf8.String -> Utf8.String) -> Utf8.String)
      (l : \List[Utf8.String \Product Json]),
      List.All
        (\fun (p : Utf8.String \Product Json) .
          \forall (k : Utf8.String -> Utf8.String),
            g (\pi_2 p) k = k (generator.utf8.string (\pi_2 p)))
        l
      -> \forall (k : Utf8.String -> Utf8.String),
        (fix others (l : \List[Utf8.String \Product Json]) (k : Utf8.String -> Utf8.String)
          : Utf8.String :=
          match l with
          | []      => k "}"%utf8
          | q :: l' =>
              match q with
              | n' \product v' =>
                  g v' (\fun (y : Utf8.String) .
                    others l' (\fun (z : Utf8.String) .
                      k ("," ++ (quote n' ++ ":" ++ y) ++ z)%utf8))
              end
          end) l k
        = k ((fix others (l : \List[Utf8.String \Product Json]) : Utf8.String :=
               match l with
               | []      => "}"%utf8
               | q :: l' =>
                   ("," ++
                     match q with
                     | n \product v => (quote n ++ ":" ++ generator.utf8.string v)%utf8
                     end ++
                     others l')%utf8
               end) l).
Proof.
  intros g l.
  match &l with | Nil | Cons q (l' by IH) end per List.induction;
    intros all k.
  - quod idem est.
  - match &all with | at_q all' end.
    match &q with | introduction n v end.
    ipso (trans (&at_q _), (&IH &all' _)).
Qed.

(* The loop of [generator.utf8.string] hands the text it gives to its continuation. *)
#[local]
Lemma loop
  : \forall (j : Json) (k : Utf8.String -> Utf8.String),
      (fix go (j : Json) (k : Utf8.String -> Utf8.String) : Utf8.String :=
        match j with
        | Json.Null           => k "null"%utf8
        | Json.Boolean b      =>
            k (match b with
               | true  => "true"%utf8
               | false => "false"%utf8
               end)
        | Json.Number m x     =>
            let signed := \fun (n : Bin.Signed) .
              match n with
              | Bin.Signed.Negative p =>
                  ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p))%utf8
              | Bin.Signed.Zero       => "0"%utf8
              | Bin.Signed.Positive p => Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p)
              end in
            k (match x with
               | Bin.Signed.Zero => signed m
               | _               => (signed m ++ "e" ++ signed x)%utf8
               end)
        | Json.String s       => k (quote s)
        | Json.Array []       => k "[]"%utf8
        | Json.Array (a :: l) =>
            go a (\fun (x : Utf8.String) .
              (fix others (l : \List[Json]) (k : Utf8.String -> Utf8.String) : Utf8.String :=
                match l with
                | []      => k "]"%utf8
                | b :: l' =>
                    go b (\fun (y : Utf8.String) .
                      others l' (\fun (z : Utf8.String) . k ("," ++ y ++ z)%utf8))
                end) l (\fun (z : Utf8.String) . k ("[" ++ x ++ z)%utf8))
        | Json.Object []       => k "{}"%utf8
        | Json.Object (p :: l) =>
            match p with
            | n \product v =>
                go v (\fun (x : Utf8.String) .
                  (fix others (l : \List[Utf8.String \Product Json])
                    (k : Utf8.String -> Utf8.String) : Utf8.String :=
                    match l with
                    | []      => k "}"%utf8
                    | q :: l' =>
                        match q with
                        | n' \product v' =>
                            go v' (\fun (y : Utf8.String) .
                              others l' (\fun (z : Utf8.String) .
                                k ("," ++ (quote n' ++ ":" ++ y) ++ z)%utf8))
                        end
                    end) l (\fun (z : Utf8.String) . k ("{" ++ (quote n ++ ":" ++ x) ++ z)%utf8))
            end
        end)
        j k
      = k (generator.utf8.string j).
Proof.
  intro j.
  match &j with
  | Null | Boolean b | Number m x | String s | Array l all | Object l all
  end per Json.induction;
    intro k; try? [quod idem est].
  - match &l with | Nil | Cons a l' end; try? [quod idem est].
    match &all with | at_a all' end.
    ipso
      (trans (trans (&at_a _), (generation.utf8.string.elements _ &l' &all' _)),
        (symm (congru &k, (trans (&at_a _), (generation.utf8.string.elements _ &l' &all' _))))).
  - match &l with | Nil | Cons p l' end; try? [quod idem est].
    match &all with | at_p all' end.
    match &p with | introduction n v end.
    ipso
      (trans (trans (&at_p _), (generation.utf8.string.members _ &l' &all' _)),
        (symm (congru &k, (trans (&at_p _), (generation.utf8.string.members _ &l' &all' _))))).
Qed.

Module case. (* Json.Law.generation.utf8.string.case *)

Module base. (* Json.Law.generation.utf8.string.case.base *)

(* Json.Law.generation.utf8.string.case.base.null *)
Theorem null : generator.utf8.string Json.Null = "null"%utf8.
Proof.
  quod idem est.
Qed.

(* Json.Law.generation.utf8.string.case.base.boolean *)
Theorem boolean
  : \forall (b : \Bool),
      generator.utf8.string (Json.Boolean b)
      = match b with
        | true  => "true"%utf8
        | false => "false"%utf8
        end.
Proof.
  intro b.
  quod idem est.
Qed.

(* Json.Law.generation.utf8.string.case.base.number *)
Theorem number
  : \forall (m : Bin.Signed) (x : Bin.Signed),
      generator.utf8.string (Json.Number m x)
      = let signed := \fun (n : Bin.Signed) .
          match n with
          | Bin.Signed.Negative p =>
              ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p))%utf8
          | Bin.Signed.Zero       => "0"%utf8
          | Bin.Signed.Positive p => Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p)
          end in
        match x with
        | Bin.Signed.Zero => signed m
        | _               => (signed m ++ "e" ++ signed x)%utf8
        end.
Proof.
  intros m x.
  quod idem est.
Qed.

(* Json.Law.generation.utf8.string.case.base.string *)
Theorem string : \forall (s : Utf8.String), generator.utf8.string (Json.String s) = quote s.
Proof.
  intro s.
  quod idem est.
Qed.

(* Json.Law.generation.utf8.string.case.base.array *)
Theorem array : generator.utf8.string (Json.Array []) = "[]"%utf8.
Proof.
  quod idem est.
Qed.

(* Json.Law.generation.utf8.string.case.base.object *)
Theorem object : generator.utf8.string (Json.Object []) = "{}"%utf8.
Proof.
  quod idem est.
Qed.

End base. (* Json.Law.generation.utf8.string.case.base *)

Module recurrence. (* Json.Law.generation.utf8.string.case.recurrence *)

(* Json.Law.generation.utf8.string.case.recurrence.array *)
Theorem array
  : \forall (a : Json) (l : \List[Json]),
      generator.utf8.string (Json.Array (a :: l))
      = ("[" ++ generator.utf8.string a ++
          (fix others (l : \List[Json]) : Utf8.String :=
            match l with
            | []      => "]"%utf8
            | b :: l' => ("," ++ generator.utf8.string b ++ others l')%utf8
            end) l)%utf8.
Proof.
  intros a l.
  let proof all
    := List.Law.quantification.all.backward.specification (l := &l)
        (\fun (b : Json) _ . generation.utf8.string.loop b).
  ipso (trans (generation.utf8.string.loop &a _), (generation.utf8.string.elements _ &l &all _)).
Qed.

(* Json.Law.generation.utf8.string.case.recurrence.object *)
Theorem object
  : \forall (n : Utf8.String) (v : Json) (l : \List[Utf8.String \Product Json]),
      generator.utf8.string (Json.Object ((n \product v) :: l))
      = ("{" ++
          (quote n ++ ":" ++ generator.utf8.string v)%utf8 ++
          (fix others (l : \List[Utf8.String \Product Json]) : Utf8.String :=
            match l with
            | []      => "}"%utf8
            | q :: l' =>
                ("," ++
                  match q with
                  | n \product v => (quote n ++ ":" ++ generator.utf8.string v)%utf8
                  end ++
                  others l')%utf8
            end) l)%utf8.
Proof.
  intros n v l.
  let proof all
    := List.Law.quantification.all.backward.specification (l := &l)
        (\fun (p : Utf8.String \Product Json) _ . generation.utf8.string.loop (\pi_2 p)).
  ipso (trans (generation.utf8.string.loop &v _), (generation.utf8.string.members _ &l &all _)).
Qed.

End recurrence. (* Json.Law.generation.utf8.string.case.recurrence *)

End case. (* Json.Law.generation.utf8.string.case *)

End string. (* Json.Law.generation.utf8.string *)

End utf8. (* Json.Law.generation.utf8 *)

End generation. (* Json.Law.generation *)

Module reading. (* Json.Law.reading *)

Module whitespace. (* Json.Law.reading.whitespace *)

(* Json.Law.reading.whitespace.consumption *)
Theorem consumption
  : \forall (l : \List[Utf8]), \forsome (p : \List[Utf8]),
      l = p ++ List.drop.while test.whitespace l.
Proof.
  intro l.
  ipso (List.Law.dropping.while.suffix test.whitespace l).
Qed.

End whitespace. (* Json.Law.reading.whitespace *)

Module literal. (* Json.Law.reading.literal *)

(* Json.Law.reading.literal.consumption *)
Theorem consumption
  : \forall (w : \List[Utf8]) (l : \List[Utf8]) (r : \List[Utf8]),
      read.literal w l = Result.Ok r -> \forsome (p : \List[Utf8]), l = p ++ r.
Proof.
  intro w.
  match &w with | | x w' by IH end per List.induction.
  - intros l r e.
    simpl &e.
    exists [].
    ipso (Result.Law.ok.injectivity &e).
  - intros l r e.
    match &l with | | c l' end.
    + ex &e quodlibet.
    + simpl &e.
      match (&c == &x) with | | end.
      * match (&IH &l' &r &e) with | introduction p e' end.
        exists (&c :: &p).
        leibniz?
          (List.Law.concatenation.case.recurrence &c &p &r),
          &e'
          in |- *.
        quod idem est.
      * ex &e quodlibet.
Qed.

(* Json.Law.reading.literal.inexhaustibility *)
Theorem inexhaustibility
  : \forall (w : \List[Utf8]) (l : \List[Utf8]) (r : \List[Utf8]),
      \neg (read.literal w l = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intro w.
  match &w with | | x w' by IH end per List.induction.
  - quod est absurdum.
  - intros l r e.
    match &l with | | c l' end.
    + ex (refusal.reason &e) quodlibet.
    + simpl &e.
      match (&c == &x) with | | end.
      * ipso (&IH &l' &r &e).
      * ex (refusal.reason &e) quodlibet.
Qed.

End literal. (* Json.Law.reading.literal *)

Module digits. (* Json.Law.reading.digits *)

(* The loop of [read.digits], started with the digits [ds] in hand, gives the digits it reads
 * with [ds] applied around them.
 *)
#[local]
Lemma loop
  : \forall (m : \List[Utf8]) (ds : \List[Literal.DEC.Unsigned -> Literal.DEC.Unsigned]),
      Product.map.first
        (List.fold.left
          (\fun (d : Literal.DEC.Unsigned) (digit : Literal.DEC.Unsigned -> Literal.DEC.Unsigned) .
            digit d)
          Literal.DEC.Unsigned.End)
        ((fix go (m : \List[Utf8]) (ds : \List[Literal.DEC.Unsigned -> Literal.DEC.Unsigned])
            : \List[Literal.DEC.Unsigned -> Literal.DEC.Unsigned] \Product \List[Utf8] :=
            match m with
            | []      => (ds \product [])
            | c :: m' =>
                match Utf8.convert.into.dec c with
                | Some digit => go m' (digit :: ds)
                | None       => (ds \product m)
                end
            end)
          m ds)
      = Product.map.first
          (\fun (e : Literal.DEC.Unsigned) .
            List.fold.left
              (\fun (d : Literal.DEC.Unsigned) (digit : Literal.DEC.Unsigned -> Literal.DEC.Unsigned) .
                digit d)
              e ds)
          (read.digits m).
Proof.
  intro m.
  match &m with | Nil | Cons c (m' by IH) end per List.induction; intro ds.
  - quod idem est.
  - apply \delta-reduction read.digits to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    apply \beta-reduction to |- *.
    apply \iota-reduction to |- *.
    match (Utf8.convert.into.dec &c) with | None | Some digit end; try? [quod idem est].
    leibniz
      -> (&IH (&digit :: &ds)),
      -> (&IH (&digit :: []))
      in |- *.
    match (read.digits &m') with | u v end.
    quod idem est.
Qed.

Module case. (* Json.Law.reading.digits.case *)

(* Json.Law.reading.digits.case.base *)
Theorem base : read.digits [] = (Literal.DEC.Unsigned.End \product []).
Proof.
  quod idem est.
Qed.

(* Json.Law.reading.digits.case.recurrence *)
Theorem recurrence
  : \forall (c : Utf8) (l : \List[Utf8]),
      read.digits (c :: l)
      = match Utf8.convert.into.dec c with
        | Some digit => Product.map.first digit (read.digits l)
        | None       => (Literal.DEC.Unsigned.End \product (c :: l))
        end.
Proof.
  intros c l.
  apply \delta-reduction read.digits to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (Utf8.convert.into.dec &c) with | None | Some digit end; try? [quod idem est].
  ipso (reading.digits.loop &l (&digit :: [])).
Qed.

End case. (* Json.Law.reading.digits.case *)

(* [read.digits] reads back the digits [Utf8.String.convert.from.dec] writes,
 * when no digit follows them.
 *)
(* Json.Law.reading.digits.inversion *)
Theorem inversion
  : \forall (d : Literal.DEC.Unsigned) (l : \List[Utf8]),
      read.digits l = (Literal.DEC.Unsigned.End \product l) ->
      read.digits (Utf8.String.convert.into.list (Utf8.String.convert.from.dec d) ++ l)
        = (d \product l).
Proof.
  intros d l h.
  lemma step
    : \forall (c : Utf8) (k : Literal.DEC.Unsigned),
        read.digits ((c :: Utf8.String.convert.into.list (Utf8.String.convert.from.dec k)) ++ &l)
        = match Utf8.convert.into.dec c with
          | Some digit =>
              Product.map.first digit
                (read.digits (Utf8.String.convert.into.list (Utf8.String.convert.from.dec k) ++ &l))
          | None =>
              (Literal.DEC.Unsigned.End
                \product (c :: (Utf8.String.convert.into.list (Utf8.String.convert.from.dec k) ++ &l)))
          end.
  {
    intros c k.
    leibniz
      (List.Law.concatenation.case.recurrence c
        (Utf8.String.convert.into.list (Utf8.String.convert.from.dec k)) &l)
      in |- *.
    ipso
      (reading.digits.case.recurrence c
        (Utf8.String.convert.into.list (Utf8.String.convert.from.dec k) ++ &l)).
  }
  match &d with
  | | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  end per Literal.DEC.Unsigned.induction.
  - ipso &h.
  - leibniz (Utf8.String.Law.conversion.dec.case.recurrence.zero &d') in |- *.
    ipso (trans (&step "0"%utf8c &d'), (congru (Product.map.first _), &IH)).
  - leibniz (Utf8.String.Law.conversion.dec.case.recurrence.one &d') in |- *.
    ipso (trans (&step "1"%utf8c &d'), (congru (Product.map.first _), &IH)).
  - leibniz (Utf8.String.Law.conversion.dec.case.recurrence.two &d') in |- *.
    ipso (trans (&step "2"%utf8c &d'), (congru (Product.map.first _), &IH)).
  - leibniz (Utf8.String.Law.conversion.dec.case.recurrence.three &d') in |- *.
    ipso (trans (&step "3"%utf8c &d'), (congru (Product.map.first _), &IH)).
  - leibniz (Utf8.String.Law.conversion.dec.case.recurrence.four &d') in |- *.
    ipso (trans (&step "4"%utf8c &d'), (congru (Product.map.first _), &IH)).
  - leibniz (Utf8.String.Law.conversion.dec.case.recurrence.five &d') in |- *.
    ipso (trans (&step "5"%utf8c &d'), (congru (Product.map.first _), &IH)).
  - leibniz (Utf8.String.Law.conversion.dec.case.recurrence.six &d') in |- *.
    ipso (trans (&step "6"%utf8c &d'), (congru (Product.map.first _), &IH)).
  - leibniz (Utf8.String.Law.conversion.dec.case.recurrence.seven &d') in |- *.
    ipso (trans (&step "7"%utf8c &d'), (congru (Product.map.first _), &IH)).
  - leibniz (Utf8.String.Law.conversion.dec.case.recurrence.eight &d') in |- *.
    ipso (trans (&step "8"%utf8c &d'), (congru (Product.map.first _), &IH)).
  - leibniz (Utf8.String.Law.conversion.dec.case.recurrence.nine &d') in |- *.
    ipso (trans (&step "9"%utf8c &d'), (congru (Product.map.first _), &IH)).
Qed.

(* Json.Law.reading.digits.consumption *)
Theorem consumption
  : \forall (l : \List[Utf8]), \forsome (p : \List[Utf8]), l = p ++ \pi_2 (read.digits l).
Proof.
  intro l.
  match &l with | | c l' by IH end per List.induction.
  - exists [].
    quod idem est.
  - leibniz (reading.digits.case.recurrence &c &l') in |- *.
    match (Utf8.convert.into.dec &c) with | | digit end.
    + exists [].
      quod idem est.
    + match (read.digits &l') with | d r end.
      simpl &IH |- *.
      match &IH with | introduction p e end.
      exists (&c :: &p).
      ipso (trans (congru (List.Cons &c), &e), (symm (List.Law.concatenation.case.recurrence &c &p _))).
Qed.

(* A reader that refuses no digits by a [z] that is no value and keeps what
 * follows them otherwise hands back a suffix.
 *)
Module nonempty. (* Json.Law.reading.digits.nonempty *)

(* Json.Law.reading.digits.nonempty.consumption *)
Lemma consumption
  : \forall {A : \Universe} {B : \Universe} (F : Literal.DEC.Unsigned -> A)
      (z : Result B (A \Product \List[Utf8])) (m : \List[Utf8]) (y : A) (r : \List[Utf8]),
      (\forall (q : A \Product \List[Utf8]), \neg (z = Result.Ok q)) ->
      match read.digits m with
      | Literal.DEC.Unsigned.End \product _ => z
      | x \product l'' => Result.Ok ((F x) \product l'')
      end = Result.Ok (y \product r) ->
      \forsome (p : \List[Utf8]), m = p ++ r.
Proof.
  intros A B F z m y r nz e.
  let proof d := reading.digits.consumption &m.
  match (read.digits &m) with | d' r' end.
  simpl &d.
  match &d' with | | t | t | t | t | t | t | t | t | t | t end.
  - ex (&nz (&y \product &r) &e) quodlibet.
  - match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    leibniz (symm &er) in |- *.
    ipso &d.
  - match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    leibniz (symm &er) in |- *.
    ipso &d.
  - match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    leibniz (symm &er) in |- *.
    ipso &d.
  - match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    leibniz (symm &er) in |- *.
    ipso &d.
  - match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    leibniz (symm &er) in |- *.
    ipso &d.
  - match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    leibniz (symm &er) in |- *.
    ipso &d.
  - match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    leibniz (symm &er) in |- *.
    ipso &d.
  - match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    leibniz (symm &er) in |- *.
    ipso &d.
  - match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    leibniz (symm &er) in |- *.
    ipso &d.
  - match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    leibniz (symm &er) in |- *.
    ipso &d.
Qed.

(* The refusal of a reader that finds no digit at the front of [m] is no
 * value.
 *)
(* Json.Law.reading.digits.nonempty.refusal *)
Lemma refusal
  : \forall {A : \Universe} (m : \List[Utf8]) (q : A \Product \List[Utf8]),
      \neg (match m with
         | []      => Result.Error (Error.UnexpectedEnd \product [])
         | d :: l' => Result.Error (Error.UnexpectedCharacter \product (d :: l'))
         end = Result.Ok q).
Proof.
  intros A m q e.
  match &m with | | d l' end; ex &e quodlibet.
Qed.

(* A reader that refuses no digits where the digit should be never refuses
 * for want of fuel.
 *)
(* Json.Law.reading.digits.nonempty.inexhaustibility *)
Lemma inexhaustibility
  : \forall {A : \Universe} (F : Literal.DEC.Unsigned -> A) (m : \List[Utf8]) (r : \List[Utf8]),
      \neg (match read.digits m with
         | Literal.DEC.Unsigned.End \product _ =>
            match m with
            | []      => Result.Error (Error.UnexpectedEnd \product [])
            | d :: l' => Result.Error (Error.UnexpectedCharacter \product (d :: l'))
            end
         | x \product l'' => Result.Ok ((F x) \product l'')
         end = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros A F m r e.
  match (read.digits &m) with | d' r' end.
  match &d' with | | t | t | t | t | t | t | t | t | t | t end; try? [ex &e quodlibet].
  match &m with | | d l' end; ex (refusal.reason &e) quodlibet.
Qed.

End nonempty. (* Json.Law.reading.digits.nonempty *)

End digits. (* Json.Law.reading.digits *)

Module integer. (* Json.Law.reading.integer *)

(* [read.integer] reads back the digits of a [Nat.Fast], when no digit follows
 * them: they open with a digit from 1, so they are not taken for a [0].
 *)
(* Json.Law.reading.integer.inversion *)
Theorem inversion
  : \forall (p : \Nat.Fast) (l : \List[Utf8]),
      read.digits l = (Literal.DEC.Unsigned.End \product l) ->
      read.integer
        (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p))
          ++ l)
      = Result.Ok ((Nat.Fast.convert.into.dec p) \product l).
Proof.
  intros p l h.
  let proof positive := Nat.Fast.Law.dec.leading.positivity &p.
  let proof digits := reading.digits.inversion (Nat.Fast.convert.into.dec &p) &l &h.
  apply \delta-reduction read.integer to |- *.
  apply \beta-reduction to |- *.
  leibniz &digits in |- *.
  match (Nat.Fast.convert.into.dec &p) with | | d | d | d | d | d | d | d | d | d | d end.
  - ex &positive quodlibet.
  - ex &positive quodlibet.
  - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.one &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.two &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.three &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.four &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.five &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.six &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.seven &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.eight &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.nine &d)) in |- *.
    quod idem est.
Qed.

(* Json.Law.reading.integer.consumption *)
Theorem consumption
  : \forall (l : \List[Utf8]) (i : Literal.DEC.Unsigned) (r : \List[Utf8]),
      read.integer l = Result.Ok (i \product r) -> \forsome (p : \List[Utf8]), l = p ++ r.
Proof.
  intros l i r e.
  match &l with | | c l' end.
  - ex &e quodlibet.
  - unfold read.integer in &e.
    match (Utf8.test.code.unit &c 0x30%byte) with | | end.
    + match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
      exists (&c :: []).
      leibniz &er in |- *.
      quod idem est.
    + let proof d := reading.digits.consumption (&c :: &l').
      match (read.digits (&c :: &l')) with | d' r' end.
      simpl &d.
      match &d' with | | t | t | t | t | t | t | t | t | t | t end.
      * ex &e quodlibet.
      * match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        leibniz (symm &er) in |- *.
        ipso &d.
      * match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        leibniz (symm &er) in |- *.
        ipso &d.
      * match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        leibniz (symm &er) in |- *.
        ipso &d.
      * match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        leibniz (symm &er) in |- *.
        ipso &d.
      * match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        leibniz (symm &er) in |- *.
        ipso &d.
      * match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        leibniz (symm &er) in |- *.
        ipso &d.
      * match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        leibniz (symm &er) in |- *.
        ipso &d.
      * match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        leibniz (symm &er) in |- *.
        ipso &d.
      * match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        leibniz (symm &er) in |- *.
        ipso &d.
      * match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        leibniz (symm &er) in |- *.
        ipso &d.
Qed.

(* Json.Law.reading.integer.inexhaustibility *)
Theorem inexhaustibility
  : \forall (l : \List[Utf8]) (r : \List[Utf8]),
      \neg (read.integer l = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - ex (refusal.reason &e) quodlibet.
  - unfold read.integer in &e.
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

End integer. (* Json.Law.reading.integer *)

Module fraction. (* Json.Law.reading.fraction *)

(* Json.Law.reading.fraction.consumption *)
Theorem consumption
  : \forall (l : \List[Utf8]) (f : Option Literal.DEC.Unsigned) (r : \List[Utf8]),
      read.fraction l = Result.Ok (f \product r) -> \forsome (p : \List[Utf8]), l = p ++ r.
Proof.
  intros l f r e.
  match &l with | | c l' end.
  - simpl &e.
    match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    exists [].
    leibniz (symm &er) in |- *.
    quod idem est.
  - apply \delta-reduction read.fraction to &e.
    apply \beta-reduction to &e.
    apply \iota-reduction to &e.
    match (Utf8.test.code.unit &c 0x2e%byte) with | | end.
    + match
        (reading.digits.nonempty.consumption Some _ &l' _ _
          (reading.digits.nonempty.refusal &l') &e)
      with
      | introduction p ep
      end.
      exists (&c :: &p).
      ipso (trans (congru (List.Cons &c), &ep), (symm (List.Law.concatenation.case.recurrence &c &p _))).
    + match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
      exists [].
      leibniz (symm &er) in |- *.
      quod idem est.
Qed.

(* Json.Law.reading.fraction.inexhaustibility *)
Theorem inexhaustibility
  : \forall (l : \List[Utf8]) (r : \List[Utf8]),
      \neg (read.fraction l = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - ex &e quodlibet.
  - unfold read.fraction in &e.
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

End fraction. (* Json.Law.reading.fraction *)

Module exponent. (* Json.Law.reading.exponent *)

(* An exponent [e] and the digits of a [Nat.Fast] is read as that [Nat.Fast]. *)
(* Json.Law.reading.exponent.positive *)
Lemma positive
  : \forall (q : \Nat.Fast) (l : \List[Utf8]),
      read.digits l = (Literal.DEC.Unsigned.End \product l) ->
      read.exponent
        (Utf8.String.convert.into.list
          ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec q))%utf8
          ++ l)
      = Result.Ok ((Bin.Signed.Positive q) \product l).
Proof.
  intros q l hd.
  let proof digits := reading.digits.inversion (Nat.Fast.convert.into.dec &q) &l &hd.
  let proof value := Nat0.Fast.Law.dec.section (Nat0.Fast.Positive &q).
  apply \delta-reduction Nat0.Fast.convert.into.dec to &value.
  apply \beta-reduction to &value.
  apply \iota-reduction to &value.
  let proof positive := Nat.Fast.Law.dec.leading.positivity &q.
  lemma unfolded
    : read.exponent
        (Utf8.String.convert.into.list
          ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8
          ++ &l)
      = match read.digits
        (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))
          ++ &l)
          with
        | Literal.DEC.Unsigned.End \product _ =>
            match Utf8.String.convert.into.list
              (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))
              ++ &l with
            | []      => Result.Error (Error.UnexpectedEnd \product [])
            | d :: l' => Result.Error (Error.UnexpectedCharacter \product (d :: l'))
            end
        | y \product l' =>
            Result.Ok
              ((Bin.Signed.convert.from.nat0.fast (Nat0.Fast.convert.from.dec 0%nat0_fast y))
                \product l')
        end.
  {
    let proof u
      : Utf8.String.convert.into.list
          ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8
          ++ &l
        = "e"%utf8c
          :: (Utf8.String.convert.into.list
                (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))
              ++ &l)
      := List.Law.concatenation.case.recurrence "e"%utf8c
          (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))
          &l.
    leibniz &u in |- *.
    match (Nat.Fast.convert.into.dec &q) with | | d | d | d | d | d | d | d | d | d | d end.
    - ex &positive quodlibet.
    - ex &positive quodlibet.
    - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.one &d)) in |- *.
      quod idem est.
    - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.two &d)) in |- *.
      quod idem est.
    - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.three &d)) in |- *.
      quod idem est.
    - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.four &d)) in |- *.
      quod idem est.
    - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.five &d)) in |- *.
      quod idem est.
    - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.six &d)) in |- *.
      quod idem est.
    - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.seven &d)) in |- *.
      quod idem est.
    - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.eight &d)) in |- *.
      quod idem est.
    - leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.nine &d)) in |- *.
      quod idem est.
  }
  leibniz
    -> &unfolded,
    -> &digits
    in |- *.
  match (Nat.Fast.convert.into.dec &q) with | | d | d | d | d | d | d | d | d | d | d end.
  - ex &positive quodlibet.
  - ex &positive quodlibet.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
Qed.

(* An exponent [e-] and the digits of a [Nat.Fast] is read as its negation. *)
(* Json.Law.reading.exponent.negative *)
Lemma negative
  : \forall (q : \Nat.Fast) (l : \List[Utf8]),
      read.digits l = (Literal.DEC.Unsigned.End \product l) ->
      read.exponent
        (Utf8.String.convert.into.list
          ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec q)))%utf8
          ++ l)
      = Result.Ok ((Bin.Signed.Negative q) \product l).
Proof.
  intros q l hd.
  let proof digits := reading.digits.inversion (Nat.Fast.convert.into.dec &q) &l &hd.
  let proof value := Nat0.Fast.Law.dec.section (Nat0.Fast.Positive &q).
  simpl &value.
  let proof positive := Nat.Fast.Law.dec.leading.positivity &q.
  lemma unfolded
    : read.exponent
        (Utf8.String.convert.into.list
          ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
          ++ &l)
      = match read.digits
        (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))
          ++ &l)
          with
        | Literal.DEC.Unsigned.End \product _ =>
            match Utf8.String.convert.into.list
              (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))
              ++ &l with
            | []      => Result.Error (Error.UnexpectedEnd \product [])
            | d :: l' => Result.Error (Error.UnexpectedCharacter \product (d :: l'))
            end
        | y \product l' =>
            Result.Ok
              ((\negate
                (Bin.Signed.convert.from.nat0.fast (Nat0.Fast.convert.from.dec 0%nat0_fast y)))
                \product l')
        end.
  {
    let x := Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)) in |- *.
    let proof u
      : Utf8.String.convert.into.list
          ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
          ++ &l
        = "e"%utf8c :: (("-"%utf8c :: &x) ++ &l)
      := List.Law.concatenation.case.recurrence "e"%utf8c ("-"%utf8c :: &x) &l.
    leibniz
      -> &u,
      -> (List.Law.concatenation.case.recurrence "-"%utf8c &x &l)
      in |- *.
    quod idem est.
  }
  leibniz
    -> &unfolded,
    -> &digits
    in |- *.
  match (Nat.Fast.convert.into.dec &q) with | | d | d | d | d | d | d | d | d | d | d end.
  - ex &positive quodlibet.
  - ex &positive quodlibet.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
  - simpl &value |- *. leibniz &value in |- *. simpl. quod idem est.
Qed.

(* Json.Law.reading.exponent.consumption *)
Lemma consumption
  : \forall (l : \List[Utf8]) (x : Bin.Signed) (r : \List[Utf8]),
      read.exponent l = Result.Ok (x \product r) -> \forsome (p : \List[Utf8]), l = p ++ r.
Proof.
  intros l x r e.
  match &l with | | c l' end.
  - simpl &e.
    match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    exists [].
    leibniz (symm &er) in |- *.
    quod idem est.
  - unfold read.exponent in &e.
    match ((Utf8.test.code.unit &c 0x65%byte \or Utf8.test.code.unit &c 0x45%byte)) with | | end.
    + match &l' with | | s l'' end.
      * ex &e quodlibet.
      * match (Utf8.test.code.unit &s 0x2d%byte) with | | end.
        --
          match
          (reading.digits.nonempty.consumption _ _ &l'' _ _
            (reading.digits.nonempty.refusal &l'') &e)
          with
          | introduction p ep
          end.
          exists (&c :: &s :: &p).
          leibniz
            -> (List.Law.concatenation.case.recurrence &c (&s :: &p) &r),
            -> (List.Law.concatenation.case.recurrence &s &p &r),
            -> &ep
            in |- *.
          quod idem est.
        --
          match (Utf8.test.code.unit &s 0x2b%byte) with | | end.
          ++
            match
            (reading.digits.nonempty.consumption _ _ &l'' _ _
              (reading.digits.nonempty.refusal &l'') &e)
            with
            | introduction p ep
            end.
            exists (&c :: &s :: &p).
            leibniz
              -> (List.Law.concatenation.case.recurrence &c (&s :: &p) &r),
              -> (List.Law.concatenation.case.recurrence &s &p &r),
              -> &ep
              in |- *.
            quod idem est.
          ++
            match
            (reading.digits.nonempty.consumption _ _ (&s :: &l'') _ _
              (reading.digits.nonempty.refusal (&s :: &l'')) &e)
            with
            | introduction p ep
            end.
            exists (&c :: &p).
            ipso (trans (congru (List.Cons &c), &ep), (symm (List.Law.concatenation.case.recurrence &c &p _))).
    + match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
      exists [].
      leibniz (symm &er) in |- *.
      quod idem est.
Qed.

(* Json.Law.reading.exponent.inexhaustibility *)
Lemma inexhaustibility
  : \forall (l : \List[Utf8]) (r : \List[Utf8]),
      \neg (read.exponent l = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - ex &e quodlibet.
  - unfold read.exponent in &e.
    match ((Utf8.test.code.unit &c 0x65%byte \or Utf8.test.code.unit &c 0x45%byte)) with | | end.
    + match &l' with | | s l'' end.
      * ex (refusal.reason &e) quodlibet.
      * match (Utf8.test.code.unit &s 0x2d%byte) with | | end.
        -- ipso (reading.digits.nonempty.inexhaustibility _ &l'' &r &e).
        --
          match (Utf8.test.code.unit &s 0x2b%byte) with | | end.
          ++ ipso (reading.digits.nonempty.inexhaustibility _ &l'' &r &e).
          ++ ipso (reading.digits.nonempty.inexhaustibility _ (&s :: &l'') &r &e).
    + ex &e quodlibet.
Qed.

End exponent. (* Json.Law.reading.exponent *)

Module number. (* Json.Law.reading.number *)

(* Json.Law.reading.number.unsigned *)
Lemma unsigned
  : \forall (p : \Nat.Fast) (r : \List[Utf8]) (x : Bin.Signed) (l : \List[Utf8]),
      read.digits r = (Literal.DEC.Unsigned.End \product r) ->
      read.fraction r = Result.Ok (None \product r) ->
      read.exponent r = Result.Ok (x \product l) ->
      read.number.unsigned
        (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p))
          ++ r)
      = Result.Ok (((Nat0.Fast.Positive p) \product x) \product l).
Proof.
  intros p r x l hd hf he.
  let proof hi := reading.integer.inversion &p &r &hd.
  let proof value := Nat0.Fast.Law.dec.section (Nat0.Fast.Positive &p).
  simpl &value.
  unfold read.number.unsigned in |- *.
  leibniz &hi in |- *.
  simpl.
  leibniz &hf in |- *.
  simpl.
  leibniz &he in |- *.
  simpl.
  leibniz &value in |- *.
  quod idem est.
Qed.

(* A text that opens with a digit is read with no sign. *)
(* Json.Law.reading.number.positivity *)
Lemma positivity
  : \forall (p : \Nat.Fast) (r : \List[Utf8]),
      read.number
        (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p))
          ++ r)
      = (Product.map.first (Product.map.first Bin.Signed.convert.from.nat0.fast))
          \map
            (read.number.unsigned
              (Utf8.String.convert.into.list
                (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p))
                ++ r)).
Proof.
  intros p r.
  let proof positive := Nat.Fast.Law.dec.leading.positivity &p.
  match (Nat.Fast.convert.into.dec &p) with | | d | d | d | d | d | d | d | d | d | d end.
  - ex &positive quodlibet.
  - ex &positive quodlibet.
  - leibniz (dec_prefix &r (Utf8.String.Law.conversion.dec.case.recurrence.one &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &r (Utf8.String.Law.conversion.dec.case.recurrence.two &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &r (Utf8.String.Law.conversion.dec.case.recurrence.three &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &r (Utf8.String.Law.conversion.dec.case.recurrence.four &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &r (Utf8.String.Law.conversion.dec.case.recurrence.five &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &r (Utf8.String.Law.conversion.dec.case.recurrence.six &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &r (Utf8.String.Law.conversion.dec.case.recurrence.seven &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &r (Utf8.String.Law.conversion.dec.case.recurrence.eight &d)) in |- *.
    quod idem est.
  - leibniz (dec_prefix &r (Utf8.String.Law.conversion.dec.case.recurrence.nine &d)) in |- *.
    quod idem est.
Qed.

(* A [0] is read as the magnitude 0. *)
(* Json.Law.reading.number.zero *)
Lemma zero
  : \forall (r : \List[Utf8]) (x : Bin.Signed) (l : \List[Utf8]),
      read.fraction r = Result.Ok (None \product r) ->
      read.exponent r = Result.Ok (x \product l) ->
      read.number.unsigned (Utf8.String.convert.into.list "0"%utf8 ++ r)
        = Result.Ok ((0%nat0_fast \product x) \product l).
Proof.
  intros r x l hf he.
  unfold read.number.unsigned in |- *.
  simpl.
  leibniz &hf in |- *.
  simpl.
  leibniz &he in |- *.
  quod idem est.
Qed.

Module significand. (* Json.Law.reading.number.significand *)

(* A [-] and the digits of a [Nat.Fast] is read as its negation. *)
(* Json.Law.reading.number.significand.negative *)
Lemma negative
  : \forall (p : \Nat.Fast) (r : \List[Utf8]) (x : Bin.Signed) (l : \List[Utf8]),
      read.digits r = (Literal.DEC.Unsigned.End \product r) ->
      read.fraction r = Result.Ok (None \product r) ->
      read.exponent r = Result.Ok (x \product l) ->
      read.number
        (Utf8.String.convert.into.list
          ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p))%utf8
          ++ r)
      = Result.Ok (((Bin.Signed.Negative p) \product x) \product l).
Proof.
  intros p r x l hd hf he.
  lemma signed
    : read.number
        (Utf8.String.convert.into.list
          ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))%utf8
          ++ &r)
      = (Product.map.first
            (Product.map.first
              (\fun (n : \Nat0.Fast) . \negate (Bin.Signed.convert.from.nat0.fast n))))
          \map
            (read.number.unsigned
              (Utf8.String.convert.into.list
                (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
                ++ &r)).
  {
    let t := Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
      in |- *.
    let proof u
      : Utf8.String.convert.into.list
          ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))%utf8
          ++ &r
        = "-"%utf8c :: (&t ++ &r)
      := List.Law.concatenation.case.recurrence "-"%utf8c &t &r.
    leibniz &u in |- *.
    quod idem est.
  }
  leibniz
    -> &signed,
    -> (reading.number.unsigned &p &r &x &l &hd &hf &he)
    in |- *.
  quod idem est.
Qed.

(* The digits of a [Nat.Fast] are read as that [Nat.Fast]. *)
(* Json.Law.reading.number.significand.positive *)
Lemma positive
  : \forall (p : \Nat.Fast) (r : \List[Utf8]) (x : Bin.Signed) (l : \List[Utf8]),
      read.digits r = (Literal.DEC.Unsigned.End \product r) ->
      read.fraction r = Result.Ok (None \product r) ->
      read.exponent r = Result.Ok (x \product l) ->
      read.number
        (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec p))
          ++ r)
      = Result.Ok (((Bin.Signed.Positive p) \product x) \product l).
Proof.
  intros p r x l hd hf he.
  leibniz
    -> (reading.number.positivity &p &r),
    -> (reading.number.unsigned &p &r &x &l &hd &hf &he)
    in |- *.
  quod idem est.
Qed.

(* A [0] is read as the significand 0. *)
(* Json.Law.reading.number.significand.zero *)
Lemma zero
  : \forall (r : \List[Utf8]) (x : Bin.Signed) (l : \List[Utf8]),
      read.fraction r = Result.Ok (None \product r) ->
      read.exponent r = Result.Ok (x \product l) ->
      read.number (Utf8.String.convert.into.list "0"%utf8 ++ r)
        = Result.Ok ((Bin.Signed.Zero \product x) \product l).
Proof.
  intros r x l hf he.
  lemma signed
    : read.number (Utf8.String.convert.into.list "0"%utf8 ++ &r)
      = (Product.map.first (Product.map.first Bin.Signed.convert.from.nat0.fast))
          \map (read.number.unsigned (Utf8.String.convert.into.list "0"%utf8 ++ &r)).
  {
    quod idem est.
  }
  leibniz
    -> &signed,
    -> (reading.number.zero &r &x &l &hf &he)
    in |- *.
  quod idem est.
Qed.

End significand. (* Json.Law.reading.number.significand *)

(* The text of [concat s t] followed by [l] is that of [s] followed by that of
 * [t] and [l].
 *)
(* Json.Law.reading.number.composition *)
Lemma composition
  : \forall (s : Utf8.String) (t : Utf8.String) (l : \List[Utf8]),
      Utf8.String.convert.into.list (s ++ t)%utf8 ++ l
        = Utf8.String.convert.into.list s ++ (Utf8.String.convert.into.list t ++ l).
Proof.
  intros s t l.
  ipso
    (List.Law.concatenation.associativity (Utf8.String.convert.into.list &s)
      (Utf8.String.convert.into.list &t) &l).
Qed.

(* Json.Law.reading.number.inversion *)
Theorem inversion
  : \forall (m : Bin.Signed) (x : Bin.Signed) (l : \List[Utf8]),
      read.digits l = (Literal.DEC.Unsigned.End \product l) ->
      read.fraction l = Result.Ok (None \product l) ->
      read.exponent l = Result.Ok (Bin.Signed.Zero \product l) ->
      read.number (Utf8.String.convert.into.list (generator.utf8.string (Json.Number m x)) ++ l)
      = Result.Ok ((m \product x) \product l).
Proof.
  intros m x l hd hf he.
  match &x with | q | | q end.
  - lemma hdq
      : read.digits
          (Utf8.String.convert.into.list
            ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
            ++ &l)
        = (Literal.DEC.Unsigned.End \product
            (Utf8.String.convert.into.list
              ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
              ++ &l)).
    {
      leibniz
        (character_prefix "e"%utf8 "e"%utf8c
          ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8 &l (refl _))
        in |- *.
      quod idem est.
    }
    lemma hfq
      : read.fraction
          (Utf8.String.convert.into.list
            ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
            ++ &l)
        = Result.Ok
            (None \product
              (Utf8.String.convert.into.list
                ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
                ++ &l)).
    {
      leibniz
        (character_prefix "e"%utf8 "e"%utf8c
          ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8 &l (refl _))
        in |- *.
      quod idem est.
    }
    let proof heq := reading.exponent.negative &q &l &hd.
    match &m with | p | | p end.
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Negative &p) (Bin.Signed.Negative &q)))
            ++ &l
          = Utf8.String.convert.into.list
            ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))%utf8
            ++
                (Utf8.String.convert.into.list
                  ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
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
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number Bin.Signed.Zero (Bin.Signed.Negative &q)))
            ++ &l
          = Utf8.String.convert.into.list "0"%utf8
            ++
                (Utf8.String.convert.into.list
                  ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
                ++ &l).
      {
        ipso
          (reading.number.composition
            "0"%utf8
              ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
                &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.zero _ (Bin.Signed.Negative &q) &l &hfq &heq).
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Positive &p) (Bin.Signed.Negative &q)))
            ++ &l
          = Utf8.String.convert.into.list
            (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
            ++
                (Utf8.String.convert.into.list
                  ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8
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
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Negative &p) Bin.Signed.Zero))
            ++ &l
          = Utf8.String.convert.into.list
            ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))%utf8
            ++ &l.
      {
        quod idem est.
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.negative &p &l Bin.Signed.Zero &l &hd &hf &he).
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number Bin.Signed.Zero Bin.Signed.Zero))
            ++ &l
          = Utf8.String.convert.into.list "0"%utf8 ++ &l.
      {
        quod idem est.
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.zero &l Bin.Signed.Zero &l &hf &he).
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Positive &p) Bin.Signed.Zero))
            ++ &l
          = Utf8.String.convert.into.list
            (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
            ++ &l.
      {
        quod idem est.
      }
      leibniz &text in |- *.
      ipso (reading.number.significand.positive &p &l Bin.Signed.Zero &l &hd &hf &he).
  - lemma hdq
      : read.digits
          (Utf8.String.convert.into.list
            ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8
            ++ &l)
        = (Literal.DEC.Unsigned.End \product
            (Utf8.String.convert.into.list
              ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8
              ++ &l)).
    {
      leibniz
        (character_prefix "e"%utf8 "e"%utf8c
          (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)) &l (refl _))
        in |- *.
      quod idem est.
    }
    lemma hfq
      : read.fraction
          (Utf8.String.convert.into.list
            ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8
            ++ &l)
        = Result.Ok
            (None \product
              (Utf8.String.convert.into.list
                ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8
                ++ &l)).
    {
      leibniz
        (character_prefix "e"%utf8 "e"%utf8c
          (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)) &l (refl _))
        in |- *.
      quod idem est.
    }
    let proof heq := reading.exponent.positive &q &l &hd.
    match &m with | p | | p end.
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Negative &p) (Bin.Signed.Positive &q)))
            ++ &l
          = Utf8.String.convert.into.list
            ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))%utf8
            ++
                (Utf8.String.convert.into.list
                  ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8
                  ++ &l).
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
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number Bin.Signed.Zero (Bin.Signed.Positive &q)))
            ++ &l
          = Utf8.String.convert.into.list "0"%utf8
            ++
                (Utf8.String.convert.into.list
                  ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8
                  ++ &l).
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
          = Utf8.String.convert.into.list
            (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
            ++
                (Utf8.String.convert.into.list
                  ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8
                  ++ &l).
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

Module unsigned. (* Json.Law.reading.number.unsigned *)

(* Json.Law.reading.number.unsigned.consumption *)
Lemma consumption
  : \forall (l : \List[Utf8]) (n : \Nat0.Fast \Product Bin.Signed) (r : \List[Utf8]),
      read.number.unsigned l = Result.Ok (n \product r) -> \forsome (p : \List[Utf8]), l = p ++ r.
Proof.
  intros l n r e.
  unfold read.number.unsigned in &e.
  match (read.integer &l) with | q1 | e1 end |- E1.
  - match &q1 with | i l1 end.
    match (read.fraction &l1) with | q2 | e2 end |- E2.
    + match &q2 with | f l2 end.
      match (read.exponent &l2) with | q3 | e3 end |- E3.
      * match &q3 with | x l3 end.
        lemma er : &l3 = &r.
        {
          match &f with | | f' end;
            match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er
              end;
            ipso &er.
        }
        leibniz (symm &er) in |- *.
        ipso
          (List.Law.concatenation.suffix.transitivity &l &l1 &l3
            (reading.integer.consumption &l &i &l1 &E1)
            (List.Law.concatenation.suffix.transitivity &l1 &l2 &l3
              (reading.fraction.consumption &l1 &f &l2 &E2)
              (reading.exponent.consumption &l2 &x &l3 &E3))).
      * ex &e quodlibet.
    + ex &e quodlibet.
  - ex &e quodlibet.
Qed.

(* Json.Law.reading.number.unsigned.inexhaustibility *)
Lemma inexhaustibility
  : \forall (l : \List[Utf8]) (r : \List[Utf8]),
      \neg (read.number.unsigned l = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros l r e.
  unfold read.number.unsigned in &e.
  match (read.integer &l) with | q1 | e1 end |- E1.
  - match &q1 with | i l1 end.
    match (read.fraction &l1) with | q2 | e2 end |- E2.
    + match &q2 with | f l2 end.
      match (read.exponent &l2) with | q3 | e3 end |- E3.
      * match &q3 with | x l3 end.
        match &f with | | f' end; ex &e quodlibet.
      * leibniz (Result.Law.error.injectivity &e) in &E3.
        ipso (reading.exponent.inexhaustibility &l2 &r &E3).
    + leibniz (Result.Law.error.injectivity &e) in &E2.
      ipso (reading.fraction.inexhaustibility &l1 &r &E2).
  - leibniz (Result.Law.error.injectivity &e) in &E1.
    ipso (reading.integer.inexhaustibility &l &r &E1).
Qed.

End unsigned. (* Json.Law.reading.number.unsigned *)

(* Json.Law.reading.number.consumption *)
Theorem consumption
  : \forall (l : \List[Utf8]) (n : Bin.Signed \Product Bin.Signed) (r : \List[Utf8]),
      read.number l = Result.Ok (n \product r) -> \forsome (p : \List[Utf8]), l = p ++ r.
Proof.
  intros l n r e.
  apply \delta-reduction read.number to &e.
  apply \beta-reduction to &e.
  apply \zeta-reduction to &e.
  match &l with | | c l' end.
  - match (read.number.unsigned []) with | q | f end |- E.
    + match &q with | z r' end.
      apply \delta-reduction (_ \map _) to &e.
      apply \beta-reduction to &e.
      simpl &e.
      match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
      leibniz (symm &er) in |- *.
      ipso (reading.number.unsigned.consumption [] &z &r' &E).
    + ex &e quodlibet.
  - match (Utf8.test.code.unit &c 0x2d%byte) with | | end.
    + match (read.number.unsigned &l') with | q | f end |- E.
      * match &q with | z r' end.
        apply \delta-reduction (_ \map _) to &e.
        apply \beta-reduction to &e.
        simpl &e.
        match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        match (reading.number.unsigned.consumption &l' &z &r' &E) with | introduction p ep end.
        exists (&c :: &p).
        leibniz (List.Law.concatenation.case.recurrence &c &p &r) in |- *.
        leibniz
          <- &er,
          <- &ep
          in |- *.
        quod idem est.
      * ex &e quodlibet.
    + match (read.number.unsigned (&c :: &l')) with | q | f end |- E.
      * match &q with | z r' end.
        apply \delta-reduction (_ \map _) to &e.
        apply \beta-reduction to &e.
        simpl &e.
        match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        leibniz (symm &er) in |- *.
        ipso (reading.number.unsigned.consumption (&c :: &l') &z &r' &E).
      * ex &e quodlibet.
Qed.

(* Json.Law.reading.number.inexhaustibility *)
Theorem inexhaustibility
  : \forall (l : \List[Utf8]) (r : \List[Utf8]),
      \neg (read.number l = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros l r e.
  unfold read.number in &e.
  match &l with | | c l' end.
  - match (read.number.unsigned []) with | q | f end |- E.
    + ex &e quodlibet.
    +
      unfold (_ \map _) in &e.
      simpl &e.
      leibniz (Result.Law.error.injectivity &e) in &E.
      ipso (reading.number.unsigned.inexhaustibility [] &r &E).
  - match (Utf8.test.code.unit &c 0x2d%byte) with | | end.
    + match (read.number.unsigned &l') with | q | f end |- E.
      * ex &e quodlibet.
      *
        unfold (_ \map _) in &e.
        simpl &e.
        leibniz (Result.Law.error.injectivity &e) in &E.
        ipso (reading.number.unsigned.inexhaustibility &l' &r &E).
    + match (read.number.unsigned (&c :: &l')) with | q | f end |- E.
      * ex &e quodlibet.
      *
        unfold (_ \map _) in &e.
        simpl &e.
        leibniz (Result.Law.error.injectivity &e) in &E.
        ipso (reading.number.unsigned.inexhaustibility (&c :: &l') &r &E).
Qed.

End number. (* Json.Law.reading.number *)

Module characters1. (* Json.Law.reading.characters *)

(* The loop of [read.characters] puts its accumulator, reversed, in front of the characters
 * [read.characters] reads; stated for every suffix [s] of [l] at once, since the loop goes on
 * past up to twelve elements at a time.
 *)
#[local]
Lemma loop
  : \forall (l : \List[Utf8]) (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l = q ++ s) ->
      \forall (r : \List[Utf8]),
        (fix go (m : \List[Utf8]) (r : \List[Utf8])
            : Result (Error \Product \List[Utf8]) (\List[Utf8] \Product \List[Utf8]) :=
          let prepend := \fun (c : Utf8) (l' : \List[Utf8]) . go l' (c :: r) in
          let unit := \fun (u : \Nat0.Fast) (l' : \List[Utf8]) .
            match Utf8.convert.from.u32 (U32.convert.from.nat0.fast u) with
            | Some c => prepend c l'
            | None   => Result.Error (Error.LoneSurrogate \product m)
            end in
          let pair := \fun (high : \Nat0.Fast) (l' : \List[Utf8]) .
            match l' with
            | b :: u :: k3 :: k2 :: k1 :: k0 :: l'' =>
                match
                  (Utf8.test.code.unit b 0x5c%byte \and Utf8.test.code.unit u 0x75%byte)
                with
                | false => Result.Error (Error.LoneSurrogate \product m)
                | true  =>
                    match unescape.code.unit k3 k2 k1 k0 with
                    | None     => Result.Error (Error.LoneSurrogate \product m)
                    | Some low =>
                        match
                          ((1101110000000000%nat0_fast \precedes_or_equal_to low)
                          \and (low \precedes_or_equal_to 1101111111111111%nat0_fast))
                        with
                        | false => Result.Error (Error.LoneSurrogate \product m)
                        | true  =>
                            unit
                              (10000000000000000
                                \add Nat0.Fast.sub.saturating high 1101100000000000 \mul 10000000000
                                \add Nat0.Fast.sub.saturating low 1101110000000000)%nat0_fast
                              l''
                        end
                    end
                end
            | _ => Result.Error (Error.LoneSurrogate \product m)
            end in
          match m with
          | []      => Result.Error (Error.UnexpectedEnd \product [])
          | c :: l' =>
              match Utf8.test.code.unit c 0x22%byte with
              | true  => Result.Ok ((List.reverse r) \product l')
              | false =>
                  match Utf8.test.code.unit c 0x5c%byte with
                  | false =>
                      match Utf8.test.c0.control c with
                      | true  => Result.Error (Error.ControlCharacter \product (c :: l'))
                      | false => prepend c l'
                      end
                  | true  =>
                      match l' with
                      | []       => Result.Error (Error.UnexpectedEnd \product [])
                      | e :: l'' =>
                          match unescape e with
                          | Some c' => prepend c' l''
                          | None    =>
                              match Utf8.test.code.unit e 0x75%byte with
                              | false => Result.Error (Error.InvalidEscape \product (c :: l'))
                              | true  =>
                                  match l'' with
                                  | h3 :: h2 :: h1 :: h0 :: l''' =>
                                      match unescape.code.unit h3 h2 h1 h0 with
                                      | None      => Result.Error (Error.InvalidEscape \product (c :: l'))
                                      | Some high =>
                                          match
                                            ((1101100000000000%nat0_fast \precedes_or_equal_to high)
                                              \and (high \precedes_or_equal_to 1101101111111111%nat0_fast))
                                          with
                                          | false => unit high l'''
                                          | true  => pair high l'''
                                          end
                                      end
                                  | _ => Result.Error (Error.InvalidEscape \product (c :: l'))
                                  end
                              end
                          end
                      end
                  end
              end
          end)
          s r
        = (Product.map.first
            (\fun (cs : \List[Utf8]) . List.fold.left (\fun (u : \List[Utf8]) (c : Utf8) . c :: u) cs r))
            \map (read.characters s).
Proof.
  intro l.
  match &l with | | c0 l0 by IH end per List.induction.
  - intros s h r.
    match &h with | introduction q eq end.
    match &q with | | x q' end.
    + leibniz (List.Law.concatenation.left.identity &s) in &eq.
      leibniz (symm &eq) in |- *.
      quod idem est.
    + leibniz (List.Law.concatenation.case.recurrence &x &q' &s) in &eq.
      ex &eq quodlibet.
  - intros s h r.
    match &h with | introduction q eq end.
    match &q with | | x q' end.
    + leibniz (List.Law.concatenation.left.identity &s) in &eq.
      leibniz (symm &eq) in |- *.
      apply \zeta-reduction to &IH.
      apply \beta-reduction to &IH.
      apply \delta-reduction read.characters to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      apply \beta-reduction to |- *.
      apply \zeta-reduction to |- *.
      apply \beta-reduction to |- *.
      apply \iota-reduction to |- *.
      match (Utf8.test.code.unit &c0 0x22%byte) with | | end; try? [quod idem est].
      match (Utf8.test.code.unit &c0 0x5c%byte) with | | end.
      * match &l0 with | | x l1 end; try? [quod idem est].
        match (unescape &x) with | | c' end.
        --
          match (Utf8.test.code.unit &x 0x75%byte) with | | end; try? [quod idem est].
          match &l1 with | | h3 l2 end; try? [quod idem est].
          match &l2 with | | h2 l3 end; try? [quod idem est].
          match &l3 with | | h1 l4 end; try? [quod idem est].
          match &l4 with | | h0 l5 end; try? [quod idem est].
          match (unescape.code.unit &h3 &h2 &h1 &h0) with | | high end; try? [quod idem est].
          match
            (((1101100000000000%nat0_fast \precedes_or_equal_to &high)
              \and (&high \precedes_or_equal_to 1101101111111111%nat0_fast)))
          with | | end.
          ++
            match &l5 with | | b l6 end; try? [quod idem est].
            match &l6 with | | u l7 end; try? [quod idem est].
            match &l7 with | | k3 l8 end; try? [quod idem est].
            match &l8 with | | k2 l9 end; try? [quod idem est].
            match &l9 with | | k1 l10 end; try? [quod idem est].
            match &l10 with | | k0 l11 end; try? [quod idem est].
            match ((Utf8.test.code.unit &b 0x5c%byte \and Utf8.test.code.unit &u 0x75%byte)) with
            | |
            end; try? [quod idem est].
            match (unescape.code.unit &k3 &k2 &k1 &k0) with | | low end; try? [quod idem est].
            match
              (((1101110000000000%nat0_fast \precedes_or_equal_to &low)
                \and (&low \precedes_or_equal_to 1101111111111111%nat0_fast)))
            with | | end; try? [quod idem est].
            match
              (Utf8.convert.from.u32
                (U32.convert.from.nat0.fast
                  (10000000000000000
                    \add Nat0.Fast.sub.saturating &high 1101100000000000 \mul 10000000000
                    \add Nat0.Fast.sub.saturating &low 1101110000000000)%nat0_fast))
            with | | c end; try? [quod idem est].
            leibniz
              -> (&IH &l11
                (Exists.introduction
                  (&x :: &h3 :: &h2 :: &h1 :: &h0 :: &b :: &u :: &k3 :: &k2 :: &k1 :: &k0 :: [])
                  (Identity.reflexivity _))
                (&c :: &r)),
              -> (&IH &l11
                (Exists.introduction
                  (&x :: &h3 :: &h2 :: &h1 :: &h0 :: &b :: &u :: &k3 :: &k2 :: &k1 :: &k0 :: [])
                  (Identity.reflexivity _))
                (&c :: []))
              in |- *.
            match (read.characters &l11) with | p | e end; try? [quod idem est].
            match &p with | cs rest end.
            quod idem est.
          ++
            match (Utf8.convert.from.u32 (U32.convert.from.nat0.fast &high)) with | | c end;
              try? [quod idem est].
            leibniz
              -> (&IH &l5
                (Exists.introduction (&x :: &h3 :: &h2 :: &h1 :: &h0 :: []) (Identity.reflexivity _))
                (&c :: &r)),
              -> (&IH &l5
                (Exists.introduction (&x :: &h3 :: &h2 :: &h1 :: &h0 :: []) (Identity.reflexivity _))
                (&c :: []))
              in |- *.
            match (read.characters &l5) with | p | e end; try? [quod idem est].
            match &p with | cs rest end.
            quod idem est.
        --
          leibniz
            -> (&IH &l1 (Exists.introduction (&x :: []) (Identity.reflexivity _)) (&c' :: &r)),
            -> (&IH &l1 (Exists.introduction (&x :: []) (Identity.reflexivity _)) (&c' :: []))
            in |- *.
          match (read.characters &l1) with | p | e end; try? [quod idem est].
          match &p with | cs rest end.
          quod idem est.
      * match (Utf8.test.c0.control &c0) with | | end; try? [quod idem est].
        leibniz
          -> (&IH &l0 (Exists.introduction [] (Identity.reflexivity _)) (&c0 :: &r)),
          -> (&IH &l0 (Exists.introduction [] (Identity.reflexivity _)) (&c0 :: []))
          in |- *.
        match (read.characters &l0) with | p | e end; try? [quod idem est].
        match &p with | cs rest end.
        quod idem est.
    + leibniz (List.Law.concatenation.case.recurrence &x &q' &s) in &eq.
      match (List.Law.cons.injectivity &eq) with | _ et end.
      ipso (&IH &s (Exists.introduction &q' &et) &r).
Qed.

Module case. (* Json.Law.reading.characters.case *)

(* Json.Law.reading.characters.case.base *)
Theorem base : read.characters [] = Result.Error (Error.UnexpectedEnd \product []).
Proof.
  quod idem est.
Qed.

(* Json.Law.reading.characters.case.recurrence *)
Theorem recurrence
  : \forall (c0 : Utf8) (l0 : \List[Utf8]),
      read.characters (c0 :: l0)
      = let prepend := \fun (c : Utf8) (l' : \List[Utf8]) .
          (Product.map.first (\fun (s : \List[Utf8]) . c :: s)) \map (read.characters l') in
        let unit := \fun (u : \Nat0.Fast) (l' : \List[Utf8]) .
          match Utf8.convert.from.u32 (U32.convert.from.nat0.fast u) with
          | Some c => prepend c l'
          | None   => Result.Error (Error.LoneSurrogate \product (c0 :: l0))
          end in
        let pair := \fun (high : \Nat0.Fast) (l' : \List[Utf8]) .
          match l' with
          | b :: u :: k3 :: k2 :: k1 :: k0 :: l'' =>
              match
                (Utf8.test.code.unit b 0x5c%byte \and Utf8.test.code.unit u 0x75%byte)
              with
              | false => Result.Error (Error.LoneSurrogate \product (c0 :: l0))
              | true  =>
                  match unescape.code.unit k3 k2 k1 k0 with
                  | None     => Result.Error (Error.LoneSurrogate \product (c0 :: l0))
                  | Some low =>
                      match
                        ((1101110000000000%nat0_fast \precedes_or_equal_to low)
                        \and (low \precedes_or_equal_to 1101111111111111%nat0_fast))
                      with
                      | false => Result.Error (Error.LoneSurrogate \product (c0 :: l0))
                      | true  =>
                          unit
                            (10000000000000000
                              \add Nat0.Fast.sub.saturating high 1101100000000000 \mul 10000000000
                              \add Nat0.Fast.sub.saturating low 1101110000000000)%nat0_fast
                            l''
                      end
                  end
              end
          | _ => Result.Error (Error.LoneSurrogate \product (c0 :: l0))
          end in
        match Utf8.test.code.unit c0 0x22%byte with
        | true  => Result.Ok ([] \product l0)
        | false =>
            match Utf8.test.code.unit c0 0x5c%byte with
            | false =>
                match Utf8.test.c0.control c0 with
                | true  => Result.Error (Error.ControlCharacter \product (c0 :: l0))
                | false => prepend c0 l0
                end
            | true  =>
                match l0 with
                | []       => Result.Error (Error.UnexpectedEnd \product [])
                | e :: l'' =>
                    match unescape e with
                    | Some c' => prepend c' l''
                    | None    =>
                        match Utf8.test.code.unit e 0x75%byte with
                        | false => Result.Error (Error.InvalidEscape \product (c0 :: l0))
                        | true  =>
                            match l'' with
                            | h3 :: h2 :: h1 :: h0 :: l''' =>
                                match unescape.code.unit h3 h2 h1 h0 with
                                | None      => Result.Error (Error.InvalidEscape \product (c0 :: l0))
                                | Some high =>
                                    match
                                      ((1101100000000000%nat0_fast \precedes_or_equal_to high)
                                        \and (high \precedes_or_equal_to 1101101111111111%nat0_fast))
                                    with
                                    | false => unit high l'''
                                    | true  => pair high l'''
                                    end
                                end
                            | _ => Result.Error (Error.InvalidEscape \product (c0 :: l0))
                            end
                        end
                    end
                end
            end
        end.
Proof.
  intros c0 l0.
  apply \delta-reduction read.characters to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \zeta-reduction to |- *.
  apply \beta-reduction to |- *.
  apply \iota-reduction to |- *.
  match (Utf8.test.code.unit &c0 0x22%byte) with | | end; try? [quod idem est].
  match (Utf8.test.code.unit &c0 0x5c%byte) with | | end.
  - match &l0 with | | x l1 end; try? [quod idem est].
    match (unescape &x) with | | c' end.
    + match (Utf8.test.code.unit &x 0x75%byte) with | | end; try? [quod idem est].
      match &l1 with | | h3 l2 end; try? [quod idem est].
      match &l2 with | | h2 l3 end; try? [quod idem est].
      match &l3 with | | h1 l4 end; try? [quod idem est].
      match &l4 with | | h0 l5 end; try? [quod idem est].
      match (unescape.code.unit &h3 &h2 &h1 &h0) with | | high end; try? [quod idem est].
      match
        (((1101100000000000%nat0_fast \precedes_or_equal_to &high)
          \and (&high \precedes_or_equal_to 1101101111111111%nat0_fast)))
      with | | end.
      * match &l5 with | | b l6 end; try? [quod idem est].
        match &l6 with | | u l7 end; try? [quod idem est].
        match &l7 with | | k3 l8 end; try? [quod idem est].
        match &l8 with | | k2 l9 end; try? [quod idem est].
        match &l9 with | | k1 l10 end; try? [quod idem est].
        match &l10 with | | k0 l11 end; try? [quod idem est].
        match ((Utf8.test.code.unit &b 0x5c%byte \and Utf8.test.code.unit &u 0x75%byte)) with
        | |
        end; try? [quod idem est].
        match (unescape.code.unit &k3 &k2 &k1 &k0) with | | low end; try? [quod idem est].
        match
          (((1101110000000000%nat0_fast \precedes_or_equal_to &low)
            \and (&low \precedes_or_equal_to 1101111111111111%nat0_fast)))
        with | | end; try? [quod idem est].
        match
          (Utf8.convert.from.u32
            (U32.convert.from.nat0.fast
              (10000000000000000
                \add Nat0.Fast.sub.saturating &high 1101100000000000 \mul 10000000000
                \add Nat0.Fast.sub.saturating &low 1101110000000000)%nat0_fast))
        with | | c end; try? [quod idem est].
        ipso (reading.characters1.loop &l11 &l11 (Exists.introduction [] (Identity.reflexivity _)) (&c :: [])).
      * match (Utf8.convert.from.u32 (U32.convert.from.nat0.fast &high)) with | | c end;
          try? [quod idem est].
        ipso (reading.characters1.loop &l5 &l5 (Exists.introduction [] (Identity.reflexivity _)) (&c :: [])).
    + ipso (reading.characters1.loop &l1 &l1 (Exists.introduction [] (Identity.reflexivity _)) (&c' :: [])).
  - match (Utf8.test.c0.control &c0) with | | end; try? [quod idem est].
    ipso (reading.characters1.loop &l0 &l0 (Exists.introduction [] (Identity.reflexivity _)) (&c0 :: [])).
Qed.

End case. (* Json.Law.reading.characters.case *)

End characters1. (* Json.Law.reading.characters *)

Module character. (* Json.Law.reading.character *)

(* [read.characters] reads back one character as [escape] writes it. A
 * character of one byte is split into its 128 values, every one of which
 * both sides compute; a longer one is written as it is.
 *)
(* Json.Law.reading.character.inversion *)
Theorem inversion
  : \forall (c : Utf8) (l : \List[Utf8]),
      read.characters (Utf8.String.convert.into.list (escape c) ++ l)
      = (Product.map.first (\fun (s : \List[Utf8]) . c :: s)) \map (read.characters l).
Proof.
  intros c l.
  match &c with | x p | x y p | x y z p | x y z w p end;
    try? [ipso (reading.characters1.loop &l &l (Exists.introduction [] (Identity.reflexivity _)) (_ :: []))].
  match &x with | b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | | end.
  - match &p with end.
    match &b6 with | | end; match &b5 with | | end; match &b4 with | | end;
      match &b3 with | | end; match &b2 with | | end; match &b1 with | | end;
      match &b0 with | | end;
      ipso (reading.characters1.loop &l &l (Exists.introduction [] (Identity.reflexivity _)) (_ :: [])).
  - ex &p quodlibet.
Qed.

End character. (* Json.Law.reading.character *)

Module characters2. (* Json.Law.reading.characters *)

(* [read.characters] reads back the characters [quote] writes, up to the
 * closing quotation mark.
 *)
(* Json.Law.reading.characters.inversion *)
Theorem inversion
  : \forall (cs : \List[Utf8]) (l : \List[Utf8]),
      read.characters
        (Utf8.String.convert.into.list
          (List.fold.right (\fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
            Utf8.String.empty cs)
          ++ (Utf8.String.convert.into.list """"%utf8 ++ l))
      = Result.Ok (cs \product l).
Proof.
  intros cs l.
  match &cs with | | c cs' by IH end per List.induction.
  - quod idem est.
  - lemma step
      : read.characters
          (Utf8.String.convert.into.list
            (List.fold.right (\fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
              Utf8.String.empty (&c :: &cs'))
            ++ (Utf8.String.convert.into.list """"%utf8 ++ &l))
        = read.characters
            (Utf8.String.convert.into.list (escape &c)
              ++ (Utf8.String.convert.into.list
                    (List.fold.right
                      (\fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
                      Utf8.String.empty &cs')
                  ++ (Utf8.String.convert.into.list """"%utf8 ++ &l))).
    {
      leibniz (symm (reading.number.composition
              (escape &c)
              (List.fold.right (\fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
                Utf8.String.empty &cs')
              (Utf8.String.convert.into.list """"%utf8 ++ &l))) in |- *.
      leibniz
        (List.Law.folding.right.case.recurrence
          (\fun (b : Utf8) (rest : Utf8.String) . (escape b ++ rest)%utf8) Utf8.String.empty &c &cs')
        in |- *.
      quod idem est.
    }
    leibniz
      -> &step,
      -> (reading.character.inversion
        &c
        (Utf8.String.convert.into.list
          (List.fold.right (\fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
            Utf8.String.empty &cs')
          ++ (Utf8.String.convert.into.list """"%utf8 ++ &l))),
      -> &IH
      in |- *.
    quod idem est.
Qed.

Module consumption. (* Json.Law.reading.characters.consumption *)

(* Json.Law.reading.characters.consumption.prepending *)
Lemma prepending
  : \forall (c : Utf8) (m : \List[Utf8]) (cs : \List[Utf8]) (r : \List[Utf8]),
      (\forall (cs' : \List[Utf8]) (r' : \List[Utf8]),
        read.characters m = Result.Ok (cs' \product r') ->
        \forsome (p : \List[Utf8]), m = p ++ r') ->
      (Product.map.first (\fun (s : \List[Utf8]) . c :: s)) \map (read.characters m)
      = Result.Ok (cs \product r) ->
      \forsome (p : \List[Utf8]), m = p ++ r.
Proof.
  intros c m cs r h e.
  match (read.characters &m) with | q | f end |- E.
  - match &q with | cs' r' end.
    unfold (_ \map _) in &e.
    simpl &e.
    match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    leibniz (symm &er) in |- *.
    ipso (&h &cs' &r' (Identity.reflexivity _)).
  - ex &e quodlibet.
Qed.

(* Json.Law.reading.characters.consumption.decoding *)
Lemma decoding
  : \forall (o : Option Utf8) (w : Error \Product \List[Utf8]) (m : \List[Utf8]) (cs : \List[Utf8])
      (r : \List[Utf8]),
      (\forall (cs' : \List[Utf8]) (r' : \List[Utf8]),
        read.characters m = Result.Ok (cs' \product r') ->
        \forsome (p : \List[Utf8]), m = p ++ r') ->
      match o with
      | None   => Result.Error w
      | Some c =>
          (Product.map.first (\fun (s : \List[Utf8]) . c :: s)) \map (read.characters m)
      end = Result.Ok (cs \product r) ->
      \forsome (p : \List[Utf8]), m = p ++ r.
Proof.
  intros o w m cs r h e.
  match &o with | | c end.
  - ex &e quodlibet.
  - ipso (reading.characters2.consumption.prepending &c &m &cs &r &h &e).
Qed.

(* Each way [read.characters] goes on reads on a suffix of [l0], so what it
 * hands back is a suffix of [c0 :: l0] once it is one of that suffix.
 *)
(* Json.Law.reading.characters.consumption.step *)
Lemma step
  : \forall (c0 : Utf8) (l0 : \List[Utf8]),
      (\forall (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l0 = q ++ s) ->
        \forall (cs : \List[Utf8]) (r : \List[Utf8]),
          read.characters s = Result.Ok (cs \product r) ->
          \forsome (p : \List[Utf8]), s = p ++ r) ->
      \forall (cs : \List[Utf8]) (r : \List[Utf8]),
        read.characters (c0 :: l0) = Result.Ok (cs \product r) ->
        \forsome (p : \List[Utf8]), c0 :: l0 = p ++ r.
Proof.
  intros c0 l0 IH cs r e.
  leibniz (reading.characters1.case.recurrence &c0 &l0) in &e.
  apply \zeta-reduction to &e.
  apply \beta-reduction to &e.
  match (Utf8.test.code.unit &c0 0x22%byte) with | | end.
  - match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    exists (&c0 :: []).
    leibniz &er in |- *.
    quod idem est.
  - match (Utf8.test.code.unit &c0 0x5c%byte) with | | end.
    + match &l0 with | | x l1 end.
      * ex &e quodlibet.
      * match (unescape &x) with | | c' end.
        --
          match (Utf8.test.code.unit &x 0x75%byte) with | | end.
          ++
            match &l1 with | | h3 l2 end.
            { ex &e quodlibet. }
            match &l2 with | | h2 l3 end.
            { ex &e quodlibet. }
            match &l3 with | | h1 l4 end.
            { ex &e quodlibet. }
            match &l4 with | | h0 l5 end.
            { ex &e quodlibet. }
            match (unescape.code.unit &h3 &h2 &h1 &h0) with | | high end.
            { ex &e quodlibet. }
            match (((1101100000000000%nat0_fast \precedes_or_equal_to &high)
                    \and (&high \precedes_or_equal_to 1101101111111111%nat0_fast)))
            with | | end.
            **
              match &l5 with | | b l6 end.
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
              match ((Utf8.test.code.unit &b 0x5c%byte \and Utf8.test.code.unit &u 0x75%byte)) with
                | | end.
              { match (unescape.code.unit &k3 &k2 &k1 &k0) with | | low end.
                { ex &e quodlibet. }
                match
                  (((1101110000000000%nat0_fast \precedes_or_equal_to &low)
                    \and (&low \precedes_or_equal_to 1101111111111111%nat0_fast)))
                with | | end.
                { match
                    (reading.characters2.consumption.decoding _ _ &l11 &cs &r
                      (\fun (cs' : \List[Utf8]) (r' : \List[Utf8]) .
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
                  leibniz &ep in |- *.
                  ipso (List.Law.concatenation.associativity (&c0 :: &x :: &h3 :: &h2 :: &h1 :: &h0 :: &b :: &u :: &k3 :: &k2 :: &k1 :: &k0 :: []) &p &r). }
                ex &e quodlibet. }
              ex &e quodlibet.
            **
              match
              (reading.characters2.consumption.decoding _ _ &l5 &cs &r
                (\fun (cs' : \List[Utf8]) (r' : \List[Utf8]) .
                  &IH &l5
                    (Exists.introduction (&x :: &h3 :: &h2 :: &h1 :: &h0 :: [])
                      (Identity.reflexivity _))
                    cs' r')
                &e)
              with | introduction p ep end.
              exists (&c0 :: &x :: &h3 :: &h2 :: &h1 :: &h0 :: &p).
              leibniz &ep in |- *.
              ipso (List.Law.concatenation.associativity (&c0 :: &x :: &h3 :: &h2 :: &h1 :: &h0 :: []) &p &r).
          ++ ex &e quodlibet.
        --
          match
          (reading.characters2.consumption.prepending &c' &l1 &cs &r
            (\fun (cs' : \List[Utf8]) (r' : \List[Utf8]) .
              &IH &l1 (Exists.introduction (&x :: []) (Identity.reflexivity _)) cs' r')
            &e)
          with | introduction p ep end.
          exists (&c0 :: &x :: &p).
          leibniz
            -> (List.Law.concatenation.case.recurrence &c0 (&x :: &p) &r),
            -> (List.Law.concatenation.case.recurrence &x &p &r),
            -> &ep
            in |- *.
          quod idem est.
    + match (Utf8.test.c0.control &c0) with | | end.
      * ex &e quodlibet.
      * match
          (reading.characters2.consumption.prepending &c0 &l0 &cs &r
            (\fun (cs' : \List[Utf8]) (r' : \List[Utf8]) .
              &IH &l0 (Exists.introduction [] (Identity.reflexivity _)) cs' r')
            &e)
        with | introduction p ep end.
        exists (&c0 :: &p).
        ipso (trans (congru (List.Cons &c0), &ep), (symm (List.Law.concatenation.case.recurrence &c0 &p _))).
Qed.

End consumption. (* Json.Law.reading.characters.consumption *)

(* [read.characters] goes on past more than one character at a time, so the
 * induction runs over every suffix of [l] at once.
 *)
(* Json.Law.reading.characters.consumption *)
Theorem consumption
  : \forall (l : \List[Utf8]) (cs : \List[Utf8]) (r : \List[Utf8]),
      read.characters l = Result.Ok (cs \product r) -> \forsome (p : \List[Utf8]), l = p ++ r.
Proof.
  lemma all
    : \forall (l : \List[Utf8]) (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l = q ++ s) ->
        \forall (cs : \List[Utf8]) (r : \List[Utf8]),
          read.characters s = Result.Ok (cs \product r) -> \forsome (p : \List[Utf8]), s = p ++ r.
  {
    intro l.
    match &l with | | c0 l0 by IH end per List.induction.
    - intros s h cs r e.
      match &h with | introduction q eq end.
      match &q with | | x q' end.
      + leibniz (List.Law.concatenation.left.identity &s) in &eq.
        leibniz (symm &eq) in &e.
        ex &e quodlibet.
      + leibniz (List.Law.concatenation.case.recurrence &x &q' &s) in &eq.
        ex &eq quodlibet.
    - intros s h cs r e.
      match &h with | introduction q eq end.
      match &q with | | x q' end.
      + leibniz (List.Law.concatenation.left.identity &s) in &eq.
        leibniz (symm &eq) in &e |- *.
        ipso (reading.characters2.consumption.step &c0 &l0 &IH &cs &r &e).
      + leibniz (List.Law.concatenation.case.recurrence &x &q' &s) in &eq.
        match (List.Law.cons.injectivity &eq) with | _ et end.
        ipso (&IH &s (Exists.introduction &q' &et) &cs &r &e).
  }
  intros l cs r e.
  ipso (&all &l &l (Exists.introduction [] (Identity.reflexivity _)) &cs &r &e).
Qed.

Module inexhaustibility. (* Json.Law.reading.characters.inexhaustibility *)

(* Json.Law.reading.characters.inexhaustibility.prepending *)
Lemma prepending
  : \forall (c : Utf8) (m : \List[Utf8]) (r : \List[Utf8]),
      (\forall (r' : \List[Utf8]),
        \neg (read.characters m = Result.Error (Error.OutOfFuel \product r'))) ->
      \neg ((Product.map.first (\fun (s : \List[Utf8]) . c :: s)) \map (read.characters m)
        = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros c m r h e.
  match (read.characters &m) with | q | f end |- E.
  - ex &e quodlibet.
  -
    unfold (_ \map _) in &e.
    simpl &e.
    ipso (&h &r &e).
Qed.

(* Json.Law.reading.characters.inexhaustibility.decoding *)
Lemma decoding
  : \forall (o : Option Utf8) (x : \List[Utf8]) (m : \List[Utf8]) (r : \List[Utf8]),
      (\forall (r' : \List[Utf8]),
        \neg (read.characters m = Result.Error (Error.OutOfFuel \product r'))) ->
      \neg (match o with
         | None   => Result.Error (Error.LoneSurrogate \product x)
         | Some c =>
            (Product.map.first (\fun (s : \List[Utf8]) . c :: s)) \map (read.characters m)
         end = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros o x m r h e.
  match &o with | | c end.
  - ex (refusal.reason &e) quodlibet.
  - ipso (reading.characters2.inexhaustibility.prepending &c &m &r &h &e).
Qed.

(* Each way [read.characters] goes on reads on a suffix of [l0], so it never
 * refuses [c0 :: l0] for want of fuel once no such suffix is.
 *)
(* Json.Law.reading.characters.inexhaustibility.step *)
Lemma step
  : \forall (c0 : Utf8) (l0 : \List[Utf8]),
      (\forall (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l0 = q ++ s) ->
        \forall (r : \List[Utf8]),
          \neg (read.characters s = Result.Error (Error.OutOfFuel \product r))) ->
      \forall (r : \List[Utf8]),
        \neg (read.characters (c0 :: l0) = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros c0 l0 IH r e.
  leibniz (reading.characters1.case.recurrence &c0 &l0) in &e.
  apply \zeta-reduction to &e.
  apply \beta-reduction to &e.
  match (Utf8.test.code.unit &c0 0x22%byte) with | | end.
  - ex &e quodlibet.
  - match (Utf8.test.code.unit &c0 0x5c%byte) with | | end.
    + match &l0 with | | x l1 end.
      * ex (refusal.reason &e) quodlibet.
      * match (unescape &x) with | | c' end.
        --
          match (Utf8.test.code.unit &x 0x75%byte) with | | end.
          ++
            match &l1 with | | h3 l2 end.
            { ex (refusal.reason &e) quodlibet. }
            match &l2 with | | h2 l3 end.
            { ex (refusal.reason &e) quodlibet. }
            match &l3 with | | h1 l4 end.
            { ex (refusal.reason &e) quodlibet. }
            match &l4 with | | h0 l5 end.
            { ex (refusal.reason &e) quodlibet. }
            match (unescape.code.unit &h3 &h2 &h1 &h0) with | | high end.
            { ex (refusal.reason &e) quodlibet. }
            match (((1101100000000000%nat0_fast \precedes_or_equal_to &high)
                    \and (&high \precedes_or_equal_to 1101101111111111%nat0_fast)))
            with | | end.
            **
              match &l5 with | | b l6 end.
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
              match ((Utf8.test.code.unit &b 0x5c%byte \and Utf8.test.code.unit &u 0x75%byte)) with
                | | end.
              { match (unescape.code.unit &k3 &k2 &k1 &k0) with | | low end.
                { ex (refusal.reason &e) quodlibet. }
                match
                  (((1101110000000000%nat0_fast \precedes_or_equal_to &low)
                    \and (&low \precedes_or_equal_to 1101111111111111%nat0_fast)))
                with | | end.
                { ipso
                    (reading.characters2.inexhaustibility.decoding _ _ &l11 &r
                      (&IH &l11
                        (Exists.introduction
                          (&x :: &h3 :: &h2 :: &h1 :: &h0 :: &b :: &u
                            :: &k3 :: &k2 :: &k1 :: &k0 :: [])
                          (Identity.reflexivity _)))
                      &e). }
                ex (refusal.reason &e) quodlibet. }
              ex (refusal.reason &e) quodlibet.
            **
              ipso
              (reading.characters2.inexhaustibility.decoding _ _ &l5 &r
                (&IH &l5
                  (Exists.introduction (&x :: &h3 :: &h2 :: &h1 :: &h0 :: [])
                    (Identity.reflexivity _)))
                &e).
          ++ ex (refusal.reason &e) quodlibet.
        --
          ipso
          (reading.characters2.inexhaustibility.prepending &c' &l1 &r
            (&IH &l1 (Exists.introduction (&x :: []) (Identity.reflexivity _)))
            &e).
    + match (Utf8.test.c0.control &c0) with | | end.
      * ex (refusal.reason &e) quodlibet.
      * ipso
          (reading.characters2.inexhaustibility.prepending &c0 &l0 &r
            (&IH &l0 (Exists.introduction [] (Identity.reflexivity _)))
            &e).
Qed.

End inexhaustibility. (* Json.Law.reading.characters.inexhaustibility *)

(* Json.Law.reading.characters.inexhaustibility *)
Theorem inexhaustibility
  : \forall (l : \List[Utf8]) (r : \List[Utf8]),
      \neg (read.characters l = Result.Error (Error.OutOfFuel \product r)).
Proof.
  lemma all
    : \forall (l : \List[Utf8]) (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l = q ++ s) ->
        \forall (r : \List[Utf8]),
          \neg (read.characters s = Result.Error (Error.OutOfFuel \product r)).
  {
    intro l.
    match &l with | | c0 l0 by IH end per List.induction.
    - intros s h r e.
      match &h with | introduction q eq end.
      match &q with | | x q' end.
      + leibniz (List.Law.concatenation.left.identity &s) in &eq.
        leibniz (symm &eq) in &e.
        ex (refusal.reason &e) quodlibet.
      + leibniz (List.Law.concatenation.case.recurrence &x &q' &s) in &eq.
        ex &eq quodlibet.
    - intros s h r e.
      match &h with | introduction q eq end.
      match &q with | | x q' end.
      + leibniz (List.Law.concatenation.left.identity &s) in &eq.
        leibniz (symm &eq) in &e.
        ipso (reading.characters2.inexhaustibility.step &c0 &l0 &IH &r &e).
      + leibniz (List.Law.concatenation.case.recurrence &x &q' &s) in &eq.
        match (List.Law.cons.injectivity &eq) with | _ et end.
        ipso (&IH &s (Exists.introduction &q' &et) &r &e).
  }
  intros l r e.
  ipso (&all &l &l (Exists.introduction [] (Identity.reflexivity _)) &r &e).
Qed.

End characters2. (* Json.Law.reading.characters *)

Module characters := characters1 <+ characters2. (* Json.Law.reading.characters *)

Module string. (* Json.Law.reading.string *)

(* [read.string] reads back a string as [quote] writes it. *)
(* Json.Law.reading.string.inversion *)
Theorem inversion
  : \forall (s : Utf8.String) (l : \List[Utf8]),
      read.string (Utf8.String.convert.into.list (quote s) ++ l) = Result.Ok (s \product l).
Proof.
  intros s l.
  match &s with | cs end.
  lemma unfolded
    : read.string (Utf8.String.convert.into.list (quote (Utf8.String.introduction &cs)) ++ &l)
      = (Product.map.first Utf8.String.convert.from.list)
          \map (read.characters
            ((Utf8.String.convert.into.list
                (List.fold.right (\fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
                  Utf8.String.empty &cs)
                ++ Utf8.String.convert.into.list """"%utf8)
              ++ &l)).
  {
    apply \delta-reduction quote to |- *.
    apply \beta-reduction to |- *.
    leibniz
      (character_prefix """"%utf8 """"%utf8c
        (List.fold.right (\fun (c : Utf8) (rest : Utf8.String) . escape c ++ rest) Utf8.String.empty
            (Utf8.String.convert.into.list (Utf8.String.introduction &cs))
          ++ """")%utf8
        &l (refl _))
      in |- *.
    quod idem est.
  }
  leibniz
    -> &unfolded,
    -> (List.Law.concatenation.associativity
      (Utf8.String.convert.into.list
        (List.fold.right (\fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
          Utf8.String.empty &cs))
      (Utf8.String.convert.into.list """"%utf8)
      &l),
    -> (reading.characters.inversion &cs &l)
    in |- *.
  quod idem est.
Qed.

(* Json.Law.reading.string.consumption *)
Theorem consumption
  : \forall (l : \List[Utf8]) (s : Utf8.String) (r : \List[Utf8]),
      read.string l = Result.Ok (s \product r) -> \forsome (p : \List[Utf8]), l = p ++ r.
Proof.
  intros l s r e.
  match &l with | | c l' end.
  - ex &e quodlibet.
  - apply \delta-reduction read.string to &e.
    apply \beta-reduction to &e.
    apply \iota-reduction to &e.
    match (Utf8.test.code.unit &c 0x22%byte) with | | end.
    + match (read.characters &l') with | q | f end |- E.
      * match &q with | cs r' end.
        apply \delta-reduction (_ \map _) to &e.
        apply \beta-reduction to &e.
        simpl &e.
        match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        match (reading.characters.consumption &l' &cs &r' &E) with | introduction p ep end.
        exists (&c :: &p).
        leibniz (List.Law.concatenation.case.recurrence &c &p &r) in |- *.
        leibniz
          <- &er,
          <- &ep
          in |- *.
        quod idem est.
      * ex &e quodlibet.
    + ex &e quodlibet.
Qed.

(* Json.Law.reading.string.inexhaustibility *)
Theorem inexhaustibility
  : \forall (l : \List[Utf8]) (r : \List[Utf8]),
      \neg (read.string l = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - ex (refusal.reason &e) quodlibet.
  - unfold read.string in &e.
    match (Utf8.test.code.unit &c 0x22%byte) with | | end.
    + match (read.characters &l') with | q | f end |- E.
      * ex &e quodlibet.
      *
        unfold (_ \map _) in &e.
        simpl &e.
        leibniz (Result.Law.error.injectivity &e) in &E.
        ipso (reading.characters.inexhaustibility &l' &r &E).
    + ex (refusal.reason &e) quodlibet.
Qed.

End string. (* Json.Law.reading.string *)

Module primitive. (* Json.Law.reading.primitive *)

(* Json.Law.reading.primitive.consumption *)
Theorem consumption
  : \forall (l : \List[Utf8]) (v : Json) (r : \List[Utf8]),
      read.primitive l = Result.Ok (v \product r) -> \forsome (p : \List[Utf8]), l = p ++ r.
Proof.
  intros l v r e.
  match &l with | | c l' end.
  - ex &e quodlibet.
  - unfold read.primitive in &e.
    match (Utf8.test.code.unit &c 0x22%byte) with | | end.
    + match (read.string (&c :: &l')) with | q | f end |- Es.
      * match &q with | s r' end.
        unfold (_ \map _) in &e.
        simpl &e.
        match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
        leibniz (symm &er) in |- *.
        ipso (reading.string.consumption (&c :: &l') &s &r' &Es).
      * ex &e quodlibet.
    + match (Utf8.test.code.unit &c 0x6e%byte) with | | end.
      * match (read.literal (Utf8.String.convert.into.list "null"%utf8) (&c :: &l')) with | r' | f
          end |- E.
        --
          unfold (_ \map _) in &e.
          simpl &e.
          match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er
            end.
          leibniz (symm &er) in |- *.
          ipso (reading.literal.consumption _ (&c :: &l') &r' &E).
        -- ex &e quodlibet.
      * match (Utf8.test.code.unit &c 0x74%byte) with | | end.
        --
          match (read.literal (Utf8.String.convert.into.list "true"%utf8) (&c :: &l')) with | r' | f
            end |- E.
          ++
            unfold (_ \map _) in &e.
            simpl &e.
            match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er
              end.
            leibniz (symm &er) in |- *.
            ipso (reading.literal.consumption _ (&c :: &l') &r' &E).
          ++ ex &e quodlibet.
        --
          match (Utf8.test.code.unit &c 0x66%byte) with | | end.
          ++
            match (read.literal (Utf8.String.convert.into.list "false"%utf8) (&c :: &l')) with | r'
              | f end |- E.
            **
              unfold (_ \map _) in &e.
              simpl &e.
              match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _
                er end.
              leibniz (symm &er) in |- *.
              ipso (reading.literal.consumption _ (&c :: &l') &r' &E).
            ** ex &e quodlibet.
          ++
            lemma number
            : match read.number (&c :: &l') with
              | Result.Error f => Result.Error f
              | Result.Ok ((m \product x) \product r') =>
                  Result.Ok ((Json.Number m x) \product r')
              end = Result.Ok (&v \product &r) ->
              \forsome (p : \List[Utf8]), &c :: &l' = p ++ &r.
            {
              intro en.
              match (read.number (&c :: &l')) with | q | f end |- En.
              - match &q with | n r' end.
                match &n with | m x end.
                match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &en)) with
                | _ er
                end.
                leibniz (symm &er) in |- *.
                ipso (reading.number.consumption (&c :: &l') (&m \product &x) &r' &En).
              - ex &en quodlibet.
            }
            match (Utf8.convert.into.dec &c) with | | d end.
            **
              match (Utf8.test.code.unit &c 0x2d%byte) with | | end.
              --- ipso (&number &e).
              --- ex &e quodlibet.
            ** ipso (&number &e).
Qed.

(* Json.Law.reading.primitive.inexhaustibility *)
Theorem inexhaustibility
  : \forall (l : \List[Utf8]) (r : \List[Utf8]),
      \neg (read.primitive l = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - ex (refusal.reason &e) quodlibet.
  - unfold read.primitive in &e.
    match (Utf8.test.code.unit &c 0x22%byte) with | | end.
    + match (read.string (&c :: &l')) with | q | f end |- Es.
      * ex &e quodlibet.
      *
        unfold (_ \map _) in &e.
        simpl &e.
        leibniz (Result.Law.error.injectivity &e) in &Es.
        ipso (reading.string.inexhaustibility (&c :: &l') &r &Es).
    + match (Utf8.test.code.unit &c 0x6e%byte) with | | end.
      * match (read.literal (Utf8.String.convert.into.list "null"%utf8) (&c :: &l')) with | r' | f
          end |- E.
        -- ex &e quodlibet.
        --
          unfold (_ \map _) in &e.
          simpl &e.
          leibniz (Result.Law.error.injectivity &e) in &E.
          ipso (reading.literal.inexhaustibility _ (&c :: &l') &r &E).
      * match (Utf8.test.code.unit &c 0x74%byte) with | | end.
        --
          match (read.literal (Utf8.String.convert.into.list "true"%utf8) (&c :: &l')) with | r' | f
            end |- E.
          ++ ex &e quodlibet.
          ++
            unfold (_ \map _) in &e.
            simpl &e.
            leibniz (Result.Law.error.injectivity &e) in &E.
            ipso (reading.literal.inexhaustibility _ (&c :: &l') &r &E).
        --
          match (Utf8.test.code.unit &c 0x66%byte) with | | end.
          ++
            match (read.literal (Utf8.String.convert.into.list "false"%utf8) (&c :: &l')) with | r'
              | f end |- E.
            ** ex &e quodlibet.
            **
              unfold (_ \map _) in &e.
              simpl &e.
              leibniz (Result.Law.error.injectivity &e) in &E.
              ipso (reading.literal.inexhaustibility _ (&c :: &l') &r &E).
          ++
            lemma number
            : \neg (match read.number (&c :: &l') with
                 | Result.Error f => Result.Error f
                 | Result.Ok ((m \product x) \product r') =>
                    Result.Ok ((Json.Number m x) \product r')
                 end = Result.Error (Error.OutOfFuel \product &r)).
            {
              intro en.
              match (read.number (&c :: &l')) with | q | f end |- En.
              - match &q with | n r' end.
                match &n with | m x end.
                ex &en quodlibet.
              - leibniz (Result.Law.error.injectivity &en) in &En.
                ipso (reading.number.inexhaustibility (&c :: &l') &r &En).
            }
            match (Utf8.convert.into.dec &c) with | | d end.
            **
              match (Utf8.test.code.unit &c 0x2d%byte) with | | end.
              --- ipso (&number &e).
              --- ex (refusal.reason &e) quodlibet.
            ** ipso (&number &e).
Qed.

End primitive. (* Json.Law.reading.primitive *)

Module elements. (* Json.Law.reading.elements *)

Module case. (* Json.Law.reading.elements.case *)

(* Json.Law.reading.elements.case.recurrence *)
Lemma recurrence
  : \forall (n : \Nat.Fast) (l : \List[Utf8]),
      read.elements (\increment n) l
      = match read.value n l with
        | Result.Error e           => Result.Error e
        | Result.Ok (v \product r) =>
            match List.drop.while test.whitespace r with
            | []      => Result.Error (Error.UnexpectedEnd \product [])
            | c :: r' =>
                match Utf8.test.code.unit c 0x2c%byte with
                | true  =>
                    (Product.map.first (\fun (vs : \List[Json]) . v :: vs))
                      \map (read.elements n r')
                | false =>
                    match Utf8.test.code.unit c 0x5d%byte with
                    | true  => Result.Ok ((v :: []) \product r')
                    | false => Result.Error (Error.UnexpectedCharacter \product (c :: r'))
                    end
                end
            end
        end.
Proof.
  intros n l.
  unfold read.elements at 1 in |- *.
  leibniz (fuel.succession &n) in |- *.
  quod idem est.
Qed.

End case. (* Json.Law.reading.elements.case *)

(* The elements of an array read back, given that each element is: [X] is
 * what follows the opening bracket of the array's text.
 *)
(* Json.Law.reading.elements.inversion *)
Lemma inversion
  : \forall (vs : \List[Json]),
      List.All
        (\fun (a : Json) .
          \forall (f : \Nat.Fast) (l : \List[Utf8]),
            read.digits l = (Literal.DEC.Unsigned.End \product l) ->
            read.fraction l = Result.Ok (None \product l) ->
            read.exponent l = Result.Ok (Bin.Signed.Zero \product l) ->
            read.value (fuel f (Utf8.String.convert.into.list (generator.utf8.string a) ++ l))
              (Utf8.String.convert.into.list (generator.utf8.string a) ++ l)
            = Result.Ok (a \product l))
        vs ->
      \forall (a : Json),
        (\forall (f : \Nat.Fast) (l : \List[Utf8]),
          read.digits l = (Literal.DEC.Unsigned.End \product l) ->
          read.fraction l = Result.Ok (None \product l) ->
          read.exponent l = Result.Ok (Bin.Signed.Zero \product l) ->
          read.value (fuel f (Utf8.String.convert.into.list (generator.utf8.string a) ++ l))
            (Utf8.String.convert.into.list (generator.utf8.string a) ++ l)
          = Result.Ok (a \product l)) ->
        \forall (f : \Nat.Fast) (l : \List[Utf8]) (X : \List[Utf8]),
          Utf8.String.convert.into.list (generator.utf8.string (Json.Array (a :: vs))) ++ l
          = Utf8.OneByte 0x5b%byte \verum :: X ->
          read.elements (\increment (fuel f X)) X
          = Result.Ok ((a :: vs) \product l).
Proof.
  intro vs.
  match &vs with | | b vs' by IH end per List.induction.
  - intros all a Pa f l X H.
    leibniz (generation.utf8.string.case.recurrence.array &a []) in &H.
    simpl &H.
    leibniz
      (List.Law.concatenation.associativity ("["%utf8c :: [])
        (Utf8.String.convert.into.list (generator.utf8.string &a) ++ "]"%utf8c :: []) &l)
      in &H.
    match (List.Law.cons.injectivity &H) with | _ eX end.
    lemma eX' : &X = Utf8.String.convert.into.list (generator.utf8.string &a) ++ "]"%utf8c :: &l.
    {
      leibniz (symm &eX) in |- *.
      ipso (List.Law.concatenation.associativity _ _ _).
    }
    leibniz &eX' in |- *.
    leibniz
      (reading.elements.case.recurrence
        (fuel &f (Utf8.String.convert.into.list (generator.utf8.string &a) ++ "]"%utf8c :: &l))
        (Utf8.String.convert.into.list (generator.utf8.string &a) ++ "]"%utf8c :: &l))
      in |- *.
    leibniz
      (&Pa &f ("]"%utf8c :: &l) (Identity.reflexivity _) (Identity.reflexivity _)
        (Identity.reflexivity _))
      in |- *.
    quod idem est.
  - intros all a Pa f l X H.
    match &all with | Pb all' end.
    match (Utf8.String.convert.into.list (generator.utf8.string (Json.Array (&b :: &vs'))) ++ &l)
      with
    | | c X' end |- H'.
    + leibniz (generation.utf8.string.case.recurrence.array &b &vs') in &H'.
      let proof opened
        := trans (symm (List.Law.concatenation.case.recurrence _ _ &l)), &H'.
      ex &opened quodlibet.
    + let proof H0 := &H'.
      leibniz (generation.utf8.string.case.recurrence.array &a (&b :: &vs')) in &H.
      leibniz (generation.utf8.string.case.recurrence.array &b &vs') in &H'.
      simpl &H, &H'.
      let proof H1 := trans (symm (List.Law.concatenation.associativity _ _ _)), &H.
      let proof H2 := trans (symm (List.Law.concatenation.associativity _ _ _)), &H'.
      match (List.Law.cons.injectivity &H1) with | _ eX end.
      match (List.Law.cons.injectivity &H2) with | ec e2 end.
      leibniz (symm &ec) in &H0.
      lemma eXa : &X = Utf8.String.convert.into.list (generator.utf8.string &a) ++ ","%utf8c :: &X'.
      {
        leibniz
          <- &eX,
          <- &e2
          in |- *.
        ipso
          (trans (List.Law.concatenation.associativity _ _ _),
            (congru (List.concat (Utf8.String.convert.into.list (generator.utf8.string &a))),
              (List.Law.concatenation.associativity _ _ _))).
      }
      leibniz &eXa in |- *.
      leibniz
        (reading.elements.case.recurrence
          (fuel &f (Utf8.String.convert.into.list (generator.utf8.string &a) ++ ","%utf8c :: &X'))
          (Utf8.String.convert.into.list (generator.utf8.string &a) ++ ","%utf8c :: &X'))
        in |- *.
      leibniz
        (&Pa &f (","%utf8c :: &X') (Identity.reflexivity _) (Identity.reflexivity _)
          (Identity.reflexivity _))
        in |- *.
      leibniz?
        (fuel.concatenation &f (Utf8.String.convert.into.list (generator.utf8.string &a))
          (","%utf8c :: &X')),
        (fuel.case.recurrence (fuel &f (Utf8.String.convert.into.list (generator.utf8.string &a)))
          ","%utf8c &X'),
        (fuel.successor (fuel &f (Utf8.String.convert.into.list (generator.utf8.string &a))) &X')
        in |- *.
      ipso
        (congru ((\map) (Product.map.first (\fun (vs : \List[Json]) . &a :: vs))),
          (&IH &all' &b &Pb
            (\increment (fuel &f (Utf8.String.convert.into.list (generator.utf8.string &a))))
            &l &X' &H0)).
Qed.

End elements. (* Json.Law.reading.elements *)

Module members. (* Json.Law.reading.members *)

Module case. (* Json.Law.reading.members.case *)

(* Json.Law.reading.members.case.recurrence *)
Lemma recurrence
  : \forall (n : \Nat.Fast) (l : \List[Utf8]),
      read.members (\increment n) l
      = match read.string (List.drop.while test.whitespace l) with
        | Result.Error e           => Result.Error e
        | Result.Ok (s \product r) =>
            match List.drop.while test.whitespace r with
            | []      => Result.Error (Error.UnexpectedEnd \product [])
            | c :: r' =>
                match Utf8.test.code.unit c 0x3a%byte with
                | false => Result.Error (Error.UnexpectedCharacter \product (c :: r'))
                | true  =>
                    match read.value n r' with
                    | Result.Error e                         => Result.Error e
                    | Result.Ok (v \product r'') =>
                        match List.drop.while test.whitespace r'' with
                        | []        => Result.Error (Error.UnexpectedEnd \product [])
                        | d :: r''' =>
                            match Utf8.test.code.unit d 0x2c%byte with
                            | true  =>
                                (Product.map.first
                                    (\fun (ms : \List[Utf8.String \Product Json]) .
                                      (s \product v) :: ms))
                                  \map (read.members n r''')
                            | false =>
                                match Utf8.test.code.unit d 0x7d%byte with
                                | true  => Result.Ok (((s \product v) :: []) \product r''')
                                | false =>
                                    Result.Error
                                      (Error.UnexpectedCharacter \product (d :: r'''))
                                end
                            end
                        end
                    end
                end
            end
        end.
Proof.
  intros n l.
  unfold read.members at 1 in |- *.
  leibniz (fuel.succession &n) in |- *.
  quod idem est.
Qed.

End case. (* Json.Law.reading.members.case *)

(* One member read, its name and value as [quote] and [generator.utf8.string] write
 * them.
 *)
(* Json.Law.reading.members.step *)
Lemma step
  : \forall (n : Utf8.String) (w : Json) (N : \Nat.Fast) (R : \List[Utf8]),
      read.value N (Utf8.String.convert.into.list (generator.utf8.string w) ++ R)
        = Result.Ok (w \product R) ->
      read.members (\increment N)
        (Utf8.String.convert.into.list (quote n) ++ ":"%utf8c
          :: (Utf8.String.convert.into.list (generator.utf8.string w) ++ R))
      = match List.drop.while test.whitespace R with
        | []        => Result.Error (Error.UnexpectedEnd \product [])
        | d :: r''' =>
            match Utf8.test.code.unit d 0x2c%byte with
            | true  =>
                (Product.map.first
                    (\fun (ms : \List[Utf8.String \Product Json]) . (n \product w) :: ms))
                  \map (read.members N r''')
            | false =>
                match Utf8.test.code.unit d 0x7d%byte with
                | true  => Result.Ok (((n \product w) :: []) \product r''')
                | false => Result.Error (Error.UnexpectedCharacter \product (d :: r'''))
                end
            end
        end.
Proof.
  intros n w N R h.
  leibniz
    (reading.members.case.recurrence &N
      (Utf8.String.convert.into.list (quote &n) ++ ":"%utf8c
        :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ &R)))
    in |- *.
  lemma skipped
    : List.drop.while test.whitespace
        (Utf8.String.convert.into.list (quote &n) ++ ":"%utf8c
          :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ &R))
      = Utf8.String.convert.into.list (quote &n) ++ ":"%utf8c
        :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ &R).
  {
    let proof e
      := symm
          (trans
            (symm
              (List.Law.concatenation.case.recurrence _ _
                (":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ &R)))),
            (Identity.reflexivity
              (Utf8.String.convert.into.list (quote &n)
                ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ &R)))).
    leibniz &e in |- *.
    quod idem est.
  }
  leibniz &skipped in |- *.
  leibniz
    (reading.string.inversion &n
      (":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ &R)))
    in |- *.
  simpl.
  leibniz &h in |- *.
  quod idem est.
Qed.

(* The members of an object read back, given that each value is: [X] is what
 * follows the opening brace of the object's text.
 *)
(* Json.Law.reading.members.inversion *)
Lemma inversion
  : \forall (ms : \List[Utf8.String \Product Json]),
      List.All
        (\fun (p : Utf8.String \Product Json) .
          \forall (f : \Nat.Fast) (l : \List[Utf8]),
            read.digits l = (Literal.DEC.Unsigned.End \product l) ->
            read.fraction l = Result.Ok (None \product l) ->
            read.exponent l = Result.Ok (Bin.Signed.Zero \product l) ->
            read.value
              (fuel f (Utf8.String.convert.into.list (generator.utf8.string (\pi_2 p)) ++ l))
              (Utf8.String.convert.into.list (generator.utf8.string (\pi_2 p)) ++ l)
            = Result.Ok ((\pi_2 p) \product l))
        ms ->
      \forall (n : Utf8.String) (w : Json),
        (\forall (f : \Nat.Fast) (l : \List[Utf8]),
          read.digits l = (Literal.DEC.Unsigned.End \product l) ->
          read.fraction l = Result.Ok (None \product l) ->
          read.exponent l = Result.Ok (Bin.Signed.Zero \product l) ->
          read.value (fuel f (Utf8.String.convert.into.list (generator.utf8.string w) ++ l))
            (Utf8.String.convert.into.list (generator.utf8.string w) ++ l)
          = Result.Ok (w \product l)) ->
        \forall (f : \Nat.Fast) (l : \List[Utf8]) (X : \List[Utf8]),
          Utf8.String.convert.into.list (generator.utf8.string (Json.Object ((n \product w) :: ms)))
            ++ l
          = Utf8.OneByte 0x7b%byte \verum :: X ->
          read.members (\increment (fuel f X)) X
          = Result.Ok (((n \product w) :: ms) \product l).
Proof.
  intro ms.
  match &ms with | | q ms' by IH end per List.induction.
  - intros all n w Pw f l X H.
    leibniz (generation.utf8.string.case.recurrence.object &n &w []) in &H.
    simpl &H.
    let proof H1 := trans (symm (List.Law.concatenation.associativity _ _ _)), &H.
    match (List.Law.cons.injectivity &H1) with | _ eX end.
    lemma eX'
      : &X
        = Utf8.String.convert.into.list (quote &n)
            ++ ":"%utf8c
                :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l).
    {
      leibniz (symm &eX) in |- *.
      ipso
        (trans (List.Law.concatenation.associativity _ _ _),
          (trans (List.Law.concatenation.associativity _ _ _),
            (congru (List.concat (Utf8.String.convert.into.list (quote &n))),
              (List.Law.concatenation.associativity _ _ _)))).
    }
    leibniz &eX' in |- *.
    lemma value
      : read.value
          (fuel &f
            (Utf8.String.convert.into.list (quote &n)
              ++ ":"%utf8c
                  :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l)))
          (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l)
        = Result.Ok (&w \product ("}"%utf8c :: &l)).
    {
      leibniz?
        (fuel.concatenation &f (Utf8.String.convert.into.list (quote &n))
          (":"%utf8c
            :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l))),
        (fuel.case.recurrence (fuel &f (Utf8.String.convert.into.list (quote &n))) ":"%utf8c
          (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l)),
        (fuel.successor (fuel &f (Utf8.String.convert.into.list (quote &n)))
            (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l)),
        (fuel.successor (\increment (fuel &f (Utf8.String.convert.into.list (quote &n))))
            (Utf8.String.convert.into.list (generator.utf8.string &w) ++ "}"%utf8c :: &l))
        in |- *.
      ipso
        (&Pw (\increment (\increment (fuel &f (Utf8.String.convert.into.list (quote &n)))))
          ("}"%utf8c :: &l) (Identity.reflexivity _) (Identity.reflexivity _)
          (Identity.reflexivity _)).
    }
    leibniz (reading.members.step &n &w _ ("}"%utf8c :: &l) &value) in |- *.
    quod idem est.
  - intros all n w Pw f l X H.
    match &q with | k u end.
    match &all with | Pu all' end.
    match (Utf8.String.convert.into.list
      (generator.utf8.string (Json.Object ((&k \product &u) :: &ms')))
      ++ &l)
      with
    | | c X'' end |- H'.
    + leibniz (generation.utf8.string.case.recurrence.object &k &u &ms') in &H'.
      let proof opened
        := trans (symm (List.Law.concatenation.case.recurrence _ _ &l)), &H'.
      ex &opened quodlibet.
    + let proof H0 := &H'.
      leibniz (generation.utf8.string.case.recurrence.object &n &w ((&k \product &u) :: &ms')) in &H.
      leibniz (generation.utf8.string.case.recurrence.object &k &u &ms') in &H'.
      simpl &H, &H'.
      let proof H1 := trans (symm (List.Law.concatenation.associativity _ _ _)), &H.
      let proof H2 := trans (symm (List.Law.concatenation.associativity _ _ _)), &H'.
      match (List.Law.cons.injectivity &H1) with | _ eX end.
      match (List.Law.cons.injectivity &H2) with | ec e2 end.
      leibniz (symm &ec) in &H0.
      lemma eXa
        : &X
          = Utf8.String.convert.into.list (quote &n)
              ++ ":"%utf8c
                  ::
                    (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X'').
      {
        leibniz
          <- &eX,
          <- &e2
          in |- *.
        ipso
          (trans (List.Law.concatenation.associativity _ _ _),
            (trans (List.Law.concatenation.associativity _ _ _),
              (congru (List.concat (Utf8.String.convert.into.list (quote &n))),
                (trans (List.Law.concatenation.associativity _ _ _),
                  (congru
                    (\fun (z : \List[Utf8]) .
                      (":"%utf8c :: []) ++ (Utf8.String.convert.into.list (generator.utf8.string &w) ++ z)),
                    (List.Law.concatenation.associativity _ _ _)))))).
      }
      leibniz &eXa in |- *.
      lemma value
        : read.value
            (fuel &f
              (Utf8.String.convert.into.list (quote &n)
                ++ ":"%utf8c
                    ::
                      (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c
                        :: &X'')))
            (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X'')
          = Result.Ok (&w \product (","%utf8c :: &X'')).
      {
        leibniz?
          (fuel.concatenation &f (Utf8.String.convert.into.list (quote &n))
            (":"%utf8c
              :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X''))),
          (fuel.case.recurrence (fuel &f (Utf8.String.convert.into.list (quote &n))) ":"%utf8c
            (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X'')),
          (fuel.successor (fuel &f (Utf8.String.convert.into.list (quote &n)))
              (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X'')),
          (fuel.successor (\increment (fuel &f (Utf8.String.convert.into.list (quote &n))))
              (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X''))
          in |- *.
        ipso
          (&Pw (\increment (\increment (fuel &f (Utf8.String.convert.into.list (quote &n)))))
            (","%utf8c :: &X'') (Identity.reflexivity _) (Identity.reflexivity _)
            (Identity.reflexivity _)).
      }
      lemma remaining
        : fuel &f
            (Utf8.String.convert.into.list (quote &n)
              ++ ":"%utf8c
                  ::
                    (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X''))
          = (\increment
              (fuel
                (\increment (\increment (\increment
                  (fuel (fuel &f (Utf8.String.convert.into.list (quote &n)))
                    (Utf8.String.convert.into.list (generator.utf8.string &w))))))
                &X'')).
      {
        leibniz
          -> (fuel.concatenation &f (Utf8.String.convert.into.list (quote &n))
            (":"%utf8c
              :: (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X''))),
          -> (fuel.case.recurrence (fuel &f (Utf8.String.convert.into.list (quote &n))) ":"%utf8c
            (Utf8.String.convert.into.list (generator.utf8.string &w) ++ ","%utf8c :: &X'')),
          -> (fuel.concatenation (fuel &f (Utf8.String.convert.into.list (quote &n)))
            (Utf8.String.convert.into.list (generator.utf8.string &w)) (","%utf8c :: &X'')),
          -> (fuel.case.recurrence
            (fuel (fuel &f (Utf8.String.convert.into.list (quote &n)))
              (Utf8.String.convert.into.list (generator.utf8.string &w)))
            ","%utf8c &X'')
          in |- *.
        leibniz
          -> (fuel.successor
            (\increment (\increment
              (fuel (fuel &f (Utf8.String.convert.into.list (quote &n)))
                (Utf8.String.convert.into.list (generator.utf8.string &w)))))
            &X''),
          -> (fuel.successor
            (\increment
              (fuel (fuel &f (Utf8.String.convert.into.list (quote &n)))
                (Utf8.String.convert.into.list (generator.utf8.string &w))))
            &X''),
          -> (fuel.successor
            (fuel (fuel &f (Utf8.String.convert.into.list (quote &n)))
              (Utf8.String.convert.into.list (generator.utf8.string &w)))
            &X'')
          in |- *.
        quod idem est.
      }
      leibniz (reading.members.step &n &w _ (","%utf8c :: &X'') &value) in |- *.
      ipso
        (congru
          ((\map)
            (Product.map.first
              (\fun (ms : \List[Utf8.String \Product Json]) . (&n \product &w) :: ms))),
          (trans
            (congru (\fun (N : \Nat.Fast) . read.members N &X''), &remaining),
            (&IH &all' &k &u &Pu _ &l &X'' &H0))).
Qed.

End members. (* Json.Law.reading.members *)

Module value. (* Json.Law.reading.value *)

Module case. (* Json.Law.reading.value.case *)

(* Json.Law.reading.value.case.recurrence *)
Lemma recurrence
  : \forall (n : \Nat.Fast) (l : \List[Utf8]),
      read.value (\increment n) l
      = match List.drop.while test.whitespace l with
        | []     => Result.Error (Error.UnexpectedEnd \product [])
        | c :: r =>
            match Utf8.test.code.unit c 0x5b%byte with
            | true  =>
                match List.drop.while test.whitespace r with
                | []      => Result.Error (Error.UnexpectedEnd \product [])
                | d :: r' =>
                    match Utf8.test.code.unit d 0x5d%byte with
                    | true  => Result.Ok (Json.Array [] \product r')
                    | false =>
                        (Product.map.first Json.Array) \map (read.elements n r)
                    end
                end
            | false =>
                match Utf8.test.code.unit c 0x7b%byte with
                | true  =>
                    match List.drop.while test.whitespace r with
                    | []      => Result.Error (Error.UnexpectedEnd \product [])
                    | d :: r' =>
                        match Utf8.test.code.unit d 0x7d%byte with
                        | true  => Result.Ok (Json.Object [] \product r')
                        | false =>
                            (Product.map.first Json.Object)
                              \map (read.members n r)
                        end
                    end
                | false => read.primitive (List.drop.while test.whitespace l)
                end
            end
        end.
Proof.
  intros n l.
  unfold read.value at 1 in |- *.
  leibniz (fuel.succession &n) in |- *.
  quod idem est.
Qed.

End case. (* Json.Law.reading.value.case *)

(* The three readers of a fuel at once, as each calls the others. *)
(* Json.Law.reading.value.consumption *)
Theorem consumption
  : \forall (f : \Nat.Fast),
      (\forall (l : \List[Utf8]) (v : Json) (r : \List[Utf8]),
        read.value f l = Result.Ok (v \product r) ->
        \forsome (p : \List[Utf8]), l = p ++ r)
      \Conjunction (\forall (l : \List[Utf8]) (vs : \List[Json]) (r : \List[Utf8]),
                      read.elements f l = Result.Ok (vs \product r) ->
                      \forsome (p : \List[Utf8]), l = p ++ r)
      \Conjunction
        (\forall (l : \List[Utf8]) (ms : \List[Utf8.String \Product Json]) (r : \List[Utf8]),
                      read.members f l = Result.Ok (ms \product r) ->
                      \forsome (p : \List[Utf8]), l = p ++ r).
Proof.
  lemma base
    : (\forall (l : \List[Utf8]) (v : Json) (r : \List[Utf8]),
        read.Readers.value read.exhausted l = Result.Ok (v \product r) ->
        \forsome (p : \List[Utf8]), l = p ++ r)
      \Conjunction (\forall (l : \List[Utf8]) (vs : \List[Json]) (r : \List[Utf8]),
                      read.Readers.elements read.exhausted l = Result.Ok (vs \product r) ->
                      \forsome (p : \List[Utf8]), l = p ++ r)
      \Conjunction
        (\forall (l : \List[Utf8]) (ms : \List[Utf8.String \Product Json]) (r : \List[Utf8]),
                      read.Readers.members read.exhausted l = Result.Ok (ms \product r) ->
                      \forsome (p : \List[Utf8]), l = p ++ r).
  {
    divide et impera.
    + intros l v r e.
      simpl &e.
      match (List.drop.while test.whitespace &l) with | | c r0 end; ex &e quodlibet.
    + divide et impera.
      * quod est absurdum.
      * intros l ms r e.
        ex &e quodlibet.
  }
  lemma step
    : \forall (R : read.Readers),
        ((\forall (l : \List[Utf8]) (v : Json) (r : \List[Utf8]),
          read.Readers.value R l = Result.Ok (v \product r) ->
          \forsome (p : \List[Utf8]), l = p ++ r)
        \Conjunction (\forall (l : \List[Utf8]) (vs : \List[Json]) (r : \List[Utf8]),
                        read.Readers.elements R l = Result.Ok (vs \product r) ->
                        \forsome (p : \List[Utf8]), l = p ++ r)
        \Conjunction
          (\forall (l : \List[Utf8]) (ms : \List[Utf8.String \Product Json]) (r : \List[Utf8]),
                        read.Readers.members R l = Result.Ok (ms \product r) ->
                        \forsome (p : \List[Utf8]), l = p ++ r)) ->
        (\forall (l : \List[Utf8]) (v : Json) (r : \List[Utf8]),
          read.Readers.value (read.step R) l = Result.Ok (v \product r) ->
          \forsome (p : \List[Utf8]), l = p ++ r)
        \Conjunction (\forall (l : \List[Utf8]) (vs : \List[Json]) (r : \List[Utf8]),
                        read.Readers.elements (read.step R) l = Result.Ok (vs \product r) ->
                        \forsome (p : \List[Utf8]), l = p ++ r)
        \Conjunction
          (\forall (l : \List[Utf8]) (ms : \List[Utf8.String \Product Json]) (r : \List[Utf8]),
                        read.Readers.members (read.step R) l = Result.Ok (ms \product r) ->
                        \forsome (p : \List[Utf8]), l = p ++ r).
  {
    intros R IH.
    match &IH with | IV IEM end.
    match &IEM with | IE IM end.
    divide et impera.
    + intros l v r e.
      simpl &e.
      let proof w := reading.whitespace.consumption &l.
      match (List.drop.while test.whitespace &l) with | | c r0 end.
      * ex &e quodlibet.
      * let proof w1
          : \forsome (q : \List[Utf8]), &c :: &r0 = q ++ &r0
          := Exists.introduction (&c :: []) (Identity.reflexivity _).
        match (Utf8.test.code.unit &c 0x5b%byte) with | | end.
        --
          let proof w0 := reading.whitespace.consumption &r0.
          match (List.drop.while test.whitespace &r0) with | | d r1 end.
          ++ ex &e quodlibet.
          ++
            match (Utf8.test.code.unit &d 0x5d%byte) with | | end.
            **
              match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with
              | _ er end.
              leibniz (symm &er) in |- *.
              ipso
                (List.Law.concatenation.suffix.transitivity &l (&c :: &r0) &r1 &w
                  (List.Law.concatenation.suffix.transitivity (&c :: &r0) &r0 &r1 &w1
                    (List.Law.concatenation.suffix.transitivity &r0 (&d :: &r1) &r1 &w0
                      (Exists.introduction (&d :: []) (Identity.reflexivity _))))).
            **
              match (read.Readers.elements &R &r0) with | q | g end |- E.
              { match &q with | vs r2 end.
                unfold (_ \map _) in &e.
                simpl &e.
                match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with
                | _ er end.
                leibniz (symm &er) in |- *.
                ipso
                  (List.Law.concatenation.suffix.transitivity &l (&c :: &r0) &r2 &w
                    (List.Law.concatenation.suffix.transitivity (&c :: &r0) &r0 &r2 &w1
                      (&IE &r0 &vs &r2 &E))). }
              ex &e quodlibet.
        --
          match (Utf8.test.code.unit &c 0x7b%byte) with | | end.
          ++
            let proof w0 := reading.whitespace.consumption &r0.
            match (List.drop.while test.whitespace &r0) with | | d r1 end.
            ** ex &e quodlibet.
            **
              match (Utf8.test.code.unit &d 0x7d%byte) with | | end.
              { match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with
                | _ er end.
                leibniz (symm &er) in |- *.
                ipso
                  (List.Law.concatenation.suffix.transitivity &l (&c :: &r0) &r1 &w
                    (List.Law.concatenation.suffix.transitivity (&c :: &r0) &r0 &r1 &w1
                      (List.Law.concatenation.suffix.transitivity &r0 (&d :: &r1) &r1 &w0
                        (Exists.introduction (&d :: []) (Identity.reflexivity _))))). }
              match (read.Readers.members &R &r0) with | q | g end |- E.
              { match &q with | ms r2 end.
                unfold (_ \map _) in &e.
                simpl &e.
                match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with
                | _ er end.
                leibniz (symm &er) in |- *.
                ipso
                  (List.Law.concatenation.suffix.transitivity &l (&c :: &r0) &r2 &w
                    (List.Law.concatenation.suffix.transitivity (&c :: &r0) &r0 &r2 &w1
                      (&IM &r0 &ms &r2 &E))). }
              ex &e quodlibet.
          ++
            ipso
              (List.Law.concatenation.suffix.transitivity &l (&c :: &r0) &r &w
                (reading.primitive.consumption (&c :: &r0) &v &r &e)).
    + divide et impera.
      * intros l vs r e.
        simpl &e.
        match (read.Readers.value &R &l) with | q | g end |- E.
        { match &q with | v r0 end.
          let proof w := &IV &l &v &r0 &E.
          let proof w0 := reading.whitespace.consumption &r0.
          match (List.drop.while test.whitespace &r0) with | | c r1 end.
          { ex &e quodlibet. }
          let proof w1
            : \forsome (q : \List[Utf8]), &c :: &r1 = q ++ &r1
            := Exists.introduction (&c :: []) (Identity.reflexivity _).
          match (Utf8.test.code.unit &c 0x2c%byte) with | | end.
          --
            match (read.Readers.elements &R &r1) with | q' | g end |- E'.
            { match &q' with | vs' r2 end.
              unfold (_ \map _) in &e.
              simpl &e.
              match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _
                er end.
              leibniz (symm &er) in |- *.
              ipso
                (List.Law.concatenation.suffix.transitivity &l &r0 &r2 &w
                  (List.Law.concatenation.suffix.transitivity &r0 (&c :: &r1) &r2 &w0
                    (List.Law.concatenation.suffix.transitivity (&c :: &r1) &r1 &r2 &w1
                      (&IE &r1 &vs' &r2 &E')))). }
            ex &e quodlibet.
          --
            match (Utf8.test.code.unit &c 0x5d%byte) with | | end.
            ++
              match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _
                er end.
              leibniz (symm &er) in |- *.
              ipso
                (List.Law.concatenation.suffix.transitivity &l &r0 &r1 &w
                  (List.Law.concatenation.suffix.transitivity &r0 (&c :: &r1) &r1 &w0 &w1)).
            ++ ex &e quodlibet. }
        ex &e quodlibet.
      * intros l ms r e.
        simpl &e.
        let proof w := reading.whitespace.consumption &l.
        match (read.string (List.drop.while test.whitespace &l)) with | q | g end |- Es.
        { match &q with | n r0 end.
          let proof a0
            :=
              List.Law.concatenation.suffix.transitivity &l (List.drop.while test.whitespace &l) &r0
                &w
                (reading.string.consumption (List.drop.while test.whitespace &l) &n &r0 &Es).
          let proof w0 := reading.whitespace.consumption &r0.
          match (List.drop.while test.whitespace &r0) with | | c r1 end.
          { ex &e quodlibet. }
          let proof w1
            : \forsome (q : \List[Utf8]), &c :: &r1 = q ++ &r1
            := Exists.introduction (&c :: []) (Identity.reflexivity _).
          let proof a1
            := List.Law.concatenation.suffix.transitivity &l &r0 &r1 &a0
                (List.Law.concatenation.suffix.transitivity &r0 (&c :: &r1) &r1 &w0 &w1).
          match (Utf8.test.code.unit &c 0x3a%byte) with | | end.
          --
            match (read.Readers.value &R &r1) with | q' | g end |- Ev.
            { match &q' with | v r2 end.
              let proof a2
                := List.Law.concatenation.suffix.transitivity &l &r1 &r2 &a1 (&IV &r1 &v &r2 &Ev).
              let proof w2 := reading.whitespace.consumption &r2.
              match (List.drop.while test.whitespace &r2) with | | d r3 end.
              { ex &e quodlibet. }
              let proof w3
                : \forsome (q : \List[Utf8]), &d :: &r3 = q ++ &r3
                := Exists.introduction (&d :: []) (Identity.reflexivity _).
              let proof a3
                := List.Law.concatenation.suffix.transitivity &l &r2 &r3 &a2
                    (List.Law.concatenation.suffix.transitivity &r2 (&d :: &r3) &r3 &w2 &w3).
              match (Utf8.test.code.unit &d 0x2c%byte) with | | end.
              ++
                match (read.Readers.members &R &r3) with | q'' | g end |- Em.
                { match &q'' with | ms' r4 end.
                  unfold (_ \map _) in &e.
                  simpl &e.
                  match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with
                  | _ er end.
                  leibniz (symm &er) in |- *.
                  ipso
                    (List.Law.concatenation.suffix.transitivity &l &r3 &r4 &a3
                      (&IM &r3 &ms' &r4 &Em)). }
                ex &e quodlibet.
              ++
                match (Utf8.test.code.unit &d 0x7d%byte) with | | end.
                **
                  match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with
                  | _ er end.
                  leibniz (symm &er) in |- *.
                  ipso &a3.
                ** ex &e quodlibet. }
            ex &e quodlibet.
          -- ex &e quodlibet. }
        ex &e quodlibet.
  }
  lemma iteration
    : \forall (g : \Nat.Fast) (R : read.Readers),
        ((\forall (l : \List[Utf8]) (v : Json) (r : \List[Utf8]),
          read.Readers.value R l = Result.Ok (v \product r) ->
          \forsome (p : \List[Utf8]), l = p ++ r)
        \Conjunction (\forall (l : \List[Utf8]) (vs : \List[Json]) (r : \List[Utf8]),
                        read.Readers.elements R l = Result.Ok (vs \product r) ->
                        \forsome (p : \List[Utf8]), l = p ++ r)
        \Conjunction
          (\forall (l : \List[Utf8]) (ms : \List[Utf8.String \Product Json]) (r : \List[Utf8]),
                        read.Readers.members R l = Result.Ok (ms \product r) ->
                        \forsome (p : \List[Utf8]), l = p ++ r)) ->
        (\forall (l : \List[Utf8]) (v : Json) (r : \List[Utf8]),
          read.Readers.value (read.iterate g R) l = Result.Ok (v \product r) ->
          \forsome (p : \List[Utf8]), l = p ++ r)
        \Conjunction (\forall (l : \List[Utf8]) (vs : \List[Json]) (r : \List[Utf8]),
                        read.Readers.elements (read.iterate g R) l = Result.Ok (vs \product r) ->
                        \forsome (p : \List[Utf8]), l = p ++ r)
        \Conjunction
          (\forall (l : \List[Utf8]) (ms : \List[Utf8.String \Product Json]) (r : \List[Utf8]),
                        read.Readers.members (read.iterate g R) l = Result.Ok (ms \product r) ->
                        \forsome (p : \List[Utf8]), l = p ++ r).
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

Module opening. (* Json.Law.reading.value.opening *)

(* After the opening bracket of an array that holds [v] first, nothing but
 * its elements is left to read, whatever [v] is.
 *)
(* Json.Law.reading.value.opening.array *)
Lemma array
  : \forall (v : Json) (Y : \List[Utf8]) (n : \Nat.Fast),
      read.value (\increment n)
        (Utf8.OneByte 0x5b%byte \verum
          :: (Utf8.String.convert.into.list (generator.utf8.string v) ++ Y))
      = (Product.map.first Json.Array)
          \map (read.elements n (Utf8.String.convert.into.list (generator.utf8.string v) ++ Y)).
Proof.
  intros v Y n.
  leibniz
    (reading.value.case.recurrence &n
      (Utf8.OneByte 0x5b%byte \verum
        :: (Utf8.String.convert.into.list (generator.utf8.string &v) ++ &Y)))
    in |- *.
  match &v with | | b | m x | s | l | l end.
  - quod idem est.
  - match &b with | | end; quod idem est.
  - match &m with | p | | p end.
    + match &x with | q | | q end.
      * lemma regroup
          : Utf8.String.convert.into.list
              (generator.utf8.string (Json.Number (Bin.Signed.Negative &p) (Bin.Signed.Negative &q)))
            = "-"%utf8c
              :: (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
                ++ Utf8.String.convert.into.list
                  ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8).
        {
          ipso
            (List.Law.concatenation.associativity ("-"%utf8c :: [])
              (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p)))
              (Utf8.String.convert.into.list
                  ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8)).
        }
        let proof e := head_exposure _ _ &Y _ &regroup.
        leibniz &e in |- *.
        quod idem est.
      *
        let proof e
          := head_exposure
              (Utf8.String.convert.into.list (generator.utf8.string (Json.Number (Bin.Signed.Negative &p) Bin.Signed.Zero)))
              _ &Y _ (refl _).
        leibniz &e in |- *.
        quod idem est.
      * lemma regroup
          : Utf8.String.convert.into.list
              (generator.utf8.string (Json.Number (Bin.Signed.Negative &p) (Bin.Signed.Positive &q)))
            = "-"%utf8c
              :: (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
                ++ Utf8.String.convert.into.list
                  ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8).
        {
          ipso
            (List.Law.concatenation.associativity ("-"%utf8c :: [])
              (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p)))
              (Utf8.String.convert.into.list
                  ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8)).
        }
        let proof e := head_exposure _ _ &Y _ &regroup.
        leibniz &e in |- *.
        quod idem est.
    + match &x with | q | | q end.
      *
        let proof e
          := head_exposure
              (Utf8.String.convert.into.list (generator.utf8.string (Json.Number Bin.Signed.Zero (Bin.Signed.Negative &q))))
              _ &Y _ (refl _).
        leibniz &e in |- *.
        quod idem est.
      * quod idem est.
      *
        let proof e
          := head_exposure
              (Utf8.String.convert.into.list (generator.utf8.string (Json.Number Bin.Signed.Zero (Bin.Signed.Positive &q))))
              _ &Y _ (refl _).
        leibniz &e in |- *.
        quod idem est.
    + let proof positive := Nat.Fast.Law.dec.leading.positivity &p.
      match &x with | q | | q end.
      * lemma regroup
          : Utf8.String.convert.into.list
              (generator.utf8.string (Json.Number (Bin.Signed.Positive &p) (Bin.Signed.Negative &q)))
              ++ &Y
            = Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
              ++ ((Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8)
                    ++ &Y).
        {
          ipso (List.Law.concatenation.associativity
            (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p)))
            (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8)
            &Y).
        }
        leibniz &regroup in |- *.
        let t := (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8) ++ &Y in |- *.
        match (Nat.Fast.convert.into.dec &p) with | | d | d | d | d | d | d | d | d | d | d end.
        -- ex &positive quodlibet.
        -- ex &positive quodlibet.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.one &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.two &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.three &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.four &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.five &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.six &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.seven &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.eight &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.nine &d)) in |- *.
          quod idem est.
      * let proof regroup
          : Utf8.String.convert.into.list
              (generator.utf8.string (Json.Number (Bin.Signed.Positive &p) Bin.Signed.Zero))
              ++ &Y
            = Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p)) ++ &Y
          := Identity.reflexivity _.
        leibniz &regroup in |- *.
        match (Nat.Fast.convert.into.dec &p) with | | d | d | d | d | d | d | d | d | d | d end.
        -- ex &positive quodlibet.
        -- ex &positive quodlibet.
        --
          leibniz (dec_prefix &Y (Utf8.String.Law.conversion.dec.case.recurrence.one &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &Y (Utf8.String.Law.conversion.dec.case.recurrence.two &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &Y (Utf8.String.Law.conversion.dec.case.recurrence.three &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &Y (Utf8.String.Law.conversion.dec.case.recurrence.four &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &Y (Utf8.String.Law.conversion.dec.case.recurrence.five &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &Y (Utf8.String.Law.conversion.dec.case.recurrence.six &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &Y (Utf8.String.Law.conversion.dec.case.recurrence.seven &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &Y (Utf8.String.Law.conversion.dec.case.recurrence.eight &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &Y (Utf8.String.Law.conversion.dec.case.recurrence.nine &d)) in |- *.
          quod idem est.
      * lemma regroup
          : Utf8.String.convert.into.list
              (generator.utf8.string (Json.Number (Bin.Signed.Positive &p) (Bin.Signed.Positive &q)))
              ++ &Y
            = Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
              ++ ((Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8)
                    ++ &Y).
        {
          ipso (List.Law.concatenation.associativity
            (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p)))
            (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8)
            &Y).
        }
        leibniz &regroup in |- *.
        let t := (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8) ++ &Y in |- *.
        match (Nat.Fast.convert.into.dec &p) with | | d | d | d | d | d | d | d | d | d | d end.
        -- ex &positive quodlibet.
        -- ex &positive quodlibet.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.one &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.two &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.three &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.four &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.five &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.six &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.seven &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.eight &d)) in |- *.
          quod idem est.
        --
          leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.nine &d)) in |- *.
          quod idem est.
  - let proof e
      := head_exposure (Utf8.String.convert.into.list (generator.utf8.string (Json.String &s)))
          _ &Y _ (refl _).
    leibniz &e in |- *.
    quod idem est.
  - match &l with | | a l' end.
    + quod idem est.
    + let proof e
        := head_exposure
            (Utf8.String.convert.into.list (generator.utf8.string (Json.Array (&a :: &l'))))
            _ &Y _
            (congru Utf8.String.convert.into.list,
              (generation.utf8.string.case.recurrence.array &a &l')).
      leibniz &e in |- *.
      quod idem est.
  - match &l with | | a l' end.
    + quod idem est.
    + match &a with | k w end.
      let proof e
        := head_exposure
            (Utf8.String.convert.into.list
              (generator.utf8.string (Json.Object ((&k \product &w) :: &l'))))
            _ &Y _
            (congru Utf8.String.convert.into.list,
              (generation.utf8.string.case.recurrence.object &k &w &l')).
      leibniz &e in |- *.
      quod idem est.
Qed.

(* Json.Law.reading.value.opening.object *)
Lemma object
  : \forall (n : \Nat.Fast) (X : \List[Utf8]),
      read.value (\increment n) (Utf8.OneByte 0x7b%byte \verum :: """"%utf8c :: X)
      = (Product.map.first Json.Object) \map (read.members n (""""%utf8c :: X)).
Proof.
  intros n X.
  leibniz (reading.value.case.recurrence &n (Utf8.OneByte 0x7b%byte \verum :: """"%utf8c :: &X)) in |- *.
  quod idem est.
Qed.

End opening. (* Json.Law.reading.value.opening *)

(* A number is read by [read.number], whatever its first character. *)
(* Json.Law.reading.value.number *)
Lemma number
  : \forall (m : Bin.Signed) (x : Bin.Signed) (f : \Nat.Fast) (l : \List[Utf8]),
      read.value
        (fuel f (Utf8.String.convert.into.list (generator.utf8.string (Json.Number m x)) ++ l))
        (Utf8.String.convert.into.list (generator.utf8.string (Json.Number m x)) ++ l)
      = match read.number
        (Utf8.String.convert.into.list (generator.utf8.string (Json.Number m x)) ++ l) with
        | Result.Error e => Result.Error e
        | Result.Ok ((m' \product x') \product r) =>
            Result.Ok ((Json.Number m' x') \product r)
        end.
Proof.
  intros m x f l.
  match
    (fuel.decomposition
      (fuel &f (Utf8.String.convert.into.list (generator.utf8.string (Json.Number &m &x)) ++ &l))
      read.exhausted)
  with | introduction R e end.
  apply \delta-reduction read.value to |- *.
  apply \beta-reduction to |- *.
  leibniz &e in |- *.
  rm &e.
  match &m with | p | | p end.
  - match &x with | q | | q end.
    * lemma regroup
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Negative &p) (Bin.Signed.Negative &q)))
          = "-"%utf8c :: (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
              ++ Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8).
      {
        ipso
          (List.Law.concatenation.associativity ("-"%utf8c :: [])
            (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p)))
            (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8)).
      }
      let proof e := head_exposure _ _ &l _ &regroup.
      leibniz &e in |- *.
      quod idem est.
    *
      let proof e
        := head_exposure
            (Utf8.String.convert.into.list (generator.utf8.string (Json.Number (Bin.Signed.Negative &p) Bin.Signed.Zero)))
            _ &l _ (refl _).
      leibniz &e in |- *.
      quod idem est.
    * lemma regroup
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Negative &p) (Bin.Signed.Positive &q)))
          = "-"%utf8c :: (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
              ++ Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8).
      {
        ipso
          (List.Law.concatenation.associativity ("-"%utf8c :: [])
            (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p)))
            (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8)).
      }
      let proof e := head_exposure _ _ &l _ &regroup.
      leibniz &e in |- *.
      quod idem est.
  - match &x with | q | | q end.
    *
      let proof e
        := head_exposure
            (Utf8.String.convert.into.list (generator.utf8.string (Json.Number Bin.Signed.Zero (Bin.Signed.Negative &q))))
            _ &l _ (refl _).
      leibniz &e in |- *.
      quod idem est.
    * quod idem est.
    *
      let proof e
        := head_exposure
            (Utf8.String.convert.into.list (generator.utf8.string (Json.Number Bin.Signed.Zero (Bin.Signed.Positive &q))))
            _ &l _ (refl _).
      leibniz &e in |- *.
      quod idem est.
  - let proof positive := Nat.Fast.Law.dec.leading.positivity &p.
    match &x with | q | | q end.
    * lemma regroup
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Positive &p) (Bin.Signed.Negative &q)))
            ++ &l
          = Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
            ++ ((Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8)
                  ++ &l).
      {
        ipso (List.Law.concatenation.associativity
          (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p)))
          (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8)
          &l).
      }
      leibniz &regroup in |- *.
      let t := (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q)))%utf8) ++ &l in |- *.
      match (Nat.Fast.convert.into.dec &p) with | | d | d | d | d | d | d | d | d | d | d end.
      -- ex &positive quodlibet.
      -- ex &positive quodlibet.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.one &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.two &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.three &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.four &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.five &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.six &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.seven &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.eight &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.nine &d)) in |- *.
        quod idem est.
    * let proof regroup
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Positive &p) Bin.Signed.Zero))
            ++ &l
          = Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p)) ++ &l
        := Identity.reflexivity _.
      leibniz &regroup in |- *.
      match (Nat.Fast.convert.into.dec &p) with | | d | d | d | d | d | d | d | d | d | d end.
      -- ex &positive quodlibet.
      -- ex &positive quodlibet.
      --
        leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.one &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.two &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.three &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.four &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.five &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.six &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.seven &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.eight &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &l (Utf8.String.Law.conversion.dec.case.recurrence.nine &d)) in |- *.
        quod idem est.
    * lemma regroup
        : Utf8.String.convert.into.list
            (generator.utf8.string (Json.Number (Bin.Signed.Positive &p) (Bin.Signed.Positive &q)))
            ++ &l
          = Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p))
            ++ ((Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8)
                  ++ &l).
      {
        ipso (List.Law.concatenation.associativity
          (Utf8.String.convert.into.list (Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &p)))
          (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8)
          &l).
      }
      leibniz &regroup in |- *.
      let t := (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec &q))%utf8) ++ &l in |- *.
      match (Nat.Fast.convert.into.dec &p) with | | d | d | d | d | d | d | d | d | d | d end.
      -- ex &positive quodlibet.
      -- ex &positive quodlibet.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.one &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.two &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.three &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.four &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.five &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.six &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.seven &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.eight &d)) in |- *.
        quod idem est.
      --
        leibniz (dec_prefix &t (Utf8.String.Law.conversion.dec.case.recurrence.nine &d)) in |- *.
        quod idem est.
Qed.

(* [read.value] reads back every value [generator.utf8.string] writes, on
 * any fuel from [fuel 1] on, when no digit, point or exponent follows the
 * text.
 *)
(* Json.Law.reading.value.inversion *)
Theorem inversion
  : \forall (v : Json) (f : \Nat.Fast) (l : \List[Utf8]),
      read.digits l = (Literal.DEC.Unsigned.End \product l) ->
      read.fraction l = Result.Ok (None \product l) ->
      read.exponent l = Result.Ok (Bin.Signed.Zero \product l) ->
      read.value (fuel f (Utf8.String.convert.into.list (generator.utf8.string v) ++ l))
        (Utf8.String.convert.into.list (generator.utf8.string v) ++ l)
      = Result.Ok (v \product l).
Proof.
  intro v.
  match &v with | | b | m x | s | vs all | ms all end per Json.induction.
  - intros f l hd hf he.
    match
      (fuel.decomposition
        (fuel &f (Utf8.String.convert.into.list (generator.utf8.string Json.Null) ++ &l))
        read.exhausted)
    with | introduction R e end.
    apply \delta-reduction read.value to |- *.
    apply \beta-reduction to |- *.
    leibniz &e in |- *.
    quod idem est.
  - intros f l hd hf he.
    match
      (fuel.decomposition
        (fuel &f (Utf8.String.convert.into.list (generator.utf8.string (Json.Boolean &b)) ++ &l))
        read.exhausted)
    with | introduction R e end.
    apply \delta-reduction read.value to |- *.
    apply \beta-reduction to |- *.
    leibniz &e in |- *.
    rm &e.
    match &b with | | end; quod idem est.
  - intros f l hd hf he.
    leibniz
      -> (reading.value.number &m &x &f &l),
      -> (reading.number.inversion &m &x &l &hd &hf &he)
      in |- *.
    quod idem est.
  - intros f l hd hf he.
    lemma string
      : read.value
          (fuel &f (Utf8.String.convert.into.list (generator.utf8.string (Json.String &s)) ++ &l))
          (Utf8.String.convert.into.list (generator.utf8.string (Json.String &s)) ++ &l)
        = (Product.map.first Json.String)
            \map (read.string (Utf8.String.convert.into.list (quote &s) ++ &l)).
    {
      match
        (fuel.decomposition
          (fuel &f (Utf8.String.convert.into.list (generator.utf8.string (Json.String &s)) ++ &l))
          read.exhausted)
      with | introduction R e end.
      apply \delta-reduction read.value to |- *.
      apply \beta-reduction to |- *.
      leibniz &e in |- *.
      let proof generated
        : Utf8.String.convert.into.list (generator.utf8.string (Json.String &s))
          = """"%utf8c
            :: (Utf8.String.convert.into.list
                  (List.fold.right (\fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
                    Utf8.String.empty (Utf8.String.convert.into.list &s))
                ++ """"%utf8c :: [])
        := quotation.specification &s.
      leibniz
        -> &generated,
        -> (quotation.specification &s),
        -> (List.Law.concatenation.case.recurrence """"%utf8c
              (Utf8.String.convert.into.list
                  (List.fold.right (\fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
                    Utf8.String.empty (Utf8.String.convert.into.list &s))
                ++ """"%utf8c :: [])
              &l)
        in |- *.
      quod idem est.
    }
    leibniz
      -> &string,
      -> (reading.string.inversion &s &l)
      in |- *.
    quod idem est.
  - intros f l hd hf he.
    match &vs with | | a vs' end.
    + match
        (fuel.decomposition
          (fuel &f (Utf8.String.convert.into.list (generator.utf8.string (Json.Array [])) ++ &l))
          read.exhausted)
      with | introduction R e end.
      apply \delta-reduction read.value to |- *.
      apply \beta-reduction to |- *.
      leibniz &e in |- *.
      quod idem est.
    + match &all with | Pa all' end.
      match (Utf8.String.convert.into.list (generator.utf8.string (Json.Array (&a :: &vs'))) ++ &l)
        with
      | | c X end |- H.
      * leibniz (generation.utf8.string.case.recurrence.array &a &vs') in &H.
        let proof opened
          := trans (symm (List.Law.concatenation.case.recurrence _ _ &l)), &H.
        ex &opened quodlibet.
      * let proof H0 := &H.
        leibniz (generation.utf8.string.case.recurrence.array &a &vs') in &H.
        simpl &H.
        let proof H1 := trans (symm (List.Law.concatenation.associativity _ _ _)), &H.
        match (List.Law.cons.injectivity &H1) with | ec eX end.
        leibniz (symm &ec) in &H0 |- *.
        leibniz (fuel.case.recurrence &f (Utf8.OneByte 0x5b%byte \verum) &X) in |- *.
        let proof eA
          : \forsome (Y : \List[Utf8]),
              &X = Utf8.String.convert.into.list (generator.utf8.string &a) ++ Y
          := Exists.introduction _ (trans (symm &eX), (List.Law.concatenation.associativity _ _ _)).
        match &eA with | introduction Y eY end.
        leibniz &eY in |- *.
        leibniz
          (reading.value.opening.array &a &Y
            (\increment
              (fuel &f (Utf8.String.convert.into.list (generator.utf8.string &a) ++ &Y))))
          in |- *.
        leibniz (symm &eY) in |- *.
        leibniz (reading.elements.inversion &vs' &all' &a &Pa &f &l &X &H0) in |- *.
        quod idem est.
  - intros f l hd hf he.
    match &ms with | | p ms' end.
    + match
        (fuel.decomposition
          (fuel &f (Utf8.String.convert.into.list (generator.utf8.string (Json.Object [])) ++ &l))
          read.exhausted)
      with | introduction R e end.
      apply \delta-reduction read.value to |- *.
      apply \beta-reduction to |- *.
      leibniz &e in |- *.
      quod idem est.
    + match &p with | n w end.
      match &all with | Pw all' end.
      match (Utf8.String.convert.into.list
        (generator.utf8.string (Json.Object ((&n \product &w) :: &ms')))
        ++ &l)
      with | | c X end |- H.
      * leibniz (generation.utf8.string.case.recurrence.object &n &w &ms') in &H.
        let proof opened
          := trans (symm (List.Law.concatenation.case.recurrence _ _ &l)), &H.
        ex &opened quodlibet.
      * let proof H0 := &H.
        leibniz (generation.utf8.string.case.recurrence.object &n &w &ms') in &H.
        simpl &H.
        let proof H1 := trans (symm (List.Law.concatenation.associativity _ _ _)), &H.
        match (List.Law.cons.injectivity &H1) with | ec eX end.
        let proof eX1 := trans (symm (List.Law.concatenation.associativity _ _ _)), &eX.
        let proof eX2 := trans (symm (List.Law.concatenation.associativity _ _ _)), &eX1.
        let proof eX3 := trans (symm (List.Law.concatenation.associativity _ _ _)), &eX2.
        leibniz (symm &ec) in &H0 |- *.
        match &X with | | x X1 end.
        -- ex &eX3 quodlibet.
        --
          match (List.Law.cons.injectivity &eX3) with | ex _ end.
          leibniz (symm &ex) in &H0 |- *.
          leibniz (fuel.case.recurrence &f (Utf8.OneByte 0x7b%byte \verum) (""""%utf8c :: &X1)) in |- *.
          leibniz
            (reading.value.opening.object (\increment (fuel &f (""""%utf8c :: &X1)))%nat_fast &X1)
            in |- *.
          leibniz
            (reading.members.inversion &ms' &all' &n &w &Pw &f &l (""""%utf8c :: &X1) &H0)
            in |- *.
          quod idem est.
Qed.

(* Each reader gives one answer on every fuel from [fuel 1 s] on; the
 * three hold together, each reader calling the others on a suffix.
 *)
Module invariance. (* Json.Law.reading.value.invariance *)

(* Json.Law.reading.value.invariance.value *)
Lemma value
  : \forall (c0 : Utf8) (l0 : \List[Utf8]),
      (\forall (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l0 = q ++ s) ->
        (\forall (f : \Nat.Fast) (g : \Nat.Fast),
          read.value (fuel f s) s = read.value (fuel g s) s)
        \Conjunction (\forall (f : \Nat.Fast) (g : \Nat.Fast),
                        read.elements (\increment (fuel f s)) s
                        = read.elements (\increment (fuel g s)) s)
        \Conjunction (\forall (f : \Nat.Fast) (g : \Nat.Fast),
                        read.members (\increment (fuel f s)) s
                        = read.members (\increment (fuel g s)) s)) ->
      \forall (f : \Nat.Fast) (g : \Nat.Fast),
        read.value (fuel f (c0 :: l0)) (c0 :: l0)
        = read.value (fuel g (c0 :: l0)) (c0 :: l0).
Proof.
  intros c0 l0 IH f g.
  leibniz
    -> (fuel.case.recurrence &f &c0 &l0),
    -> (fuel.case.recurrence &g &c0 &l0)
    in |- *.
  leibniz
    -> (reading.value.case.recurrence (\increment (fuel &f &l0)) (&c0 :: &l0)),
    -> (reading.value.case.recurrence (\increment (fuel &g &l0)) (&c0 :: &l0))
    in |- *.
  let proof w := reading.whitespace.consumption (&c0 :: &l0).
  match (List.drop.while test.whitespace (&c0 :: &l0)) with | | c r end.
  - quod idem est.
  - match (List.Law.concatenation.suffix.descent &c0 &l0 &c &r &w) with | introduction q0 e0 end.
    match (&IH &r (Exists.introduction &q0 &e0)) with | _ EM end.
    match &EM with | E M end.
    leibniz &e0 in |- *.
    leibniz
      -> (fuel.concatenation &f &q0 &r),
      -> (fuel.concatenation &g &q0 &r)
      in |- *.
    leibniz (&E (fuel &f &q0) (fuel &g &q0)) in |- *.
    leibniz (&M (fuel &f &q0) (fuel &g &q0)) in |- *.
    quod idem est.
Qed.

(* Json.Law.reading.value.invariance.elements *)
Lemma elements
  : \forall (c0 : Utf8) (l0 : \List[Utf8]),
      (\forall (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l0 = q ++ s) ->
        (\forall (f : \Nat.Fast) (g : \Nat.Fast),
          read.value (fuel f s) s = read.value (fuel g s) s)
        \Conjunction (\forall (f : \Nat.Fast) (g : \Nat.Fast),
                        read.elements (\increment (fuel f s)) s
                        = read.elements (\increment (fuel g s)) s)
        \Conjunction (\forall (f : \Nat.Fast) (g : \Nat.Fast),
                        read.members (\increment (fuel f s)) s
                        = read.members (\increment (fuel g s)) s)) ->
      \forall (f : \Nat.Fast) (g : \Nat.Fast),
        read.elements (\increment (fuel f (c0 :: l0)))%nat_fast (c0 :: l0)
        = read.elements (\increment (fuel g (c0 :: l0)))%nat_fast (c0 :: l0).
Proof.
  intros c0 l0 IH f g.
  leibniz
    -> (reading.elements.case.recurrence (fuel &f (&c0 :: &l0)) (&c0 :: &l0)),
    -> (reading.elements.case.recurrence (fuel &g (&c0 :: &l0)) (&c0 :: &l0))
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
        (List.Law.concatenation.suffix.descent &c0 &l0 &c &r'
          (List.Law.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &cv &w))
      with | introduction q0 e0 end.
      match (&IH &r' (Exists.introduction &q0 &e0)) with | _ EM end.
      match &EM with | E _ end.
      leibniz
        -> (fuel.case.recurrence &f &c0 &l0),
        -> (fuel.case.recurrence &g &c0 &l0),
        -> &e0
        in |- *.
      leibniz
        -> (fuel.concatenation &f &q0 &r'),
        -> (fuel.concatenation &g &q0 &r')
        in |- *.
      leibniz (symm (fuel.successor (fuel &f &q0) &r')) in |- *.
      leibniz (symm (fuel.successor (fuel &g &q0) &r')) in |- *.
      leibniz (&E (\increment (fuel &f &q0)) (\increment (fuel &g &q0))) in |- *.
      quod idem est.
  - quod idem est.
Qed.

(* Json.Law.reading.value.invariance.members *)
Lemma members
  : \forall (c0 : Utf8) (l0 : \List[Utf8]),
      (\forall (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l0 = q ++ s) ->
        (\forall (f : \Nat.Fast) (g : \Nat.Fast),
          read.value (fuel f s) s = read.value (fuel g s) s)
        \Conjunction (\forall (f : \Nat.Fast) (g : \Nat.Fast),
                        read.elements (\increment (fuel f s)) s
                        = read.elements (\increment (fuel g s)) s)
        \Conjunction (\forall (f : \Nat.Fast) (g : \Nat.Fast),
                        read.members (\increment (fuel f s)) s
                        = read.members (\increment (fuel g s)) s)) ->
      \forall (f : \Nat.Fast) (g : \Nat.Fast),
        read.members (\increment (fuel f (c0 :: l0)))%nat_fast (c0 :: l0)
        = read.members (\increment (fuel g (c0 :: l0)))%nat_fast (c0 :: l0).
Proof.
  intros c0 l0 IH f g.
  leibniz
    -> (reading.members.case.recurrence (fuel &f (&c0 :: &l0)) (&c0 :: &l0)),
    -> (reading.members.case.recurrence (fuel &g (&c0 :: &l0)) (&c0 :: &l0))
    in |- *.
  let proof w := reading.whitespace.consumption (&c0 :: &l0).
  match (read.string (List.drop.while test.whitespace (&c0 :: &l0))) with | q | e end |- Es.
  - match &q with | n r end.
    let proof a0
      :=
        List.Law.concatenation.suffix.transitivity (&c0 :: &l0)
          (List.drop.while test.whitespace (&c0 :: &l0)) &r
          &w (reading.string.consumption (List.drop.while test.whitespace (&c0 :: &l0)) &n &r &Es).
    let proof w0 := reading.whitespace.consumption &r.
    match (List.drop.while test.whitespace &r) with | | c r' end.
    + quod idem est.
    + match
        (List.Law.concatenation.suffix.descent &c0 &l0 &c &r'
          (List.Law.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &a0 &w0))
      with | introduction q0 e0 end.
      match (&IH &r' (Exists.introduction &q0 &e0)) with | V _ end.
      leibniz
        -> (fuel.case.recurrence &f &c0 &l0),
        -> (fuel.case.recurrence &g &c0 &l0),
        -> &e0
        in |- *.
      leibniz
        -> (fuel.concatenation &f &q0 &r'),
        -> (fuel.concatenation &g &q0 &r')
        in |- *.
      leibniz (symm (fuel.successor (fuel &f &q0) &r')) in |- *.
      leibniz (symm (fuel.successor (fuel &g &q0) &r')) in |- *.
      leibniz (symm (fuel.successor (\increment (fuel &f &q0)) &r')) in |- *.
      leibniz (symm (fuel.successor (\increment (fuel &g &q0)) &r')) in |- *.
      leibniz
        (&V (\increment (\increment (fuel &g &q0)))
          (\increment (\increment (fuel &f &q0))))
        in |- *.
      match
        (read.value (fuel (\increment (\increment (fuel &f &q0))) &r')
          &r')
      with | q' | e end |- Ev.
      * match &q' with | v r2 end.
        match (reading.value.consumption
                (fuel (\increment (\increment (fuel &f &q0))) &r'))
        with | CV _ end.
        let proof cv := &CV &r' &v &r2 &Ev.
        let proof w2 := reading.whitespace.consumption &r2.
        match (List.drop.while test.whitespace &r2) with | | d r3 end.
        -- quod idem est.
        --
          match (List.Law.concatenation.suffix.transitivity &r' &r2 (&d :: &r3) &cv &w2) with
          | introduction q1 e1 end.
          let proof below
            := List.Law.concatenation.suffix.transitivity &l0 &r' &r3
                  (Exists.introduction &q0 &e0)
                  (List.Law.concatenation.suffix.transitivity &r' (&d :: &r3) &r3
                    (Exists.introduction &q1 &e1)
                    (Exists.introduction (&d :: []) (Identity.reflexivity _))).
          match (&IH &r3 &below) with | _ EM end.
          match &EM with | _ M end.
          leibniz &e1 in |- *.
          leibniz
            -> (fuel.concatenation (\increment (\increment (fuel &f &q0))) &q1
                (&d :: &r3)),
            -> (fuel.concatenation (\increment (\increment (fuel &g &q0))) &q1
                (&d :: &r3))
            in |- *.
          leibniz
            -> (fuel.case.recurrence (fuel (\increment (\increment (fuel &f &q0))) &q1)
                &d &r3),
            -> (fuel.case.recurrence (fuel (\increment (\increment (fuel &g &q0))) &q1)
                &d &r3)
            in |- *.
          leibniz
            <- (fuel.successor
                  (fuel (\increment (\increment (fuel &f &q0))) &q1) &r3),
            <- (fuel.successor
                  (fuel (\increment (\increment (fuel &g &q0))) &q1) &r3)
            in |- *.
          leibniz
            (&M
              (\increment
                (fuel (\increment (\increment (fuel &f &q0))) &q1))%nat_fast
              (\increment
                (fuel (\increment (\increment (fuel &g &q0))) &q1))%nat_fast)
            in |- *.
          quod idem est.
      * quod idem est.
  - quod idem est.
Qed.

End invariance. (* Json.Law.reading.value.invariance *)

(* Json.Law.reading.value.invariance *)
Lemma invariance
  : \forall (l : \List[Utf8]) (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l = q ++ s) ->
      (\forall (f : \Nat.Fast) (g : \Nat.Fast),
        read.value (fuel f s) s = read.value (fuel g s) s)
      \Conjunction (\forall (f : \Nat.Fast) (g : \Nat.Fast),
                      read.elements (\increment (fuel f s)) s
                      = read.elements (\increment (fuel g s)) s)
      \Conjunction (\forall (f : \Nat.Fast) (g : \Nat.Fast),
                      read.members (\increment (fuel f s)) s
                      = read.members (\increment (fuel g s)) s).
Proof.
  intro l.
  match &l with | | c0 l0 by IH end per List.induction.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + leibniz (List.Law.concatenation.left.identity &s) in &e.
      leibniz (symm &e) in |- *.
      divide et impera.
      * intros f g.
        match (fuel.decomposition (fuel &f []) read.exhausted) with | introduction R d end.
        match (fuel.decomposition (fuel &g []) read.exhausted) with | introduction R' d' end.
        apply \delta-reduction read.value to |- *.
        apply \beta-reduction to |- *.
        leibniz
          -> &d,
          -> &d'
          in |- *.
        quod idem est.
      * divide et impera.
        --
          intros f g.
          leibniz
            -> (reading.elements.case.recurrence (fuel &f []) []),
            -> (reading.elements.case.recurrence (fuel &g []) [])
            in |- *.
          match (fuel.decomposition (fuel &f []) read.exhausted) with | introduction R d end.
          match (fuel.decomposition (fuel &g []) read.exhausted) with | introduction R' d' end.
          apply \delta-reduction read.value to |- *.
          apply \beta-reduction to |- *.
          leibniz
            -> &d,
            -> &d'
            in |- *.
          quod idem est.
        --
          intros f g.
          leibniz
            -> (reading.members.case.recurrence (fuel &f []) []),
            -> (reading.members.case.recurrence (fuel &g []) [])
            in |- *.
          quod idem est.
    + leibniz (List.Law.concatenation.case.recurrence &x &q' &s) in &e.
      ex &e quodlibet.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + leibniz (List.Law.concatenation.left.identity &s) in &e.
      leibniz (symm &e) in |- *.
      divide et impera.
      * ipso (reading.value.invariance.value &c0 &l0 &IH).
      * divide et impera.
        -- ipso (reading.value.invariance.elements &c0 &l0 &IH).
        -- ipso (reading.value.invariance.members &c0 &l0 &IH).
    + leibniz (List.Law.concatenation.case.recurrence &x &q' &s) in &e.
      match (List.Law.cons.injectivity &e) with | _ e' end.
      ipso (&IH &s (Exists.introduction &q' &e')).
Qed.

(* Every fuel from [fuel 1 l] on gives the answer that one gives, so a
 * text it refuses is refused on any fuel.
 *)
(* Json.Law.reading.value.sufficiency *)
Theorem sufficiency
  : \forall (f : \Nat.Fast) (l : \List[Utf8]),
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
Module inexhaustibility. (* Json.Law.reading.value.inexhaustibility *)

(* Json.Law.reading.value.inexhaustibility.value *)
Lemma value
  : \forall (c0 : Utf8) (l0 : \List[Utf8]),
      (\forall (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l0 = q ++ s) ->
        (\forall (f : \Nat.Fast) (r : \List[Utf8]),
          \neg (read.value (fuel f s) s
            = Result.Error (Error.OutOfFuel \product r)))
        \Conjunction (\forall (f : \Nat.Fast) (r : \List[Utf8]),
                        \neg (read.elements (\increment (fuel f s)) s
                          = Result.Error (Error.OutOfFuel \product r)))
        \Conjunction (\forall (f : \Nat.Fast) (r : \List[Utf8]),
                        \neg (read.members (\increment (fuel f s)) s
                          = Result.Error (Error.OutOfFuel \product r)))) ->
      \forall (f : \Nat.Fast) (r : \List[Utf8]),
        \neg (read.value (fuel f (c0 :: l0)) (c0 :: l0)
          = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros c0 l0 IH f r e.
  leibniz (fuel.case.recurrence &f &c0 &l0) in &e.
  leibniz (reading.value.case.recurrence (\increment (fuel &f &l0)) (&c0 :: &l0)) in &e.
  let proof w := reading.whitespace.consumption (&c0 :: &l0).
  match (List.drop.while test.whitespace (&c0 :: &l0)) with | | c r0 end.
  - ex (refusal.reason &e) quodlibet.
  - match (List.Law.concatenation.suffix.descent &c0 &l0 &c &r0 &w) with | introduction q0 e0 end.
    match (&IH &r0 (Exists.introduction &q0 &e0)) with | _ EM end.
    match &EM with | E M end.
    leibniz &e0 in &e.
    leibniz (fuel.concatenation &f &q0 &r0) in &e.
    match (Utf8.test.code.unit &c 0x5b%byte) with | | end.
    + match (List.drop.while test.whitespace &r0) with | | d r1 end.
      * ex (refusal.reason &e) quodlibet.
      * match (Utf8.test.code.unit &d 0x5d%byte) with | | end.
        -- ex &e quodlibet.
        --
          match (read.elements (\increment (fuel (fuel &f &q0) &r0)) &r0)
          with | q | g end |- Ee.
          ++ ex &e quodlibet.
          ++
            unfold (_ \map _) in &e.
            simpl &e.
            leibniz (Result.Law.error.injectivity &e) in &Ee.
            ipso (&E (fuel &f &q0) &r &Ee).
    + match (Utf8.test.code.unit &c 0x7b%byte) with | | end.
      * match (List.drop.while test.whitespace &r0) with | | d r1 end.
        -- ex (refusal.reason &e) quodlibet.
        --
          match (Utf8.test.code.unit &d 0x7d%byte) with | | end.
          ++ ex &e quodlibet.
          ++
            match (read.members (\increment (fuel (fuel &f &q0) &r0)) &r0)
            with | q | g end |- Em.
            ** ex &e quodlibet.
            **
              unfold (_ \map _) in &e.
              simpl &e.
              leibniz (Result.Law.error.injectivity &e) in &Em.
              ipso (&M (fuel &f &q0) &r &Em).
      * ipso (reading.primitive.inexhaustibility (&c :: &r0) &r &e).
Qed.

(* Json.Law.reading.value.inexhaustibility.elements *)
Lemma elements
  : \forall (c0 : Utf8) (l0 : \List[Utf8]),
      (\forall (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l0 = q ++ s) ->
        (\forall (f : \Nat.Fast) (r : \List[Utf8]),
          \neg (read.value (fuel f s) s
            = Result.Error (Error.OutOfFuel \product r)))
        \Conjunction (\forall (f : \Nat.Fast) (r : \List[Utf8]),
                        \neg (read.elements (\increment (fuel f s)) s
                          = Result.Error (Error.OutOfFuel \product r)))
        \Conjunction (\forall (f : \Nat.Fast) (r : \List[Utf8]),
                        \neg (read.members (\increment (fuel f s)) s
                          = Result.Error (Error.OutOfFuel \product r)))) ->
      \forall (f : \Nat.Fast) (r : \List[Utf8]),
        \neg (read.elements (\increment (fuel f (c0 :: l0)))%nat_fast (c0 :: l0)
          = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros c0 l0 IH f r e.
  leibniz (reading.elements.case.recurrence (fuel &f (&c0 :: &l0)) (&c0 :: &l0)) in &e.
  match (read.value (fuel &f (&c0 :: &l0)) (&c0 :: &l0)) with | q | g end |- Ev.
  - match &q with | v r0 end.
    match (reading.value.consumption (fuel &f (&c0 :: &l0))) with | CV _ end.
    let proof cv := &CV (&c0 :: &l0) &v &r0 &Ev.
    let proof w := reading.whitespace.consumption &r0.
    match (List.drop.while test.whitespace &r0) with | | c r' end.
    + ex (refusal.reason &e) quodlibet.
    + match (Utf8.test.code.unit &c 0x2c%byte) with | | end.
      * match
          (List.Law.concatenation.suffix.descent &c0 &l0 &c &r'
            (List.Law.concatenation.suffix.transitivity (&c0 :: &l0) &r0 (&c :: &r') &cv &w))
        with | introduction q0 e0 end.
        match (&IH &r' (Exists.introduction &q0 &e0)) with | _ EM end.
        match &EM with | E _ end.
        leibniz
          -> (fuel.case.recurrence &f &c0 &l0),
          -> &e0
          in &e.
        leibniz (fuel.concatenation &f &q0 &r') in &e.
        leibniz (symm (fuel.successor (fuel &f &q0) &r')) in &e.
        match
          (read.elements (\increment (fuel (\increment (fuel &f &q0)) &r'))%nat_fast
            &r')
        with | q' | g end |- Ee.
        -- ex &e quodlibet.
        --
          unfold (_ \map _) in &e.
          simpl &e.
          leibniz (Result.Law.error.injectivity &e) in &Ee.
          ipso (&E (\increment (fuel &f &q0)) &r &Ee).
      * match (Utf8.test.code.unit &c 0x5d%byte) with | | end.
        -- ex &e quodlibet.
        -- ex (refusal.reason &e) quodlibet.
  - leibniz (Result.Law.error.injectivity &e) in &Ev.
    ipso (reading.value.inexhaustibility.value &c0 &l0 &IH &f &r &Ev).
Qed.

(* Json.Law.reading.value.inexhaustibility.members *)
Lemma members
  : \forall (c0 : Utf8) (l0 : \List[Utf8]),
      (\forall (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l0 = q ++ s) ->
        (\forall (f : \Nat.Fast) (r : \List[Utf8]),
          \neg (read.value (fuel f s) s
            = Result.Error (Error.OutOfFuel \product r)))
        \Conjunction (\forall (f : \Nat.Fast) (r : \List[Utf8]),
                        \neg (read.elements (\increment (fuel f s)) s
                          = Result.Error (Error.OutOfFuel \product r)))
        \Conjunction (\forall (f : \Nat.Fast) (r : \List[Utf8]),
                        \neg (read.members (\increment (fuel f s)) s
                          = Result.Error (Error.OutOfFuel \product r)))) ->
      \forall (f : \Nat.Fast) (r : \List[Utf8]),
        \neg (read.members (\increment (fuel f (c0 :: l0)))%nat_fast (c0 :: l0)
          = Result.Error (Error.OutOfFuel \product r)).
Proof.
  intros c0 l0 IH f r e.
  leibniz (reading.members.case.recurrence (fuel &f (&c0 :: &l0)) (&c0 :: &l0)) in &e.
  let proof w := reading.whitespace.consumption (&c0 :: &l0).
  match (read.string (List.drop.while test.whitespace (&c0 :: &l0))) with | q | g end |- Es.
  - match &q with | n r0 end.
    let proof a0
      :=
        List.Law.concatenation.suffix.transitivity (&c0 :: &l0)
          (List.drop.while test.whitespace (&c0 :: &l0)) &r0
          &w (reading.string.consumption (List.drop.while test.whitespace (&c0 :: &l0)) &n &r0 &Es).
    let proof w0 := reading.whitespace.consumption &r0.
    match (List.drop.while test.whitespace &r0) with | | c r' end.
    + ex (refusal.reason &e) quodlibet.
    + match (Utf8.test.code.unit &c 0x3a%byte) with | | end.
      * match
          (List.Law.concatenation.suffix.descent &c0 &l0 &c &r'
            (List.Law.concatenation.suffix.transitivity (&c0 :: &l0) &r0 (&c :: &r') &a0 &w0))
        with | introduction q0 e0 end.
        match (&IH &r' (Exists.introduction &q0 &e0)) with | V _ end.
        leibniz
          -> (fuel.case.recurrence &f &c0 &l0),
          -> &e0
          in &e.
        leibniz (fuel.concatenation &f &q0 &r') in &e.
        leibniz (symm (fuel.successor (fuel &f &q0) &r')) in &e.
        leibniz (symm (fuel.successor (\increment (fuel &f &q0)) &r')) in &e.
        match
          (read.value (fuel (\increment (\increment (fuel &f &q0))) &r')
            &r')
        with | q' | g end |- Ev.
        --
          match &q' with | v r2 end.
          match
            (reading.value.consumption
              (fuel (\increment (\increment (fuel &f &q0))) &r'))
          with | CV _ end.
          let proof cv := &CV &r' &v &r2 &Ev.
          let proof w2 := reading.whitespace.consumption &r2.
          match (List.drop.while test.whitespace &r2) with | | d r3 end.
          ++ ex (refusal.reason &e) quodlibet.
          ++
            match (Utf8.test.code.unit &d 0x2c%byte) with | | end.
            **
              match (List.Law.concatenation.suffix.transitivity &r' &r2 (&d :: &r3) &cv &w2) with
              | introduction q1 e1 end.
              let proof below
                := List.Law.concatenation.suffix.transitivity &l0 &r' &r3
                    (Exists.introduction &q0 &e0)
                    (List.Law.concatenation.suffix.transitivity &r' (&d :: &r3) &r3
                      (Exists.introduction &q1 &e1)
                      (Exists.introduction (&d :: []) (Identity.reflexivity _))).
              match (&IH &r3 &below) with | _ EM end.
              match &EM with | _ M end.
              leibniz &e1 in &e.
              leibniz
                (fuel.concatenation (\increment (\increment (fuel &f &q0))) &q1
                  (&d :: &r3))
                in &e.
              leibniz
                (fuel.case.recurrence (fuel (\increment (\increment (fuel &f &q0))) &q1)
                  &d &r3)
                in &e.
              leibniz (symm (fuel.successor
                    (fuel (\increment (\increment (fuel &f &q0))) &q1) &r3)) in &e.
              match
                (read.members
                  (\increment
                    (fuel
                      (\increment
                        (fuel (\increment (\increment (fuel &f &q0))) &q1))%nat_fast
                      &r3))%nat_fast
                  &r3)
              with | q'' | g end |- Em.
              --- ex &e quodlibet.
              ---
                unfold (_ \map _) in &e.
                simpl &e.
                leibniz (Result.Law.error.injectivity &e) in &Em.
                ipso
                  (&M
                    (\increment
                      (fuel (\increment (\increment (fuel &f &q0))) &q1))%nat_fast
                    &r &Em).
            **
              match (Utf8.test.code.unit &d 0x7d%byte) with | | end.
              --- ex &e quodlibet.
              --- ex (refusal.reason &e) quodlibet.
        --
          leibniz (Result.Law.error.injectivity &e) in &Ev.
          ipso (&V (\increment (\increment (fuel &f &q0))) &r &Ev).
      * ex (refusal.reason &e) quodlibet.
  - leibniz (Result.Law.error.injectivity &e) in &Es.
    ipso (reading.string.inexhaustibility (List.drop.while test.whitespace (&c0 :: &l0)) &r &Es).
Qed.

End inexhaustibility. (* Json.Law.reading.value.inexhaustibility *)

(* Json.Law.reading.value.inexhaustibility *)
Lemma inexhaustibility
  : \forall (l : \List[Utf8]) (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l = q ++ s) ->
      (\forall (f : \Nat.Fast) (r : \List[Utf8]),
        \neg (read.value (fuel f s) s
          = Result.Error (Error.OutOfFuel \product r)))
      \Conjunction (\forall (f : \Nat.Fast) (r : \List[Utf8]),
                      \neg (read.elements (\increment (fuel f s)) s
                        = Result.Error (Error.OutOfFuel \product r)))
      \Conjunction (\forall (f : \Nat.Fast) (r : \List[Utf8]),
                      \neg (read.members (\increment (fuel f s)) s
                        = Result.Error (Error.OutOfFuel \product r))).
Proof.
  intro l.
  match &l with | | c0 l0 by IH end per List.induction.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + leibniz (List.Law.concatenation.left.identity &s) in &e.
      leibniz (symm &e) in |- *.
      divide et impera.
      * intros f r e'.
        match (fuel.decomposition (fuel &f []) read.exhausted) with | introduction R d end.
        apply \delta-reduction read.value to &e'.
        apply \beta-reduction to &e'.
        leibniz &d in &e'.
        ex (refusal.reason &e') quodlibet.
      * divide et impera.
        --
          intros f r e'.
          leibniz (reading.elements.case.recurrence (fuel &f []) []) in &e'.
          match (fuel.decomposition (fuel &f []) read.exhausted) with | introduction R d end.
          apply \delta-reduction read.value to &e'.
          apply \beta-reduction to &e'.
          leibniz &d in &e'.
          ex (refusal.reason &e') quodlibet.
        --
          intros f r e'.
          leibniz (reading.members.case.recurrence (fuel &f []) []) in &e'.
          ex (refusal.reason &e') quodlibet.
    + leibniz (List.Law.concatenation.case.recurrence &x &q' &s) in &e.
      ex &e quodlibet.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + leibniz (List.Law.concatenation.left.identity &s) in &e.
      leibniz (symm &e) in |- *.
      divide et impera.
      * ipso (reading.value.inexhaustibility.value &c0 &l0 &IH).
      * divide et impera.
        -- ipso (reading.value.inexhaustibility.elements &c0 &l0 &IH).
        -- ipso (reading.value.inexhaustibility.members &c0 &l0 &IH).
    + leibniz (List.Law.concatenation.case.recurrence &x &q' &s) in &e.
      match (List.Law.cons.injectivity &e) with | _ e' end.
      ipso (&IH &s (Exists.introduction &q' &e')).
Qed.

End value. (* Json.Law.reading.value *)

End reading. (* Json.Law.reading *)

Module suffix. (* Json.Law.suffix *)

(* Json.Law.suffix.refusal *)
Lemma refusal
  : \forall {A : \Universe} (l : \List[Utf8]) (w : Error \Product \List[Utf8]),
      @Suffix A l (Result.Error w).
Proof.
  intros A l w.
  unfold Suffix in |- *.
  quod est absurdum.
Qed.

(* Json.Law.suffix.acceptance *)
Lemma acceptance
  : \forall {A : \Universe} (l : \List[Utf8]) (v : A) (r : \List[Utf8]),
      (\forsome (p : \List[Utf8]), l = p ++ r) -> Suffix l (Result.Ok (v \product r)).
Proof.
  intros A l v r h.
  unfold Suffix in |- *.
  intros v' r' e.
  match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
  leibniz (symm &er) in |- *.
  ipso &h.
Qed.

(* Json.Law.suffix.widening *)
Lemma widening
  : \forall {A : \Universe} (l : \List[Utf8]) (m : \List[Utf8])
      (q : Result (Error \Product \List[Utf8]) (A \Product \List[Utf8])),
      (\forsome (p : \List[Utf8]), l = p ++ m) -> Suffix m q -> Suffix l q.
Proof.
  intros A l m q h s.
  unfold Suffix in &s |- *.
  intros v r e.
  ipso (List.Law.concatenation.suffix.transitivity &l &m &r &h (&s &v &r &e)).
Qed.

(* Json.Law.suffix.mapping *)
Lemma mapping
  : \forall {A : \Universe} {B : \Universe} (f : A -> B) (l : \List[Utf8]) (m : \List[Utf8])
      (q : Result (Error \Product \List[Utf8]) (A \Product \List[Utf8])),
      (\forsome (p : \List[Utf8]), l = p ++ m) -> Suffix m q ->
      Suffix l ((Product.map.first f) \map q).
Proof.
  intros A B f l m q h s.
  unfold Suffix in &s |- *.
  intros v r e.
  match &q with | q' | g end.
  - match &q' with | a r0 end.
    unfold (_ \map _) in &e.
    simpl &e.
    match (Product.Law.introduction.injectivity (Result.Law.ok.injectivity &e)) with | _ er end.
    leibniz (symm &er) in |- *.
    ipso
      (List.Law.concatenation.suffix.transitivity &l &m &r0 &h
        (&s &a &r0 (Identity.reflexivity _))).
  - ex &e quodlibet.
Qed.

End suffix. (* Json.Law.suffix *)

Module measure. (* Json.Law.measure *)

Module value. (* Json.Law.measure.value *)

(* Json.Law.measure.value.elements *)
Lemma elements
  : \forall (l : \List[Utf8]) (c : Utf8) (r : \List[Utf8]),
      (\forsome (p : \List[Utf8]), l = p ++ c :: r) ->
      Induced (<)%n0 measure (_ \coproduct (r \coproduct _)) (l \coproduct _).
Proof.
  intros l c r h.
  let proof shorter := List.Law.length.suffix.strictness &l &c &r &h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &shorter.
  ipso (Induced.Law.introduction (Nat0.Law.order.doubling _ _ &shorter)).
Qed.

(* Json.Law.measure.value.members *)
Lemma members
  : \forall (l : \List[Utf8]) (c : Utf8) (r : \List[Utf8]),
      (\forsome (p : \List[Utf8]), l = p ++ c :: r) ->
      Induced (<)%n0 measure (_ \coproduct (_ \coproduct r)) (l \coproduct _).
Proof.
  intros l c r h.
  let proof shorter := List.Law.length.suffix.strictness &l &c &r &h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &shorter.
  ipso
    (Induced.Law.introduction
      (Nat0.Law.order.strict.transitivity
        (Nat0.Law.incrementation.order.extensivity
          (Nat0.Fast.convert.into.nat0 (\cardinality &r)
          \add Nat0.Fast.convert.into.nat0 (\cardinality &r)))
        (Nat0.Law.order.doubling _ _ &shorter))).
Qed.

End value. (* Json.Law.measure.value *)

Module elements. (* Json.Law.measure.elements *)

(* Json.Law.measure.elements.value *)
Lemma value
  : \forall (l : \List[Utf8]),
      Induced (<)%n0 measure (l \coproduct _) (_ \coproduct (l \coproduct _)).
Proof.
  intros l.
  ipso
    (Induced.Law.introduction
      (Nat0.Law.incrementation.order.extensivity
        (Nat0.Fast.convert.into.nat0 (\cardinality &l)
        \add Nat0.Fast.convert.into.nat0 (\cardinality &l)))).
Qed.

(* Json.Law.measure.elements.elements *)
Lemma elements
  : \forall (l : \List[Utf8]) (c : Utf8) (r : \List[Utf8]),
      (\forsome (p : \List[Utf8]), l = p ++ c :: r) ->
      Induced (<)%n0 measure
        (_ \coproduct (r \coproduct _)) (_ \coproduct (l \coproduct _)).
Proof.
  intros l c r h.
  let proof shorter
    : (\cardinality &r < \cardinality &l)%nat0_fast
    := List.Law.length.suffix.strictness &l &c &r &h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &shorter.
  let proof double
    := Nat0.Law.order.strict.transitivity
        (Nat0.Law.incrementation.order.extensivity
          (Nat0.Fast.convert.into.nat0 (\cardinality &r)
          \add Nat0.Fast.convert.into.nat0 (\cardinality &r)))
        (Nat0.Law.order.doubling _ _ &shorter).
  let proof raised
    := Nat0.Law.addition.order.strict.monotonicity (Nat0.Positive Nat.One) _ _ &double.
  leibniz
    <- (Nat0.Law.incrementation.specification
          (Nat0.Fast.convert.into.nat0 (\cardinality &r)
          \add Nat0.Fast.convert.into.nat0 (\cardinality &r))),
    <- (Nat0.Law.incrementation.specification
          (Nat0.Fast.convert.into.nat0 (\cardinality &l)
          \add Nat0.Fast.convert.into.nat0 (\cardinality &l)))
    in &raised.
  ipso (Induced.Law.introduction &raised).
Qed.

End elements. (* Json.Law.measure.elements *)

Module members. (* Json.Law.measure.members *)

(* Json.Law.measure.members.value *)
Lemma value
  : \forall (l : \List[Utf8]) (c : Utf8) (r : \List[Utf8]),
      (\forsome (p : \List[Utf8]), l = p ++ c :: r) ->
      Induced (<)%n0 measure (r \coproduct _) (_ \coproduct (_ \coproduct l)).
Proof.
  intros l c r h.
  let proof shorter := List.Law.length.suffix.strictness &l &c &r &h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &shorter.
  ipso
    (Induced.Law.introduction
      (Nat0.Law.order.strict.transitivity
        (Nat0.Law.incrementation.order.extensivity
          (Nat0.Fast.convert.into.nat0 (\cardinality &r)
          \add Nat0.Fast.convert.into.nat0 (\cardinality &r)))
        (Nat0.Law.order.doubling _ _ &shorter))).
Qed.

(* Json.Law.measure.members.members *)
Lemma members
  : \forall (l : \List[Utf8]) (c : Utf8) (r : \List[Utf8]),
      (\forsome (p : \List[Utf8]), l = p ++ c :: r) ->
      Induced (<)%n0 measure
        (_ \coproduct (_ \coproduct r)) (_ \coproduct (_ \coproduct l)).
Proof.
  intros l c r h.
  let proof shorter := List.Law.length.suffix.strictness &l &c &r &h.
  mutatis mutandis (\Nat0.Fast -> \Nat0) in &shorter.
  ipso
    (Induced.Law.introduction
      (Nat0.Law.order.strict.transitivity
        (Nat0.Law.incrementation.order.extensivity
          (Nat0.Fast.convert.into.nat0 (\cardinality &r)
          \add Nat0.Fast.convert.into.nat0 (\cardinality &r)))
        (Nat0.Law.order.doubling _ _ &shorter))).
Qed.

End members. (* Json.Law.measure.members *)

End measure. (* Json.Law.measure *)

End Law1. (* Json.Law *)
Import Law1.


Module descend. (* Json.descend *)

Module step. (* Json.descend.step *)

(* Json.descend.step.value *)
(* [\forall (l : \List[Utf8]),
 *    (\forall (y : Key), Induced (<)%n0 measure y (l \coproduct _) -> Answer y) ->
 *    Answer (l \coproduct _)]
 *)
Definition value := \fun (l : \List[Utf8])
    (recurse : \forall (y : Key), Induced (<)%n0 measure y (l \coproduct _) -> Answer y) .
  match List.drop.while test.whitespace l as m
    return
      (\forsome (p : \List[Utf8]), l = p ++ m) ->
      \Sigma (r : Result (Error \Product \List[Utf8]) (Json \Product \List[Utf8])), Suffix l r
  with
  | [] =>
      \fun (_ : \forsome (p : \List[Utf8]), l = p ++ []) .
        Sigma.introduction (Result.Error (Error.UnexpectedEnd \product []))
          (suffix.refusal l _)
  | c :: r =>
      \fun (w : \forsome (p : \List[Utf8]), l = p ++ c :: r) .
        let below := List.Law.concatenation.suffix.transitivity l (c :: r) r w
                      (Exists.introduction (c :: []) (Identity.reflexivity _)) in
        match Utf8.test.code.unit c 0x5b%byte with
        | true =>
            match List.drop.while test.whitespace r as m
              return
                (\forsome (p : \List[Utf8]), r = p ++ m) ->
                \Sigma (r : Result (Error \Product \List[Utf8]) (Json \Product \List[Utf8])), Suffix
                  l r
            with
            | [] =>
                \fun (_ : \forsome (p : \List[Utf8]), r = p ++ []) .
                  Sigma.introduction (Result.Error (Error.UnexpectedEnd \product []))
                    (suffix.refusal l _)
            | d :: r' =>
                \fun (w' : \forsome (p : \List[Utf8]), r = p ++ d :: r') .
                  match Utf8.test.code.unit d 0x5d%byte with
                  | true =>
                      Sigma.introduction (Result.Ok (Json.Array [] \product r'))
                        (suffix.acceptance l (Json.Array []) r'
                          (List.Law.concatenation.suffix.transitivity l (d :: r') r'
                            (List.Law.concatenation.suffix.transitivity l r (d :: r') below w')
                            (Exists.introduction (d :: []) (Identity.reflexivity _))))
                  | false =>
                      let s := recurse (_ \coproduct (r \coproduct _))
                                (measure.value.elements l c r w) in
                      Sigma.introduction
                        ((Product.map.first Json.Array) \map (Sigma.witness s))
                        (suffix.mapping Json.Array l r (Sigma.witness s) below
                          (Sigma.evidence s))
                  end
            end (reading.whitespace.consumption r)
        | false =>
            match Utf8.test.code.unit c 0x7b%byte with
            | true =>
                match List.drop.while test.whitespace r as m
                  return
                    (\forsome (p : \List[Utf8]), r = p ++ m) ->
                    \Sigma (r : Result (Error \Product \List[Utf8]) (Json \Product \List[Utf8])),
                      Suffix l r
                with
                | [] =>
                    \fun (_ : \forsome (p : \List[Utf8]), r = p ++ []) .
                      Sigma.introduction (Result.Error (Error.UnexpectedEnd \product []))
                        (suffix.refusal l _)
                | d :: r' =>
                    \fun (w' : \forsome (p : \List[Utf8]), r = p ++ d :: r') .
                      match Utf8.test.code.unit d 0x7d%byte with
                      | true =>
                          Sigma.introduction (Result.Ok (Json.Object [] \product r'))
                            (suffix.acceptance l (Json.Object []) r'
                              (List.Law.concatenation.suffix.transitivity l (d :: r') r'
                                (List.Law.concatenation.suffix.transitivity l r (d :: r') below w')
                                (Exists.introduction (d :: []) (Identity.reflexivity _))))
                      | false =>
                          let s := recurse (_ \coproduct (_ \coproduct r))
                                    (measure.value.members l c r w) in
                          Sigma.introduction
                            ((Product.map.first Json.Object) \map (Sigma.witness s))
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
(* [\forall (l : \List[Utf8]),
 *    (\forall (y : Key),
 *      Induced (<)%n0 measure y (_ \coproduct (l \coproduct _)) -> Answer y) ->
 *    Answer (_ \coproduct (l \coproduct _))]
 *)
Definition elements := \fun (l : \List[Utf8])
    (recurse
      : \forall (y : Key),
          Induced (<)%n0 measure y (_ \coproduct (l \coproduct _)) -> Answer y) .
  let s := recurse (l \coproduct _) (measure.elements.value l) in
  match Sigma.witness s as q
    return
      Suffix l q
      -> \Sigma (r : Result (Error \Product \List[Utf8]) (\List[Json] \Product \List[Utf8])), Suffix
        l r
  with
  | Result.Error e =>
      \fun (_ : Suffix l (Result.Error e)) .
        Sigma.introduction (Result.Error e) (suffix.refusal l e)
  | Result.Ok (v \product r) =>
      \fun (h : Suffix l (Result.Ok (v \product r))) .
        let hr := h v r (Identity.reflexivity _) in
        match List.drop.while test.whitespace r as m
          return
            (\forsome (p : \List[Utf8]), r = p ++ m) ->
            \Sigma (r : Result (Error \Product \List[Utf8]) (\List[Json] \Product \List[Utf8])),
              Suffix l r
        with
        | [] =>
            \fun (_ : \forsome (p : \List[Utf8]), r = p ++ []) .
              Sigma.introduction (Result.Error (Error.UnexpectedEnd \product []))
                (suffix.refusal l _)
        | c :: r' =>
            \fun (w : \forsome (p : \List[Utf8]), r = p ++ c :: r') .
              let hc := List.Law.concatenation.suffix.transitivity l r (c :: r') hr w in
              let below := List.Law.concatenation.suffix.transitivity l (c :: r') r' hc
                            (Exists.introduction (c :: []) (Identity.reflexivity _)) in
              match Utf8.test.code.unit c 0x2c%byte with
              | true =>
                  let s' := recurse (_ \coproduct (r' \coproduct _))
                              (measure.elements.elements l c r' hc) in
                  Sigma.introduction
                    ((Product.map.first (\fun (vs : \List[Json]) . v :: vs))
                      \map (Sigma.witness s'))
                    (suffix.mapping (\fun (vs : \List[Json]) . v :: vs) l r' (Sigma.witness s')
                      below (Sigma.evidence s'))
              | false =>
                  match Utf8.test.code.unit c 0x5d%byte with
                  | true =>
                      Sigma.introduction (Result.Ok ((v :: []) \product r'))
                        (suffix.acceptance l (v :: []) r' below)
                  | false =>
                      Sigma.introduction
                        (Result.Error (Error.UnexpectedCharacter \product (c :: r')))
                        (suffix.refusal l _)
                  end
              end
        end (reading.whitespace.consumption r)
  end (Sigma.evidence s).

(* Json.descend.step.members *)
(* [\forall (l : \List[Utf8]),
 *    (\forall (y : Key),
 *      Induced (<)%n0 measure y (_ \coproduct (_ \coproduct l)) -> Answer y) ->
 *    Answer (_ \coproduct (_ \coproduct l))]
 *)
Definition members := \fun (l : \List[Utf8])
    (recurse
      : \forall (y : Key),
          Induced (<)%n0 measure y (_ \coproduct (_ \coproduct l)) -> Answer y) .
  match read.string (List.drop.while test.whitespace l) as q
    return
      Suffix (List.drop.while test.whitespace l) q ->
      \Sigma
        (r : Result (Error \Product \List[Utf8])
          (\List[Utf8.String \Product Json] \Product \List[Utf8])),
        Suffix l r
  with
  | Result.Error e =>
      \fun (_ : Suffix (List.drop.while test.whitespace l) (Result.Error e)) .
        Sigma.introduction (Result.Error e) (suffix.refusal l e)
  | Result.Ok (n \product r) =>
      \fun (h : Suffix (List.drop.while test.whitespace l) (Result.Ok (n \product r))) .
        let hr := List.Law.concatenation.suffix.transitivity l (List.drop.while test.whitespace l) r
                    (reading.whitespace.consumption l) (h n r (Identity.reflexivity _)) in
        match List.drop.while test.whitespace r as m
          return
            (\forsome (p : \List[Utf8]), r = p ++ m) ->
            \Sigma
              (r : Result (Error \Product \List[Utf8])
                (\List[Utf8.String \Product Json] \Product \List[Utf8])),
              Suffix l r
        with
        | [] =>
            \fun (_ : \forsome (p : \List[Utf8]), r = p ++ []) .
              Sigma.introduction (Result.Error (Error.UnexpectedEnd \product []))
                (suffix.refusal l _)
        | c :: r' =>
            \fun (w : \forsome (p : \List[Utf8]), r = p ++ c :: r') .
              let hc := List.Law.concatenation.suffix.transitivity l r (c :: r') hr w in
              match Utf8.test.code.unit c 0x3a%byte with
              | false =>
                  Sigma.introduction
                    (Result.Error (Error.UnexpectedCharacter \product (c :: r')))
                    (suffix.refusal l _)
              | true =>
                  let s := recurse (r' \coproduct _) (measure.members.value l c r' hc) in
                  let below := List.Law.concatenation.suffix.transitivity l (c :: r') r' hc
                                (Exists.introduction (c :: []) (Identity.reflexivity _)) in
                  match Sigma.witness s as q
                    return
                      Suffix r' q ->
                      \Sigma
                        (r : Result (Error \Product \List[Utf8])
                          (\List[Utf8.String \Product Json] \Product \List[Utf8])),
                        Suffix l r
                  with
                  | Result.Error e =>
                      \fun (_ : Suffix r' (Result.Error e)) .
                        Sigma.introduction (Result.Error e) (suffix.refusal l e)
                  | Result.Ok (v \product r'') =>
                      \fun (h' : Suffix r' (Result.Ok (v \product r''))) .
                        let hv := List.Law.concatenation.suffix.transitivity l r' r'' below
                                    (h' v r'' (Identity.reflexivity _)) in
                        match List.drop.while test.whitespace r'' as m
                          return
                            (\forsome (p : \List[Utf8]), r'' = p ++ m) ->
                            \Sigma
                              (r : Result (Error \Product \List[Utf8])
                                (\List[Utf8.String \Product Json] \Product \List[Utf8])),
                              Suffix l r
                        with
                        | [] =>
                            \fun (_ : \forsome (p : \List[Utf8]), r'' = p ++ []) .
                              Sigma.introduction
                                (Result.Error (Error.UnexpectedEnd \product []))
                                (suffix.refusal l _)
                        | d :: r''' =>
                            \fun (w' : \forsome (p : \List[Utf8]), r'' = p ++ d :: r''') .
                              let hd := List.Law.concatenation.suffix.transitivity l r'' (d :: r''')
                                          hv w' in
                              let rest := List.Law.concatenation.suffix.transitivity l (d :: r''')
                                            r''' hd
                                            (Exists.introduction (d :: [])
                                              (Identity.reflexivity _)) in
                              match Utf8.test.code.unit d 0x2c%byte with
                              | true =>
                                  let s' := recurse (_ \coproduct (_ \coproduct r'''))
                                              (measure.members.members l d r''' hd) in
                                  Sigma.introduction
                                    ((Product.map.first
                                        (\fun (ms : \List[Utf8.String \Product Json]) .
                                          (n \product v) :: ms))
                                      \map (Sigma.witness s'))
                                    (suffix.mapping
                                      (\fun (ms : \List[Utf8.String \Product Json]) .
                                        (n \product v) :: ms)
                                      l r''' (Sigma.witness s') rest (Sigma.evidence s'))
                              | false =>
                                  match Utf8.test.code.unit d 0x7d%byte with
                                  | true =>
                                      Sigma.introduction
                                        (Result.Ok (((n \product v) :: []) \product r'''))
                                        (suffix.acceptance l ((n \product v) :: []) r''' rest)
                                  | false =>
                                      Sigma.introduction
                                        (Result.Error
                                          (Error.UnexpectedCharacter \product (d :: r''')))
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
Definition step := \fun (k : Key)
    (recurse : \forall (y : Key), Induced (<)%n0 measure y k -> Answer y) .
  match k as k0
    return (\forall (y : Key), Induced (<)%n0 measure y k0 -> Answer y) -> Answer k0
  with
  | l \coproduct _ =>
      \fun (recurse' : \forall (y : Key), Induced (<)%n0 measure y (l \coproduct _) -> Answer y) .
        descend.step.value l recurse'
  | _ \coproduct (l \coproduct _) =>
      \fun (recurse'
        : \forall (y : Key),
            Induced (<)%n0 measure y (_ \coproduct (l \coproduct _)) -> Answer y) .
        descend.step.elements l recurse'
  | _ \coproduct (_ \coproduct l) =>
      \fun (recurse'
        : \forall (y : Key),
            Induced (<)%n0 measure y (_ \coproduct (_ \coproduct l)) -> Answer y) .
        descend.step.members l recurse'
  end recurse.

(* A value at the front of [l] after its whitespace, and what follows it,
 * read by descent: the answer of [read.value] with no fuel.
 *)
(* Json.descend.value *)
(* [\List[Utf8] -> Result (Error \Product \List[Utf8]) (Json \Product \List[Utf8])] *)
Definition value := \fun (l : \List[Utf8]) .
  Sigma.witness
    (@WF.recursion Key (Induced (<)%n0 measure) Answer
      (WF.induced.preservation (<)%n0 measure Nat0_less_than_well_founded)
      descend.step (l \coproduct _)).

(* Json.descend.elements *)
(* [\List[Utf8] -> Result (Error \Product \List[Utf8]) (\List[Json] \Product \List[Utf8])] *)
Definition elements := \fun (l : \List[Utf8]) .
  Sigma.witness
    (@WF.recursion Key (Induced (<)%n0 measure) Answer
      (WF.induced.preservation (<)%n0 measure Nat0_less_than_well_founded)
      descend.step (_ \coproduct (l \coproduct _))).

(* Json.descend.members *)
(* [\List[Utf8]
 *    -> Result (Error \Product \List[Utf8])
 *         (\List[Utf8.String \Product Json] \Product \List[Utf8])]
 *)
Definition members := \fun (l : \List[Utf8]) .
  Sigma.witness
    (@WF.recursion Key (Induced (<)%n0 measure) Answer
      (WF.induced.preservation (<)%n0 measure Nat0_less_than_well_founded)
      descend.step (_ \coproduct (_ \coproduct l))).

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
(* [Utf8.String -> Result (Error \Product \Nat0.Fast) Json] *)
Definition fast := \fun (s : Utf8.String) .
  let l := Utf8.String.convert.into.list s in
  let position := \fun (r : \List[Utf8]) .
    Nat0.Fast.sub.saturating (\cardinality l) (\cardinality r) in
  match read.value (fuel 1%nat_fast l) l with
  | Result.Error (e \product r) => Result.Error (e \product (position r))
  | Result.Ok (v \product r)    =>
      match List.drop.while test.whitespace r with
      | []      => Result.Ok v
      | c :: r' => Result.Error (Error.TrailingInput \product (position (c :: r')))
      end
  end.

End string. (* Json.convert.from.utf8.string *)

(* The value of the text [s] as RFC 8259 reads one, as
 * [convert.from.utf8.string.fast] reads it, but by descent: no fuel, so no
 * [Error.OutOfFuel].
 *)
(* Json.convert.from.utf8.string *)
(* [Utf8.String -> Result (Error \Product \Nat0.Fast) Json] *)
Definition string := \fun (s : Utf8.String) .
  let l := Utf8.String.convert.into.list s in
  let position := \fun (r : \List[Utf8]) .
    Nat0.Fast.sub.saturating (\cardinality l) (\cardinality r) in
  match descend.value l with
  | Result.Error (e \product r) => Result.Error (e \product (position r))
  | Result.Ok (v \product r)    =>
      match List.drop.while test.whitespace r with
      | []      => Result.Ok v
      | c :: r' => Result.Error (Error.TrailingInput \product (position (c :: r')))
      end
  end.

End utf8. (* Json.convert.from.utf8 *)

End from. (* Json.convert.from *)

End convert. (* Json.convert *)

Module Law2. (* Json.Law *)

Module descent. (* Json.Law.descent *)

(* The descent gives what the readers on fuel give, on every accessibility
 * proof and every fuel of [fuel]: the three at once, each calling the
 * others on a suffix, as [reading.value.invariance] runs.
 *)
Module agreement. (* Json.Law.descent.agreement *)

(* Json.Law.descent.agreement.value *)
Lemma value
  : \forall (c0 : Utf8) (l0 : \List[Utf8]),
      (\forall (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l0 = q ++ s) ->
        (\forall (a : Accessible (Induced (<)%n0 measure) (s \coproduct _)) (f : \Nat.Fast),
          Sigma.witness (Accessible.recursion descend.step (s \coproduct _) a)
          = read.value (fuel f s) s)
        \Conjunction
          (\forall (a : Accessible (Induced (<)%n0 measure) (_ \coproduct (s \coproduct _)))
                        (f : \Nat.Fast),
                        Sigma.witness
                          (Accessible.recursion descend.step (_ \coproduct (s \coproduct _)) a)
                        = read.elements (\increment (fuel f s)) s)
        \Conjunction
          (\forall (a : Accessible (Induced (<)%n0 measure) (_ \coproduct (_ \coproduct s)))
                        (f : \Nat.Fast),
                        Sigma.witness
                          (Accessible.recursion descend.step (_ \coproduct (_ \coproduct s)) a)
                        = read.members (\increment (fuel f s)) s)) ->
      \forall (a : Accessible (Induced (<)%n0 measure) ((c0 :: l0) \coproduct _)) (f : \Nat.Fast),
        Sigma.witness (Accessible.recursion descend.step ((c0 :: l0) \coproduct _) a)
        = read.value (fuel f (c0 :: l0)) (c0 :: l0).
Proof.
  intros c0 l0 IH a f.
  leibniz (Accessible.Law.recursion.computation descend.step ((&c0 :: &l0) \coproduct _) &a) in |- *.
  leibniz (fuel.case.recurrence &f &c0 &l0) in |- *.
  leibniz (reading.value.case.recurrence (\increment (fuel &f &l0)) (&c0 :: &l0)) in |- *.
  unfold descend.step at 1 in |- *.
  unfold descend.step.value in |- *.
  let w := reading.whitespace.consumption (&c0 :: &l0) in |- *.
  let proof w := &w.
  extro &w.
  match (List.drop.while test.whitespace (&c0 :: &l0)) with | | c r end.
  - intro w.
    quod idem est.
  - intro w.
    match (List.Law.concatenation.suffix.descent &c0 &l0 &c &r &w) with | introduction q0 e0 end.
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
        quod idem est.
      * intro w'.
        match (Utf8.test.code.unit &d 0x5d%byte) with | | end.
        -- quod idem est.
        --
          unfold Sigma.witness at 1 in |- *.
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
        --
          intro w'.
          quod idem est.
        --
          intro w'.
          match (Utf8.test.code.unit &d 0x7d%byte) with | | end.
          ++ quod idem est.
          ++
            unfold Sigma.witness at 1 in |- *.
            leibniz
              (&M (Accessible.descend &a (measure.value.members (&c0 :: &l0) &c &r &w))
                (fuel &f &q0))
              in |- *.
            quod idem est.
      * quod idem est.
Qed.

(* Json.Law.descent.agreement.elements *)
Lemma elements
  : \forall (c0 : Utf8) (l0 : \List[Utf8]),
      (\forall (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l0 = q ++ s) ->
        (\forall (a : Accessible (Induced (<)%n0 measure) (s \coproduct _)) (f : \Nat.Fast),
          Sigma.witness (Accessible.recursion descend.step (s \coproduct _) a)
          = read.value (fuel f s) s)
        \Conjunction
          (\forall (a : Accessible (Induced (<)%n0 measure) (_ \coproduct (s \coproduct _)))
                        (f : \Nat.Fast),
                        Sigma.witness
                          (Accessible.recursion descend.step (_ \coproduct (s \coproduct _)) a)
                        = read.elements (\increment (fuel f s)) s)
        \Conjunction
          (\forall (a : Accessible (Induced (<)%n0 measure) (_ \coproduct (_ \coproduct s)))
                        (f : \Nat.Fast),
                        Sigma.witness
                          (Accessible.recursion descend.step (_ \coproduct (_ \coproduct s)) a)
                        = read.members (\increment (fuel f s)) s)) ->
      \forall (a : Accessible (Induced (<)%n0 measure) (_ \coproduct ((c0 :: l0) \coproduct _)))
        (f : \Nat.Fast),
        Sigma.witness (Accessible.recursion descend.step (_ \coproduct ((c0 :: l0) \coproduct _)) a)
        = read.elements (\increment (fuel f (c0 :: l0)))%nat_fast (c0 :: l0).
Proof.
  intros c0 l0 IH a f.
  let proof V := descent.agreement.value &c0 &l0 &IH.
  leibniz
    (Accessible.Law.recursion.computation descend.step (_ \coproduct ((&c0 :: &l0) \coproduct _)) &a)
    in |- *.
  leibniz (reading.elements.case.recurrence (fuel &f (&c0 :: &l0)) (&c0 :: &l0)) in |- *.
  unfold descend.step at 1 in |- *.
  unfold descend.step.elements in |- *.
  leibniz (symm (&V (Accessible.descend &a (measure.elements.value (&c0 :: &l0))) &f)) in |- *.
  match
    (Accessible.recursion descend.step ((&c0 :: &l0) \coproduct _)
      (Accessible.descend &a (measure.elements.value (&c0 :: &l0))))
  with
  | q e
  end.
  match &q with | q' | g end.
  - match &q' with | v r end.
    symm in |- *.
    unfold Sigma.witness at 1 in |- *.
    symm in |- *.
    unfold Sigma.witness at 2 in |- *.
    let w := reading.whitespace.consumption &r in |- *.
    let proof w := &w.
    extro &w.
    match (List.drop.while test.whitespace &r) with | | c r' end.
    + intro w.
      quod idem est.
    + intro w.
      let hr
        := Sigma.evidence
            (@Sigma.introduction _ (Suffix (&c0 :: &l0)) (Result.Ok (&v \product &r)) &e)
            &v &r (Identity.reflexivity (Result.Ok (&v \product &r)))
        in |- *.
      match (Utf8.test.code.unit &c 0x2c%byte) with | | end.
      * let proof hc :=
          List.Law.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &hr &w.
        match (List.Law.concatenation.suffix.descent &c0 &l0 &c &r' &hc) with
        | introduction q0 e0
        end.
        match (&IH &r' (Exists.introduction &q0 &e0)) with | _ EM end.
        match &EM with | E _ end.
        lemma supply
          : fuel &f (&c0 :: &l0)
            = (\increment (fuel (\increment (fuel &f &q0)) &r'))%nat_fast.
        {
          leibniz
            -> (fuel.case.recurrence &f &c0 &l0),
            -> &e0
            in |- *.
          leibniz (fuel.concatenation &f &q0 &r') in |- *.
          leibniz (symm (fuel.successor (fuel &f &q0) &r')) in |- *.
          quod idem est.
        }
        unfold Sigma.witness at 1 in |- *.
        leibniz &supply in |- *.
        leibniz
          (&E
            (Accessible.descend &a
              (measure.elements.elements (&c0 :: &l0) &c &r'
                (List.Law.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &hr &w)))
            (\increment (fuel &f &q0)))
          in |- *.
        quod idem est.
      * match (Utf8.test.code.unit &c 0x5d%byte) with | | end.
        -- quod idem est.
        -- quod idem est.
  - symm in |- *.
    unfold Sigma.witness at 1 in |- *.
    symm in |- *.
    quod idem est.
Qed.

(* Json.Law.descent.agreement.members *)
Lemma members
  : \forall (c0 : Utf8) (l0 : \List[Utf8]),
      (\forall (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l0 = q ++ s) ->
        (\forall (a : Accessible (Induced (<)%n0 measure) (s \coproduct _)) (f : \Nat.Fast),
          Sigma.witness (Accessible.recursion descend.step (s \coproduct _) a)
          = read.value (fuel f s) s)
        \Conjunction
          (\forall (a : Accessible (Induced (<)%n0 measure) (_ \coproduct (s \coproduct _)))
                        (f : \Nat.Fast),
                        Sigma.witness
                          (Accessible.recursion descend.step (_ \coproduct (s \coproduct _)) a)
                        = read.elements (\increment (fuel f s)) s)
        \Conjunction
          (\forall (a : Accessible (Induced (<)%n0 measure) (_ \coproduct (_ \coproduct s)))
                        (f : \Nat.Fast),
                        Sigma.witness
                          (Accessible.recursion descend.step (_ \coproduct (_ \coproduct s)) a)
                        = read.members (\increment (fuel f s)) s)) ->
      \forall
        (a : Accessible (Induced (<)%n0 measure) (_ \coproduct (_ \coproduct (c0 :: l0))))
        (f : \Nat.Fast),
        Sigma.witness
          (Accessible.recursion descend.step (_ \coproduct (_ \coproduct (c0 :: l0))) a)
        = read.members (\increment (fuel f (c0 :: l0)))%nat_fast (c0 :: l0).
Proof.
  intros c0 l0 IH a f.
  leibniz
    (Accessible.Law.recursion.computation descend.step (_ \coproduct (_ \coproduct (&c0 :: &l0))) &a)
    in |- *.
  leibniz (reading.members.case.recurrence (fuel &f (&c0 :: &l0)) (&c0 :: &l0)) in |- *.
  unfold descend.step at 1 in |- *.
  unfold descend.step.members in |- *.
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
      quod idem est.
    + intro w'.
      let hr
        :=
          List.Law.concatenation.suffix.transitivity (&c0 :: &l0)
            (List.drop.while test.whitespace (&c0 :: &l0)) &r
            (reading.whitespace.consumption (&c0 :: &l0))
            (&w &n &r (Identity.reflexivity (Result.Ok (&n \product &r))))
        in |- *.
      let hc := List.Law.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &hr &w'
        in |- *.
      match (Utf8.test.code.unit &c 0x3a%byte) with | | end.
      * match (List.Law.concatenation.suffix.descent &c0 &l0 &c &r' &hc) with
        | introduction q0 e0
        end.
        match (&IH &r' (Exists.introduction &q0 &e0)) with | V _ end.
        lemma supply
          : fuel &f (&c0 :: &l0)
            = fuel (\increment (\increment (fuel &f &q0))) &r'.
        {
          leibniz
            -> (fuel.case.recurrence &f &c0 &l0),
            -> &e0
            in |- *.
          euclid \increment (\increment (fuel &f (&q0 ++ &r')))
            = \increment (\increment (fuel (fuel &f &q0) &r'))
              per fuel.concatenation &f &q0 &r'
            = \increment (fuel (\increment (fuel &f &q0)) &r')
              per symm (fuel.successor (fuel &f &q0) &r')
            = fuel (\increment (\increment (fuel &f &q0))) &r'
              per symm (fuel.successor (\increment (fuel &f &q0)) &r').
        }
        leibniz &supply in |- *.
        leibniz (symm (&V (Accessible.descend &a (measure.members.value (&c0 :: &l0) &c &r' &hc))
              (\increment (\increment (fuel &f &q0))))) in |- *.
        match
          (Accessible.recursion descend.step (&r' \coproduct _)
            (Accessible.descend &a (measure.members.value (&c0 :: &l0) &c &r' &hc)))
        with
        | s e
        end.
        match &s with | s' | g end.
        --
          match &s' with | v r'' end.
          symm in |- *.
          unfold Sigma.witness at 1 in |- *.
          symm in |- *.
          unfold Sigma.witness at 2 in |- *.
          let w2 := reading.whitespace.consumption &r'' in |- *.
          let proof w2 := &w2.
          extro &w2.
          match (List.drop.while test.whitespace &r'') with | | d r''' end.
          ++
            intro w2.
            quod idem est.
          ++
            intro w2.
            let below
              := List.Law.concatenation.suffix.transitivity (&c0 :: &l0) (&c :: &r') &r' &hc
                  (Exists.introduction (&c :: []) (Identity.reflexivity (&c :: &r')))
              in |- *.
            let hv
              := List.Law.concatenation.suffix.transitivity (&c0 :: &l0) &r' &r'' &below
                  (Sigma.evidence
                    (@Sigma.introduction _ (Suffix &r') (Result.Ok (&v \product &r'')) &e)
                    &v &r'' (Identity.reflexivity (Result.Ok (&v \product &r''))))
              in |- *.
            let hd
              := List.Law.concatenation.suffix.transitivity (&c0 :: &l0) &r'' (&d :: &r''') &hv &w2
              in |- *.
            match (Utf8.test.code.unit &d 0x2c%byte) with | | end.
            **
              match (List.Law.concatenation.suffix.descent &c0 &l0 &d &r''' &hd) with
              | introduction q1 e1
              end.
              match (&IH &r''' (Exists.introduction &q1 &e1)) with | _ EM end.
              match &EM with | _ M end.
              let proof hp
                := List.Law.concatenation.suffix.transitivity &r' &r'' (&d :: &r''')
                    (&e &v &r'' (Identity.reflexivity _)) &w2.
              match &hp with | introduction p3 e3 end.
              lemma supply'
                : fuel (\increment (\increment (fuel &f &q0))) &r'
                  = (\increment
                      (fuel
                        (\increment
                          (fuel (\increment (\increment (fuel &f &q0))) &p3))%nat_fast
                        &r'''))%nat_fast.
              {
                leibniz &e3 in |- *.
                leibniz
                  (fuel.concatenation (\increment (\increment (fuel &f &q0))) &p3
                    (&d :: &r'''))
                  in |- *.
                leibniz
                  (fuel.case.recurrence
                    (fuel (\increment (\increment (fuel &f &q0))) &p3) &d &r''')
                  in |- *.
                leibniz (symm (fuel.successor
                      (fuel (\increment (\increment (fuel &f &q0))) &p3) &r''')) in |- *.
                quod idem est.
              }
              unfold Sigma.witness at 1 in |- *.
              leibniz &supply' in |- *.
              leibniz
                (&M (Accessible.descend &a (measure.members.members (&c0 :: &l0) &d &r''' &hd))
                  (\increment
                    (fuel (\increment (\increment (fuel &f &q0))) &p3))%nat_fast)
                in |- *.
              quod idem est.
            **
              match (Utf8.test.code.unit &d 0x7d%byte) with | | end.
              --- quod idem est.
              --- quod idem est.
        --
          symm in |- *.
          unfold Sigma.witness at 1 in |- *.
          symm in |- *.
          quod idem est.
      * quod idem est.
  - intro w.
    quod idem est.
Qed.

End agreement. (* Json.Law.descent.agreement *)

(* Json.Law.descent.agreement *)
Lemma agreement
  : \forall (l : \List[Utf8]) (s : \List[Utf8]), (\forsome (q : \List[Utf8]), l = q ++ s) ->
      (\forall (a : Accessible (Induced (<)%n0 measure) (s \coproduct _)) (f : \Nat.Fast),
        Sigma.witness (Accessible.recursion descend.step (s \coproduct _) a)
        = read.value (fuel f s) s)
      \Conjunction
        (\forall (a : Accessible (Induced (<)%n0 measure) (_ \coproduct (s \coproduct _)))
                      (f : \Nat.Fast),
                      Sigma.witness
                        (Accessible.recursion descend.step (_ \coproduct (s \coproduct _)) a)
                      = read.elements (\increment (fuel f s)) s)
      \Conjunction
        (\forall (a : Accessible (Induced (<)%n0 measure) (_ \coproduct (_ \coproduct s)))
                      (f : \Nat.Fast),
                      Sigma.witness
                        (Accessible.recursion descend.step (_ \coproduct (_ \coproduct s)) a)
                      = read.members (\increment (fuel f s)) s).
Proof.
  intro l.
  match &l with | | c0 l0 by IH end per List.induction.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + leibniz (List.Law.concatenation.left.identity &s) in &e.
      leibniz (symm &e) in |- *.
      divide et impera.
      * intros a f.
        leibniz (Accessible.Law.recursion.computation descend.step ([] \coproduct _) &a) in |- *.
        match (fuel.decomposition (fuel &f []) read.exhausted) with | introduction R d end.
        apply \delta-reduction read.value to |- *.
        apply \beta-reduction to |- *.
        leibniz &d in |- *.
        quod idem est.
      * divide et impera.
        --
          intros a f.
          leibniz
            (Accessible.Law.recursion.computation descend.step (_ \coproduct ([] \coproduct _)) &a)
            in |- *.
          apply \delta-reduction descend.step to |- * at 1.
          apply \beta-reduction to |- *.
          apply \iota-reduction to |- *.
          apply \beta-reduction to |- *.
          apply \delta-reduction descend.step.elements to |- *.
          apply \beta-reduction to |- *.
          apply \zeta-reduction to |- *.
          leibniz
            (Accessible.Law.recursion.computation descend.step ([] \coproduct _)
              (Accessible.descend &a (measure.elements.value [])))
            in |- *.
          leibniz (reading.elements.case.recurrence (fuel &f []) []) in |- *.
          match (fuel.decomposition (fuel &f []) read.exhausted) with | introduction R d end.
          apply \delta-reduction read.value to |- *.
          apply \beta-reduction to |- *.
          leibniz &d in |- *.
          quod idem est.
        --
          intros a f.
          leibniz
            (Accessible.Law.recursion.computation descend.step (_ \coproduct (_ \coproduct [])) &a)
            in |- *.
          leibniz (reading.members.case.recurrence (fuel &f []) []) in |- *.
          quod idem est.
    + leibniz (List.Law.concatenation.case.recurrence &x &q' &s) in &e.
      ex &e quodlibet.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + leibniz (List.Law.concatenation.left.identity &s) in &e.
      leibniz (symm &e) in |- *.
      divide et impera.
      * ipso (descent.agreement.value &c0 &l0 &IH).
      * divide et impera.
        -- ipso (descent.agreement.elements &c0 &l0 &IH).
        -- ipso (descent.agreement.members &c0 &l0 &IH).
    + leibniz (List.Law.concatenation.case.recurrence &x &q' &s) in &e.
      match (List.Law.cons.injectivity &e) with | _ e' end.
      ipso (&IH &s (Exists.introduction &q' &e')).
Qed.

End descent. (* Json.Law.descent *)

Module conversion. (* Json.Law.conversion *)

Module utf8. (* Json.Law.conversion.utf8 *)

Module string. (* Json.Law.conversion.utf8.string *)

Module fast. (* Json.Law.conversion.utf8.string.fast *)

(* Json.Law.conversion.utf8.string.fast.section *)
Theorem section : \forall (v : Json),
  convert.from.utf8.string.fast (convert.into.utf8.string v) = Result.Ok v.
Proof.
  intro v.
  lemma unfolded
    : convert.from.utf8.string.fast (convert.into.utf8.string &v)
      = match
          read.value (fuel 1%nat_fast (Utf8.String.convert.into.list (convert.into.utf8.string &v)))
            (Utf8.String.convert.into.list (convert.into.utf8.string &v))
        with
        | Result.Error (e \product r) =>
            Result.Error
              (e \product
                (Nat0.Fast.sub.saturating
                  (\cardinality (Utf8.String.convert.into.list (convert.into.utf8.string &v)))
                  (\cardinality r)))
        | Result.Ok (w \product r) =>
            match List.drop.while test.whitespace r with
            | []      => Result.Ok w
            | c :: r' =>
                Result.Error
                  (Error.TrailingInput \product
                    (Nat0.Fast.sub.saturating
                      (\cardinality (Utf8.String.convert.into.list (convert.into.utf8.string &v)))
                      (\cardinality (c :: r'))))
            end
        end.
  { quod idem est. }
  leibniz &unfolded in |- *.
  leibniz
    (symm
      (List.Law.concatenation.right.identity
        (Utf8.String.convert.into.list (convert.into.utf8.string &v))))
    in |- *.
  leibniz
    (reading.value.inversion &v 1%nat_fast [] (Identity.reflexivity _) (Identity.reflexivity _)
      (Identity.reflexivity _))
    in |- *.
  quod idem est.
Qed.

(* The fuel [convert.from.utf8.string.fast] reads on is always enough: no text is
 * refused for want of it.
 *)
(* Json.Law.conversion.utf8.string.fast.inexhaustibility *)
Theorem inexhaustibility
  : \forall (s : Utf8.String) (n : \Nat0.Fast),
      \neg (convert.from.utf8.string.fast s = Result.Error (Error.OutOfFuel \product n)).
Proof.
  intros s n e.
  lemma unfolded
    : convert.from.utf8.string.fast &s
      = match
          read.value (fuel 1%nat_fast (Utf8.String.convert.into.list &s))
            (Utf8.String.convert.into.list &s)
        with
        | Result.Error (e \product r) =>
            Result.Error
              (e \product
                (Nat0.Fast.sub.saturating
                  (\cardinality (Utf8.String.convert.into.list &s)) (\cardinality r)))
        | Result.Ok (w \product r) =>
            match List.drop.while test.whitespace r with
            | []      => Result.Ok w
            | c :: r' =>
                Result.Error
                  (Error.TrailingInput \product
                    (Nat0.Fast.sub.saturating
                      (\cardinality (Utf8.String.convert.into.list &s))
                      (\cardinality (c :: r'))))
            end
        end.
  { quod idem est. }
  leibniz &unfolded in &e.
  match
    (reading.value.inexhaustibility (Utf8.String.convert.into.list &s)
      (Utf8.String.convert.into.list &s)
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

End fast. (* Json.Law.conversion.utf8.string.fast *)

(* The descent and the fuel read every text alike. *)
(* Json.Law.conversion.utf8.string.agreement *)
Theorem agreement : \forall (s : Utf8.String),
  convert.from.utf8.string s = convert.from.utf8.string.fast s.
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
          ((Utf8.String.convert.into.list &s) \coproduct _))
        1%nat_fast).
  }
  unfold convert.from.utf8.string, convert.from.utf8.string.fast in |- *.
  leibniz &value in |- *.
  quod idem est.
Qed.

(* Json.Law.conversion.utf8.string.section *)
Theorem section : \forall (v : Json),
  convert.from.utf8.string (convert.into.utf8.string v) = Result.Ok v.
Proof.
  intro v.
  ipso
    (trans (conversion.utf8.string.agreement (convert.into.utf8.string &v)),
      (conversion.utf8.string.fast.section &v)).
Qed.

(* The descent runs on no fuel, so no text is refused for want of it. *)
(* Json.Law.conversion.utf8.string.inexhaustibility *)
Theorem inexhaustibility
  : \forall (s : Utf8.String) (n : \Nat0.Fast),
      \neg (convert.from.utf8.string s = Result.Error (Error.OutOfFuel \product n)).
Proof.
  intros s n e.
  leibniz (conversion.utf8.string.agreement &s) in &e.
  ipso (conversion.utf8.string.fast.inexhaustibility &s &n &e).
Qed.

End string. (* Json.Law.conversion.utf8.string *)

End utf8. (* Json.Law.conversion.utf8 *)

End conversion. (* Json.Law.conversion *)

End Law2. (* Json.Law *)
Import Law2.

Module Law := Law1 <+ Law2. (* Json.Law *)

#[export]
Instance Json_comparable
  : Comparable T :=
  {| Setoid.Decidable.equal_to := equal_to
   ; Setoid.Decidable.reflection := Json.Law.equality.reflection |}.

#[export]
Instance Json_hash
  : Hash T :=
  {| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) . hash.absorb |}.

End Json. (* Json *)

#[export]
Abbreviation Json := Json.T.

#[export]
Existing Instance Json.Json_comparable.
#[export]
Existing Instance Json.Json_hash.
