(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.Bit.
From Principia Require Import Coding.Machine.Byte.
From Principia Require Import Coding.Machine.Endian.
From Principia Require Import Coding.Machine.Word.
From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Base.Comparison.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Literal.Literal.
From Principia Require Import Types.Number.Nat.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Comparable.

Local Unset Elimination Schemes.

Module Word. (* Word *)

Module W128. (* Word.W128 *)

(* A hundred and twenty-eight bits as sixteen bytes, the most significant
 * first. A quad word has no byte order of its own; an order comes in only
 * where it is laid out as bytes, by [convert.into.bytes].
 *)
(* Word.W128.T *)
Inductive T : Type :=
  | introduction
      : Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte ->
        Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> T.

Abbreviation W128 := T.

Module byte. (* Word.W128.byte *)

(* The most significant byte; [byte.fourteen] to [byte.zero] follow down in
 * significance.
 *)
(* Word.W128.byte.fifteen *)
(* [W128 -> Byte] *)
Definition fifteen := fun (x : W128) .
  match x with
  | Word.W128.introduction b15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b15
  end.

(* Word.W128.byte.fourteen *)
(* [W128 -> Byte] *)
Definition fourteen := fun (x : W128) .
  match x with
  | Word.W128.introduction _ b14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b14
  end.

(* Word.W128.byte.thirteen *)
(* [W128 -> Byte] *)
Definition thirteen := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ b13 _ _ _ _ _ _ _ _ _ _ _ _ _ => b13
  end.

(* Word.W128.byte.twelve *)
(* [W128 -> Byte] *)
Definition twelve := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ b12 _ _ _ _ _ _ _ _ _ _ _ _ => b12
  end.

(* Word.W128.byte.eleven *)
(* [W128 -> Byte] *)
Definition eleven := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ b11 _ _ _ _ _ _ _ _ _ _ _ => b11
  end.

(* Word.W128.byte.ten *)
(* [W128 -> Byte] *)
Definition ten := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ b10 _ _ _ _ _ _ _ _ _ _ => b10
  end.

(* Word.W128.byte.nine *)
(* [W128 -> Byte] *)
Definition nine := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ b9 _ _ _ _ _ _ _ _ _ => b9
  end.

(* Word.W128.byte.eight *)
(* [W128 -> Byte] *)
Definition eight := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ b8 _ _ _ _ _ _ _ _ => b8
  end.

(* Word.W128.byte.seven *)
(* [W128 -> Byte] *)
Definition seven := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ b7 _ _ _ _ _ _ _ => b7
  end.

(* Word.W128.byte.six *)
(* [W128 -> Byte] *)
Definition six := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ b6 _ _ _ _ _ _ => b6
  end.

(* Word.W128.byte.five *)
(* [W128 -> Byte] *)
Definition five := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ b5 _ _ _ _ _ => b5
  end.

(* Word.W128.byte.four *)
(* [W128 -> Byte] *)
Definition four := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ b4 _ _ _ _ => b4
  end.

(* Word.W128.byte.three *)
(* [W128 -> Byte] *)
Definition three := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ _ b3 _ _ _ => b3
  end.

(* Word.W128.byte.two *)
(* [W128 -> Byte] *)
Definition two := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ _ _ b2 _ _ => b2
  end.

(* Word.W128.byte.one *)
(* [W128 -> Byte] *)
Definition one := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ _ _ _ b1 _ => b1
  end.

(* Word.W128.byte.zero *)
(* [W128 -> Byte] *)
Definition zero := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b0 => b0
  end.

End byte. (* Word.W128.byte *)

Module bit. (* Word.W128.bit *)

(* The most significant bit. *)
(* Word.W128.bit.highest *)
(* [W128 -> Bit] *)
Definition highest := fun (x : W128) .
  match x with
  | Word.W128.introduction x15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Byte.bit.highest x15
  end.

End bit. (* Word.W128.bit *)

(* Word.W128.Zero *)
(* [W128] *)
Definition Zero :=
  Word.W128.introduction
    Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero
    Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero.

(* The number of values, 2^128: [10] is two and [10000000] is 128, in binary
 * digits.
 *)
(* Word.W128.modulus *)
(* [Nat.Fast] *)
Definition modulus := (10 ^ 10000000)%nat_fast.

(* Word.W128.flip *)
(* [W128 -> W128] *)
Definition flip := fun (x : W128) .
  Word.W128.introduction
    (Byte.flip (byte.fifteen x)) (Byte.flip (byte.fourteen x)) (Byte.flip (byte.thirteen x)) (Byte.flip (byte.twelve x))
    (Byte.flip (byte.eleven x)) (Byte.flip (byte.ten x)) (Byte.flip (byte.nine x)) (Byte.flip (byte.eight x))
    (Byte.flip (byte.seven x)) (Byte.flip (byte.six x)) (Byte.flip (byte.five x)) (Byte.flip (byte.four x))
    (Byte.flip (byte.three x)) (Byte.flip (byte.two x)) (Byte.flip (byte.one x)) (Byte.flip (byte.zero x)).

Notation "~. x" := (flip x) (only parsing)
  : principia_w128_scope.

(* Byte by byte. *)
(* Word.W128.and *)
(* [W128 -> W128 -> W128] *)
Definition and := fun (x : W128) (y : W128) .
  Word.W128.introduction
    (Byte.and (byte.fifteen x) (byte.fifteen y)) (Byte.and (byte.fourteen x) (byte.fourteen y))
    (Byte.and (byte.thirteen x) (byte.thirteen y)) (Byte.and (byte.twelve x) (byte.twelve y))
    (Byte.and (byte.eleven x) (byte.eleven y)) (Byte.and (byte.ten x) (byte.ten y))
    (Byte.and (byte.nine x) (byte.nine y)) (Byte.and (byte.eight x) (byte.eight y))
    (Byte.and (byte.seven x) (byte.seven y)) (Byte.and (byte.six x) (byte.six y))
    (Byte.and (byte.five x) (byte.five y)) (Byte.and (byte.four x) (byte.four y))
    (Byte.and (byte.three x) (byte.three y)) (Byte.and (byte.two x) (byte.two y))
    (Byte.and (byte.one x) (byte.one y)) (Byte.and (byte.zero x) (byte.zero y)).

Notation "x &. y" := (and x y) (only parsing)
  : principia_w128_scope.

(* Word.W128.or *)
(* [W128 -> W128 -> W128] *)
Definition or := fun (x : W128) (y : W128) .
  Word.W128.introduction
    (Byte.or (byte.fifteen x) (byte.fifteen y)) (Byte.or (byte.fourteen x) (byte.fourteen y))
    (Byte.or (byte.thirteen x) (byte.thirteen y)) (Byte.or (byte.twelve x) (byte.twelve y))
    (Byte.or (byte.eleven x) (byte.eleven y)) (Byte.or (byte.ten x) (byte.ten y))
    (Byte.or (byte.nine x) (byte.nine y)) (Byte.or (byte.eight x) (byte.eight y))
    (Byte.or (byte.seven x) (byte.seven y)) (Byte.or (byte.six x) (byte.six y))
    (Byte.or (byte.five x) (byte.five y)) (Byte.or (byte.four x) (byte.four y))
    (Byte.or (byte.three x) (byte.three y)) (Byte.or (byte.two x) (byte.two y))
    (Byte.or (byte.one x) (byte.one y)) (Byte.or (byte.zero x) (byte.zero y)).

Notation "x |. y" := (or x y) (only parsing)
  : principia_w128_scope.

(* Word.W128.xor *)
(* [W128 -> W128 -> W128] *)
Definition xor := fun (x : W128) (y : W128) .
  Word.W128.introduction
    (Byte.xor (byte.fifteen x) (byte.fifteen y)) (Byte.xor (byte.fourteen x) (byte.fourteen y))
    (Byte.xor (byte.thirteen x) (byte.thirteen y)) (Byte.xor (byte.twelve x) (byte.twelve y))
    (Byte.xor (byte.eleven x) (byte.eleven y)) (Byte.xor (byte.ten x) (byte.ten y))
    (Byte.xor (byte.nine x) (byte.nine y)) (Byte.xor (byte.eight x) (byte.eight y))
    (Byte.xor (byte.seven x) (byte.seven y)) (Byte.xor (byte.six x) (byte.six y))
    (Byte.xor (byte.five x) (byte.five y)) (Byte.xor (byte.four x) (byte.four y))
    (Byte.xor (byte.three x) (byte.three y)) (Byte.xor (byte.two x) (byte.two y))
    (Byte.xor (byte.one x) (byte.one y)) (Byte.xor (byte.zero x) (byte.zero y)).

Notation "x ^. y" := (xor x y) (only parsing)
  : principia_w128_scope.

Module rotate. (* Word.W128.rotate *)

Module left. (* Word.W128.rotate.left *)

Module nat. (* Word.W128.rotate.left.nat *)

(* [k] places toward the most significant end, each bit leaving there coming
 * back at the other, read off the bits of [k]: [k :: 0] rotates by [k]
 * twice, [k :: 1] twice and then one place. The bit leaving each byte at its
 * top enters the next byte up at its bottom. One place takes its argument
 * apart once, by one pattern: through [byte.fifteen] to [byte.zero] it would
 * do so sixteen times, and [simpl] would copy the previous step into each.
 *)
(* Word.W128.rotate.left.nat.fast *)
(* [W128 -> Nat.Fast -> W128] *)
Fixpoint fast (x : W128) (k : Nat.Fast) : W128 :=
  let place := fun (y : W128) .
    match y with
    | Word.W128.introduction
        (Byte.introduction x127 x126 x125 x124 x123 x122 x121 x120)
        (Byte.introduction x119 x118 x117 x116 x115 x114 x113 x112)
        (Byte.introduction x111 x110 x109 x108 x107 x106 x105 x104)
        (Byte.introduction x103 x102 x101 x100 x99 x98 x97 x96)
        (Byte.introduction x95 x94 x93 x92 x91 x90 x89 x88)
        (Byte.introduction x87 x86 x85 x84 x83 x82 x81 x80)
        (Byte.introduction x79 x78 x77 x76 x75 x74 x73 x72)
        (Byte.introduction x71 x70 x69 x68 x67 x66 x65 x64)
        (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
        (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
        (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
        (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
        (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
        (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
        Word.W128.introduction
          (Byte.introduction x126 x125 x124 x123 x122 x121 x120 x119)
          (Byte.introduction x118 x117 x116 x115 x114 x113 x112 x111)
          (Byte.introduction x110 x109 x108 x107 x106 x105 x104 x103)
          (Byte.introduction x102 x101 x100 x99 x98 x97 x96 x95)
          (Byte.introduction x94 x93 x92 x91 x90 x89 x88 x87)
          (Byte.introduction x86 x85 x84 x83 x82 x81 x80 x79)
          (Byte.introduction x78 x77 x76 x75 x74 x73 x72 x71)
          (Byte.introduction x70 x69 x68 x67 x66 x65 x64 x63)
          (Byte.introduction x62 x61 x60 x59 x58 x57 x56 x55)
          (Byte.introduction x54 x53 x52 x51 x50 x49 x48 x47)
          (Byte.introduction x46 x45 x44 x43 x42 x41 x40 x39)
          (Byte.introduction x38 x37 x36 x35 x34 x33 x32 x31)
          (Byte.introduction x30 x29 x28 x27 x26 x25 x24 x23)
          (Byte.introduction x22 x21 x20 x19 x18 x17 x16 x15)
          (Byte.introduction x14 x13 x12 x11 x10 x9 x8 x7)
          (Byte.introduction x6 x5 x4 x3 x2 x1 x0 x127)
    end in
  match k with
  | Nat.Fast.Unity         => place x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => place (fast (fast x k') k')
  end.

End nat. (* Word.W128.rotate.left.nat *)

End left. (* Word.W128.rotate.left *)

Module right. (* Word.W128.rotate.right *)

Module nat. (* Word.W128.rotate.right.nat *)

(* [k] places toward the least significant end, each bit leaving there
 * coming back at the other; [k :: 1] takes its one place first, the reverse
 * of [rotate.left.nat.fast], so that each undoes the other.
 *)
(* Word.W128.rotate.right.nat.fast *)
(* [W128 -> Nat.Fast -> W128] *)
Fixpoint fast (x : W128) (k : Nat.Fast) : W128 :=
  let place := fun (y : W128) .
    match y with
    | Word.W128.introduction
        (Byte.introduction y127 y126 y125 y124 y123 y122 y121 y120)
        (Byte.introduction y119 y118 y117 y116 y115 y114 y113 y112)
        (Byte.introduction y111 y110 y109 y108 y107 y106 y105 y104)
        (Byte.introduction y103 y102 y101 y100 y99 y98 y97 y96)
        (Byte.introduction y95 y94 y93 y92 y91 y90 y89 y88)
        (Byte.introduction y87 y86 y85 y84 y83 y82 y81 y80)
        (Byte.introduction y79 y78 y77 y76 y75 y74 y73 y72)
        (Byte.introduction y71 y70 y69 y68 y67 y66 y65 y64)
        (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
        (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
        (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
        (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
        (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
        (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
        (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
        (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
        Word.W128.introduction
          (Byte.introduction y0 y127 y126 y125 y124 y123 y122 y121)
          (Byte.introduction y120 y119 y118 y117 y116 y115 y114 y113)
          (Byte.introduction y112 y111 y110 y109 y108 y107 y106 y105)
          (Byte.introduction y104 y103 y102 y101 y100 y99 y98 y97)
          (Byte.introduction y96 y95 y94 y93 y92 y91 y90 y89)
          (Byte.introduction y88 y87 y86 y85 y84 y83 y82 y81)
          (Byte.introduction y80 y79 y78 y77 y76 y75 y74 y73)
          (Byte.introduction y72 y71 y70 y69 y68 y67 y66 y65)
          (Byte.introduction y64 y63 y62 y61 y60 y59 y58 y57)
          (Byte.introduction y56 y55 y54 y53 y52 y51 y50 y49)
          (Byte.introduction y48 y47 y46 y45 y44 y43 y42 y41)
          (Byte.introduction y40 y39 y38 y37 y36 y35 y34 y33)
          (Byte.introduction y32 y31 y30 y29 y28 y27 y26 y25)
          (Byte.introduction y24 y23 y22 y21 y20 y19 y18 y17)
          (Byte.introduction y16 y15 y14 y13 y12 y11 y10 y9)
          (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
    end in
  match k with
  | Nat.Fast.Unity         => place x
  | Nat.Fast.AppendZero k' => fast (fast x k') k'
  | Nat.Fast.AppendOne k'  => fast (fast (place x) k') k'
  end.

End nat. (* Word.W128.rotate.right.nat *)

End right. (* Word.W128.rotate.right *)

(* A rotation by a hundred and twenty-eight places gives the word back, so
 * [k] is taken modulo a hundred and twenty-eight, [10000000] in binary
 * digits, first.
 *)
(* Word.W128.rotate.left *)
(* [W128 -> Nat0.Fast -> W128] *)
Definition left := fun (x : W128) (k : Nat0.Fast) .
  match (k %. 10000000%nat_fast)%nat0_fast with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n => left.nat.fast x n
  end.

(* As [rotate.left], [k] taken modulo a hundred and twenty-eight first. *)
(* Word.W128.rotate.right *)
(* [W128 -> Nat0.Fast -> W128] *)
Definition right := fun (x : W128) (k : Nat0.Fast) .
  match (k %. 10000000%nat_fast)%nat0_fast with
  | Nat0.Fast.Zero       => x
  | Nat0.Fast.Positive n => right.nat.fast x n
  end.

End rotate. (* Word.W128.rotate *)

(* One place toward the most significant end, a [0] coming in at the other. *)
(* Word.W128.double *)
(* [W128 -> W128] *)
Definition double := fun (x : W128) .
  match x with
  | Word.W128.introduction
      (Byte.introduction x127 x126 x125 x124 x123 x122 x121 x120)
      (Byte.introduction x119 x118 x117 x116 x115 x114 x113 x112)
      (Byte.introduction x111 x110 x109 x108 x107 x106 x105 x104)
      (Byte.introduction x103 x102 x101 x100 x99 x98 x97 x96)
      (Byte.introduction x95 x94 x93 x92 x91 x90 x89 x88)
      (Byte.introduction x87 x86 x85 x84 x83 x82 x81 x80)
      (Byte.introduction x79 x78 x77 x76 x75 x74 x73 x72)
      (Byte.introduction x71 x70 x69 x68 x67 x66 x65 x64)
      (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      Word.W128.introduction
        (Byte.introduction x126 x125 x124 x123 x122 x121 x120 x119)
        (Byte.introduction x118 x117 x116 x115 x114 x113 x112 x111)
        (Byte.introduction x110 x109 x108 x107 x106 x105 x104 x103)
        (Byte.introduction x102 x101 x100 x99 x98 x97 x96 x95)
        (Byte.introduction x94 x93 x92 x91 x90 x89 x88 x87)
        (Byte.introduction x86 x85 x84 x83 x82 x81 x80 x79)
        (Byte.introduction x78 x77 x76 x75 x74 x73 x72 x71)
        (Byte.introduction x70 x69 x68 x67 x66 x65 x64 x63)
        (Byte.introduction x62 x61 x60 x59 x58 x57 x56 x55)
        (Byte.introduction x54 x53 x52 x51 x50 x49 x48 x47)
        (Byte.introduction x46 x45 x44 x43 x42 x41 x40 x39)
        (Byte.introduction x38 x37 x36 x35 x34 x33 x32 x31)
        (Byte.introduction x30 x29 x28 x27 x26 x25 x24 x23)
        (Byte.introduction x22 x21 x20 x19 x18 x17 x16 x15)
        (Byte.introduction x14 x13 x12 x11 x10 x9 x8 x7)
        (Byte.introduction x6 x5 x4 x3 x2 x1 x0 0)
  end.

(* One place toward the least significant end, a [0] coming in at the other. *)
(* Word.W128.halve *)
(* [W128 -> W128] *)
Definition halve := fun (x : W128) .
  match x with
  | Word.W128.introduction
      (Byte.introduction x127 x126 x125 x124 x123 x122 x121 x120)
      (Byte.introduction x119 x118 x117 x116 x115 x114 x113 x112)
      (Byte.introduction x111 x110 x109 x108 x107 x106 x105 x104)
      (Byte.introduction x103 x102 x101 x100 x99 x98 x97 x96)
      (Byte.introduction x95 x94 x93 x92 x91 x90 x89 x88)
      (Byte.introduction x87 x86 x85 x84 x83 x82 x81 x80)
      (Byte.introduction x79 x78 x77 x76 x75 x74 x73 x72)
      (Byte.introduction x71 x70 x69 x68 x67 x66 x65 x64)
      (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      Word.W128.introduction
        (Byte.introduction 0 x127 x126 x125 x124 x123 x122 x121)
        (Byte.introduction x120 x119 x118 x117 x116 x115 x114 x113)
        (Byte.introduction x112 x111 x110 x109 x108 x107 x106 x105)
        (Byte.introduction x104 x103 x102 x101 x100 x99 x98 x97)
        (Byte.introduction x96 x95 x94 x93 x92 x91 x90 x89)
        (Byte.introduction x88 x87 x86 x85 x84 x83 x82 x81)
        (Byte.introduction x80 x79 x78 x77 x76 x75 x74 x73)
        (Byte.introduction x72 x71 x70 x69 x68 x67 x66 x65)
        (Byte.introduction x64 x63 x62 x61 x60 x59 x58 x57)
        (Byte.introduction x56 x55 x54 x53 x52 x51 x50 x49)
        (Byte.introduction x48 x47 x46 x45 x44 x43 x42 x41)
        (Byte.introduction x40 x39 x38 x37 x36 x35 x34 x33)
        (Byte.introduction x32 x31 x30 x29 x28 x27 x26 x25)
        (Byte.introduction x24 x23 x22 x21 x20 x19 x18 x17)
        (Byte.introduction x16 x15 x14 x13 x12 x11 x10 x9)
        (Byte.introduction x8 x7 x6 x5 x4 x3 x2 x1)
  end.

Module halve. (* Word.W128.halve *)

(* One place toward the least significant end, the most significant bit kept
 * where it is.
 *)
(* Word.W128.halve.signed *)
(* [W128 -> W128] *)
Definition signed := fun (x : W128) .
  match x with
  | Word.W128.introduction
      (Byte.introduction x127 x126 x125 x124 x123 x122 x121 x120)
      (Byte.introduction x119 x118 x117 x116 x115 x114 x113 x112)
      (Byte.introduction x111 x110 x109 x108 x107 x106 x105 x104)
      (Byte.introduction x103 x102 x101 x100 x99 x98 x97 x96)
      (Byte.introduction x95 x94 x93 x92 x91 x90 x89 x88)
      (Byte.introduction x87 x86 x85 x84 x83 x82 x81 x80)
      (Byte.introduction x79 x78 x77 x76 x75 x74 x73 x72)
      (Byte.introduction x71 x70 x69 x68 x67 x66 x65 x64)
      (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      Word.W128.introduction
        (Byte.introduction x127 x127 x126 x125 x124 x123 x122 x121)
        (Byte.introduction x120 x119 x118 x117 x116 x115 x114 x113)
        (Byte.introduction x112 x111 x110 x109 x108 x107 x106 x105)
        (Byte.introduction x104 x103 x102 x101 x100 x99 x98 x97)
        (Byte.introduction x96 x95 x94 x93 x92 x91 x90 x89)
        (Byte.introduction x88 x87 x86 x85 x84 x83 x82 x81)
        (Byte.introduction x80 x79 x78 x77 x76 x75 x74 x73)
        (Byte.introduction x72 x71 x70 x69 x68 x67 x66 x65)
        (Byte.introduction x64 x63 x62 x61 x60 x59 x58 x57)
        (Byte.introduction x56 x55 x54 x53 x52 x51 x50 x49)
        (Byte.introduction x48 x47 x46 x45 x44 x43 x42 x41)
        (Byte.introduction x40 x39 x38 x37 x36 x35 x34 x33)
        (Byte.introduction x32 x31 x30 x29 x28 x27 x26 x25)
        (Byte.introduction x24 x23 x22 x21 x20 x19 x18 x17)
        (Byte.introduction x16 x15 x14 x13 x12 x11 x10 x9)
        (Byte.introduction x8 x7 x6 x5 x4 x3 x2 x1)
  end.

End halve. (* Word.W128.halve *)

Module append. (* Word.W128.append *)

(* [x] with the four bits of a hexadecimal digit shifted in at the least
 * significant end, or [None] when that would push a 1 out at the other, so
 * that a literal past thirty-two significant digits is refused.
 *)
(* Word.W128.append.digit *)
(* [Option W128 -> Bit -> Bit -> Bit -> Bit -> Option W128] *)
Definition digit := fun (x : Option W128) (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) .
  match x with
  | Some
      (Word.W128.introduction
        (Byte.introduction 0 0 0 0 x123 x122 x121 x120)
        (Byte.introduction x119 x118 x117 x116 x115 x114 x113 x112)
        (Byte.introduction x111 x110 x109 x108 x107 x106 x105 x104)
        (Byte.introduction x103 x102 x101 x100 x99 x98 x97 x96)
        (Byte.introduction x95 x94 x93 x92 x91 x90 x89 x88)
        (Byte.introduction x87 x86 x85 x84 x83 x82 x81 x80)
        (Byte.introduction x79 x78 x77 x76 x75 x74 x73 x72)
        (Byte.introduction x71 x70 x69 x68 x67 x66 x65 x64)
        (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
        (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
        (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
        (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
        (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
        (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0)) =>
      Some
        (Word.W128.introduction
          (Byte.introduction x123 x122 x121 x120 x119 x118 x117 x116)
          (Byte.introduction x115 x114 x113 x112 x111 x110 x109 x108)
          (Byte.introduction x107 x106 x105 x104 x103 x102 x101 x100)
          (Byte.introduction x99 x98 x97 x96 x95 x94 x93 x92)
          (Byte.introduction x91 x90 x89 x88 x87 x86 x85 x84)
          (Byte.introduction x83 x82 x81 x80 x79 x78 x77 x76)
          (Byte.introduction x75 x74 x73 x72 x71 x70 x69 x68)
          (Byte.introduction x67 x66 x65 x64 x63 x62 x61 x60)
          (Byte.introduction x59 x58 x57 x56 x55 x54 x53 x52)
          (Byte.introduction x51 x50 x49 x48 x47 x46 x45 x44)
          (Byte.introduction x43 x42 x41 x40 x39 x38 x37 x36)
          (Byte.introduction x35 x34 x33 x32 x31 x30 x29 x28)
          (Byte.introduction x27 x26 x25 x24 x23 x22 x21 x20)
          (Byte.introduction x19 x18 x17 x16 x15 x14 x13 x12)
          (Byte.introduction x11 x10 x9 x8 x7 x6 x5 x4)
          (Byte.introduction x3 x2 x1 x0 d3 d2 d1 d0))
  | _ => None
  end.

End append. (* Word.W128.append *)

Module convert. (* Word.W128.convert *)

Module into. (* Word.W128.convert.into *)

Module nat0. (* Word.W128.convert.into.nat0 *)

(* The bits read as a number in base two, the most significant first, from 0
 * to 2^128 - 1.
 *)
(* Word.W128.convert.into.nat0.fast *)
(* [W128 -> Nat0.Fast] *)
Definition fast := fun (x : W128) .
  match x with
  | Word.W128.introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 =>
      Byte.append.nat0.fast (Byte.append.nat0.fast (Byte.append.nat0.fast
        (Byte.append.nat0.fast (Byte.append.nat0.fast (Byte.append.nat0.fast
          (Byte.append.nat0.fast (Byte.append.nat0.fast (Byte.append.nat0.fast
            (Byte.append.nat0.fast (Byte.append.nat0.fast (Byte.append.nat0.fast
              (Byte.append.nat0.fast (Byte.append.nat0.fast (Byte.append.nat0.fast
                (Byte.append.nat0.fast Nat0.Fast.Zero x15) x14) x13) x12)
              x11) x10) x9)
            x8) x7) x6)
          x5) x4) x3)
        x2) x1) x0
  end.

End nat0. (* Word.W128.convert.into.nat0 *)

(* The sixteen bytes as the order [e] lays them out: the least significant
 * first when it is little-endian, the most significant first when it is big.
 *)
(* Word.W128.convert.into.bytes *)
(* [Endian -> W128 -> List Byte] *)
Definition bytes := fun (e : Endian) (x : W128) .
  match e, x with
  | Endian.Little,
      Word.W128.introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 =>
      List.Cons b0 (List.Cons b1 (List.Cons b2 (List.Cons b3
        (List.Cons b4 (List.Cons b5 (List.Cons b6 (List.Cons b7
          (List.Cons b8 (List.Cons b9 (List.Cons b10 (List.Cons b11
            (List.Cons b12 (List.Cons b13 (List.Cons b14 (List.Cons b15
              List.Nil)))))))))))))))
  | Endian.Big,
      Word.W128.introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 =>
      List.Cons b15 (List.Cons b14 (List.Cons b13 (List.Cons b12
        (List.Cons b11 (List.Cons b10 (List.Cons b9 (List.Cons b8
          (List.Cons b7 (List.Cons b6 (List.Cons b5 (List.Cons b4
            (List.Cons b3 (List.Cons b2 (List.Cons b1 (List.Cons b0
              List.Nil)))))))))))))))
  end.

(* [x] as a literal of thirty-two hexadecimal digits, the most significant
 * byte's first.
 *)
(* Word.W128.convert.into.numeral *)
(* [W128 -> Literal.Unsigned] *)
Definition numeral := fun (x : W128) .
  match x with
  | Word.W128.introduction
      (Byte.introduction x127 x126 x125 x124 x123 x122 x121 x120)
      (Byte.introduction x119 x118 x117 x116 x115 x114 x113 x112)
      (Byte.introduction x111 x110 x109 x108 x107 x106 x105 x104)
      (Byte.introduction x103 x102 x101 x100 x99 x98 x97 x96)
      (Byte.introduction x95 x94 x93 x92 x91 x90 x89 x88)
      (Byte.introduction x87 x86 x85 x84 x83 x82 x81 x80)
      (Byte.introduction x79 x78 x77 x76 x75 x74 x73 x72)
      (Byte.introduction x71 x70 x69 x68 x67 x66 x65 x64)
      (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      Literal.Unsigned.HEX
        (Byte.digit.hex x127 x126 x125 x124
        (Byte.digit.hex x123 x122 x121 x120
        (Byte.digit.hex x119 x118 x117 x116
        (Byte.digit.hex x115 x114 x113 x112
        (Byte.digit.hex x111 x110 x109 x108
        (Byte.digit.hex x107 x106 x105 x104
        (Byte.digit.hex x103 x102 x101 x100
        (Byte.digit.hex x99 x98 x97 x96
        (Byte.digit.hex x95 x94 x93 x92
        (Byte.digit.hex x91 x90 x89 x88
        (Byte.digit.hex x87 x86 x85 x84
        (Byte.digit.hex x83 x82 x81 x80
        (Byte.digit.hex x79 x78 x77 x76
        (Byte.digit.hex x75 x74 x73 x72
        (Byte.digit.hex x71 x70 x69 x68
        (Byte.digit.hex x67 x66 x65 x64
        (Byte.digit.hex x63 x62 x61 x60
        (Byte.digit.hex x59 x58 x57 x56
        (Byte.digit.hex x55 x54 x53 x52
        (Byte.digit.hex x51 x50 x49 x48
        (Byte.digit.hex x47 x46 x45 x44
        (Byte.digit.hex x43 x42 x41 x40
        (Byte.digit.hex x39 x38 x37 x36
        (Byte.digit.hex x35 x34 x33 x32
        (Byte.digit.hex x31 x30 x29 x28
        (Byte.digit.hex x27 x26 x25 x24
        (Byte.digit.hex x23 x22 x21 x20
        (Byte.digit.hex x19 x18 x17 x16
        (Byte.digit.hex x15 x14 x13 x12
        (Byte.digit.hex x11 x10 x9 x8
        (Byte.digit.hex x7 x6 x5 x4
        (Byte.digit.hex x3 x2 x1 x0
          Literal.HEX.Unsigned.End))))))))))))))))))))))))))))))))
  end.

End into. (* Word.W128.convert.into *)

Module from. (* Word.W128.convert.from *)

Module nat0. (* Word.W128.convert.from.nat0 *)

(* The lowest 128 bits of [n]. *)
(* Word.W128.convert.from.nat0.fast *)
(* [Nat0.Fast -> W128] *)
Definition fast := fun (n : Nat0.Fast) .
  (let s0 := Byte.split.nat0.fast n in
   let s1 := Byte.split.nat0.fast (pi_2 s0) in
   let s2 := Byte.split.nat0.fast (pi_2 s1) in
   let s3 := Byte.split.nat0.fast (pi_2 s2) in
   let s4 := Byte.split.nat0.fast (pi_2 s3) in
   let s5 := Byte.split.nat0.fast (pi_2 s4) in
   let s6 := Byte.split.nat0.fast (pi_2 s5) in
   let s7 := Byte.split.nat0.fast (pi_2 s6) in
   let s8 := Byte.split.nat0.fast (pi_2 s7) in
   let s9 := Byte.split.nat0.fast (pi_2 s8) in
   let s10 := Byte.split.nat0.fast (pi_2 s9) in
   let s11 := Byte.split.nat0.fast (pi_2 s10) in
   let s12 := Byte.split.nat0.fast (pi_2 s11) in
   let s13 := Byte.split.nat0.fast (pi_2 s12) in
   let s14 := Byte.split.nat0.fast (pi_2 s13) in
   let s15 := Byte.split.nat0.fast (pi_2 s14) in
   Word.W128.introduction
     (pi_1 s15) (pi_1 s14) (pi_1 s13) (pi_1 s12) (pi_1 s11) (pi_1 s10) (pi_1 s9) (pi_1 s8)
     (pi_1 s7) (pi_1 s6) (pi_1 s5) (pi_1 s4) (pi_1 s3) (pi_1 s2) (pi_1 s1) (pi_1 s0))%prod.

End nat0. (* Word.W128.convert.from.nat0 *)

(* The quad word the bytes of [l] spell in the order [e], or [None] for a
 * list of any length but sixteen.
 *)
(* Word.W128.convert.from.bytes *)
(* [Endian -> List Byte -> Option W128] *)
Definition bytes := fun (e : Endian) (l : List Byte) .
  match e, l with
  | Endian.Little,
      List.Cons b0 (List.Cons b1 (List.Cons b2 (List.Cons b3
        (List.Cons b4 (List.Cons b5 (List.Cons b6 (List.Cons b7
          (List.Cons b8 (List.Cons b9 (List.Cons b10 (List.Cons b11
            (List.Cons b12 (List.Cons b13 (List.Cons b14 (List.Cons b15
              List.Nil))))))))))))))) =>
      Some (Word.W128.introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0)
  | Endian.Big,
      List.Cons b15 (List.Cons b14 (List.Cons b13 (List.Cons b12
        (List.Cons b11 (List.Cons b10 (List.Cons b9 (List.Cons b8
          (List.Cons b7 (List.Cons b6 (List.Cons b5 (List.Cons b4
            (List.Cons b3 (List.Cons b2 (List.Cons b1 (List.Cons b0
              List.Nil))))))))))))))) =>
      Some (Word.W128.introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0)
  | _, _ =>
      None
  end.

(* [x] with the hexadecimal digits [h] appended, most significant first. *)
(* Word.W128.convert.from.hex *)
(* [Option W128 -> Literal.HEX.Unsigned -> Option W128] *)
Fixpoint hex (x : Option W128) (h : Literal.HEX.Unsigned) : Option W128 :=
  match h with
  | Literal.HEX.Unsigned.End         =>
      x
  | Literal.HEX.Unsigned.Zero h'     =>
      hex (append.digit x 0 0 0 0) h'
  | Literal.HEX.Unsigned.One h'      =>
      hex (append.digit x 0 0 0 1) h'
  | Literal.HEX.Unsigned.Two h'      =>
      hex (append.digit x 0 0 1 0) h'
  | Literal.HEX.Unsigned.Three h'    =>
      hex (append.digit x 0 0 1 1) h'
  | Literal.HEX.Unsigned.Four h'     =>
      hex (append.digit x 0 1 0 0) h'
  | Literal.HEX.Unsigned.Five h'     =>
      hex (append.digit x 0 1 0 1) h'
  | Literal.HEX.Unsigned.Six h'      =>
      hex (append.digit x 0 1 1 0) h'
  | Literal.HEX.Unsigned.Seven h'    =>
      hex (append.digit x 0 1 1 1) h'
  | Literal.HEX.Unsigned.Eight h'    =>
      hex (append.digit x 1 0 0 0) h'
  | Literal.HEX.Unsigned.Nine h'     =>
      hex (append.digit x 1 0 0 1) h'
  | Literal.HEX.Unsigned.Ten h'      =>
      hex (append.digit x 1 0 1 0) h'
  | Literal.HEX.Unsigned.Eleven h'   =>
      hex (append.digit x 1 0 1 1) h'
  | Literal.HEX.Unsigned.Twelve h'   =>
      hex (append.digit x 1 1 0 0) h'
  | Literal.HEX.Unsigned.Thirteen h' =>
      hex (append.digit x 1 1 0 1) h'
  | Literal.HEX.Unsigned.Fourteen h' =>
      hex (append.digit x 1 1 1 0) h'
  | Literal.HEX.Unsigned.Fifteen h'  =>
      hex (append.digit x 1 1 1 1) h'
  end.

(* A literal in hexadecimal, read as the bits it spells; a decimal one is
 * refused, since a quad word is bits and not a number.
 *)
(* Word.W128.convert.from.numeral *)
(* [Literal.Unsigned -> Option W128] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC _     => None
  | Literal.Unsigned.HEX h => convert.from.hex (Some Zero) h
  end.

End from. (* Word.W128.convert.from *)

End convert. (* Word.W128.convert *)

(* The same bytes in the same places. *)
(* Word.W128.equal_to *)
(* [W128 -> W128 -> Bool] *)
Definition equal_to := fun (x : W128) (y : W128) .
  List.equal_to Byte.equal_to (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).

Local Open Scope principia_w128_scope.

Module rotation. (* Word.W128.rotation *)

Module left. (* Word.W128.rotation.left *)

(* Word.W128.rotation.left.period *)
Theorem period : forall (x : W128), rotate.left x 10000000%nat0_fast = x.
Proof.
  intros x.
  quod idem est.
Qed.

(* Word.W128.rotation.left.inverse *)
Theorem inverse
  : forall (x : W128) (k : Nat0.Fast), rotate.right (rotate.left x k) k = x.
Proof.
  lemma placed
    : forall (y : W128),
        rotate.right.nat.fast (rotate.left.nat.fast y Nat.Fast.Unity) Nat.Fast.Unity = y.
  {
    intros y.
    match &y with | introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &b15 with | introduction x127 x126 x125 x124 x123 x122 x121 x120 end.
    match &b14 with | introduction x119 x118 x117 x116 x115 x114 x113 x112 end.
    match &b13 with | introduction x111 x110 x109 x108 x107 x106 x105 x104 end.
    match &b12 with | introduction x103 x102 x101 x100 x99 x98 x97 x96 end.
    match &b11 with | introduction x95 x94 x93 x92 x91 x90 x89 x88 end.
    match &b10 with | introduction x87 x86 x85 x84 x83 x82 x81 x80 end.
    match &b9 with | introduction x79 x78 x77 x76 x75 x74 x73 x72 end.
    match &b8 with | introduction x71 x70 x69 x68 x67 x66 x65 x64 end.
    match &b7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
    match &b6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
    match &b5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
    match &b4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
    match &b3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
    match &b2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
    match &b1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
    match &b0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  }
  lemma undone
    : forall (n : Nat.Fast) (y : W128), rotate.right.nat.fast (rotate.left.nat.fast y n) n = y.
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end per Nat.Fast.induction.
    - ipso &placed.
    - intros y.
      simpl in |- *.
      leibniz (&IH (rotate.left.nat.fast &y &n')), (&IH &y) in |- *.
      quod idem est.
    - intros y.
      lemma unfolding
        : rotate.right.nat.fast
            (rotate.left.nat.fast &y (Nat.Fast.AppendOne &n')) (Nat.Fast.AppendOne &n')
          = rotate.right.nat.fast
              (rotate.right.nat.fast
                (rotate.right.nat.fast
                  (rotate.left.nat.fast
                    (rotate.left.nat.fast (rotate.left.nat.fast &y &n') &n')
                    Nat.Fast.Unity)
                  Nat.Fast.Unity)
                &n')
              &n'.
      {
        quod idem est.
      }
      leibniz
        &unfolding,
        (&placed (rotate.left.nat.fast (rotate.left.nat.fast &y &n') &n')),
        (&IH (rotate.left.nat.fast &y &n')),
        (&IH &y)
        in |- *.
      quod idem est.
  }
  intros x k.
  simpl rotate.left, rotate.right in |- *.
  match ((&k %. 10000000%nat_fast)%nat0_fast) with | Zero | Positive n end.
  - quod idem est.
  - ipso (&undone &n &x).
Qed.

End left. (* Word.W128.rotation.left *)

Module right. (* Word.W128.rotation.right *)

(* Word.W128.rotation.right.period *)
Theorem period : forall (x : W128), rotate.right x 10000000%nat0_fast = x.
Proof.
  intros x.
  quod idem est.
Qed.

(* Word.W128.rotation.right.inverse *)
Theorem inverse
  : forall (x : W128) (k : Nat0.Fast), rotate.left (rotate.right x k) k = x.
Proof.
  lemma placed
    : forall (y : W128),
        rotate.left.nat.fast (rotate.right.nat.fast y Nat.Fast.Unity) Nat.Fast.Unity = y.
  {
    intros y.
    match &y with | introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &b15 with | introduction x127 x126 x125 x124 x123 x122 x121 x120 end.
    match &b14 with | introduction x119 x118 x117 x116 x115 x114 x113 x112 end.
    match &b13 with | introduction x111 x110 x109 x108 x107 x106 x105 x104 end.
    match &b12 with | introduction x103 x102 x101 x100 x99 x98 x97 x96 end.
    match &b11 with | introduction x95 x94 x93 x92 x91 x90 x89 x88 end.
    match &b10 with | introduction x87 x86 x85 x84 x83 x82 x81 x80 end.
    match &b9 with | introduction x79 x78 x77 x76 x75 x74 x73 x72 end.
    match &b8 with | introduction x71 x70 x69 x68 x67 x66 x65 x64 end.
    match &b7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
    match &b6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
    match &b5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
    match &b4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
    match &b3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
    match &b2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
    match &b1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
    match &b0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    quod idem est.
  }
  lemma undone
    : forall (n : Nat.Fast) (y : W128), rotate.left.nat.fast (rotate.right.nat.fast y n) n = y.
  {
    intro n.
    match n with | Unity | AppendZero (n' by IH) | AppendOne (n' by IH) end per Nat.Fast.induction.
    - ipso &placed.
    - intros y.
      simpl in |- *.
      leibniz (&IH (rotate.right.nat.fast &y &n')), (&IH &y) in |- *.
      quod idem est.
    - intros y.
      lemma unfolding
        : rotate.left.nat.fast
            (rotate.right.nat.fast &y (Nat.Fast.AppendOne &n')) (Nat.Fast.AppendOne &n')
          = rotate.left.nat.fast
              (rotate.left.nat.fast
                (rotate.left.nat.fast
                  (rotate.right.nat.fast
                    (rotate.right.nat.fast (rotate.right.nat.fast &y Nat.Fast.Unity) &n')
                    &n')
                  &n')
                &n')
              Nat.Fast.Unity.
      {
        quod idem est.
      }
      leibniz
        &unfolding,
        (&IH (rotate.right.nat.fast (rotate.right.nat.fast &y Nat.Fast.Unity) &n')),
        (&IH (rotate.right.nat.fast &y Nat.Fast.Unity)),
        (&placed &y)
        in |- *.
      quod idem est.
  }
  intros x k.
  simpl rotate.left, rotate.right in |- *.
  match ((&k %. 10000000%nat_fast)%nat0_fast) with | Zero | Positive n end.
  - quod idem est.
  - ipso (&undone &n &x).
Qed.

End right. (* Word.W128.rotation.right *)

End rotation. (* Word.W128.rotation *)

(* [W128] as a [Word.Width]: its operations, each tied to the bytes by
 * computation, and its rotation laws above. [Word.Laws] gives the laws of
 * the operations from these.
 *)
Module Width <: Word.Width. (* Word.W128.Width *)

(* Word.W128.Width.T *)
Definition T := T.
(* Word.W128.Width.bits *)
Definition bits := 10000000%nat_fast.
(* Word.W128.Width.modulus *)
Definition modulus := modulus.

Module modulus. (* Word.W128.Width.modulus *)

(* Word.W128.Width.modulus.specification *)
Theorem specification
  : Nat0.Fast.Positive modulus = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive bits).
Proof.
  quod idem est.
Qed.

End modulus. (* Word.W128.Width.modulus *)

(* Word.W128.Width.Zero *)
Definition Zero := Zero.
(* Word.W128.Width.flip *)
Definition flip := flip.
(* Word.W128.Width.and *)
Definition and := and.
(* Word.W128.Width.or *)
Definition or := or.
(* Word.W128.Width.xor *)
Definition xor := xor.

Module bit. (* Word.W128.Width.bit *)

(* Word.W128.Width.bit.highest *)
Definition highest := bit.highest.

End bit. (* Word.W128.Width.bit *)

Module rotate. (* Word.W128.Width.rotate *)

(* Word.W128.Width.rotate.left *)
Definition left := rotate.left.
(* Word.W128.Width.rotate.right *)
Definition right := rotate.right.

End rotate. (* Word.W128.Width.rotate *)

(* Word.W128.Width.double *)
Definition double := double.
(* Word.W128.Width.halve *)
Definition halve := halve.

Module halve. (* Word.W128.Width.halve *)

(* Word.W128.Width.halve.signed *)
Definition signed := halve.signed.

End halve. (* Word.W128.Width.halve *)

Module convert. (* Word.W128.Width.convert *)

Module into. (* Word.W128.Width.convert.into *)

(* Word.W128.Width.convert.into.bytes *)
Definition bytes := convert.into.bytes.

Module nat0. (* Word.W128.Width.convert.into.nat0 *)

(* Word.W128.Width.convert.into.nat0.fast *)
Definition fast := convert.into.nat0.fast.

End nat0. (* Word.W128.Width.convert.into.nat0 *)

End into. (* Word.W128.Width.convert.into *)

Module from. (* Word.W128.Width.convert.from *)

(* Word.W128.Width.convert.from.bytes *)
Definition bytes := convert.from.bytes.

Module nat0. (* Word.W128.Width.convert.from.nat0 *)

(* Word.W128.Width.convert.from.nat0.fast *)
Definition fast := convert.from.nat0.fast.

End nat0. (* Word.W128.Width.convert.from.nat0 *)

End from. (* Word.W128.Width.convert.from *)

End convert. (* Word.W128.Width.convert *)

(* Word.W128.Width.equal_to *)
Definition equal_to := equal_to.

Module conversion. (* Word.W128.Width.conversion *)

Module bytes. (* Word.W128.Width.conversion.bytes *)

(* Word.W128.Width.conversion.bytes.section *)
Theorem section
  : forall (e : Endian) (x : T), convert.from.bytes e (convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W128.Width.conversion.bytes.zero *)
Theorem zero
  : forall (e : Endian) (x : T),
      convert.into.bytes e Zero = List.map (fun (b : Byte) . Byte.Zero) (convert.into.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W128.Width.conversion.bytes.flipping *)
Theorem flipping
  : forall (e : Endian) (x : T),
      convert.into.bytes e (flip x) = List.map Byte.flip (convert.into.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W128.Width.conversion.bytes.conjunction *)
Theorem conjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (and x y)
      = List.zip.with' Byte.and (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W128.Width.conversion.bytes.disjunction *)
Theorem disjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (or x y)
      = List.zip.with' Byte.or (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W128.Width.conversion.bytes.sejunction *)
Theorem sejunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (xor x y)
      = List.zip.with' Byte.xor (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &e with | Little | Big end; quod idem est.
Qed.

(* Word.W128.Width.conversion.bytes.equality *)
Theorem equality
  : forall (x : T) (y : T),
      equal_to x y
      = List.equal_to Byte.equal_to
          (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).
Proof.
  intros x y.
  quod idem est.
Qed.

End bytes. (* Word.W128.Width.conversion.bytes *)

Module nat0. (* Word.W128.Width.conversion.nat0 *)

Module fast. (* Word.W128.Width.conversion.nat0.fast *)

(* Word.W128.Width.conversion.nat0.fast.boundedness *)
Theorem boundedness
  : forall (x : T), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
Proof.
  intro x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  lemma unity : (0 < 1)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  lemma grown
    : forall (m : Nat0.Fast) (k : Nat0.Fast) (y : Byte),
        (m < k -> Byte.append.nat0.fast m y < k * Byte.modulus)%nat0_fast.
  {
    intros m k y h.
    ipso (Byte.conversion.nat0.fast.boundedness.propagation &m &k &y &h).
  }
  ipso
    (&grown _ _ &x0 (&grown _ _ &x1 (&grown _ _ &x2 (&grown _ _ &x3
      (&grown _ _ &x4 (&grown _ _ &x5 (&grown _ _ &x6 (&grown _ _ &x7
        (&grown _ _ &x8 (&grown _ _ &x9 (&grown _ _ &x10 (&grown _ _ &x11
          (&grown _ _ &x12 (&grown _ _ &x13 (&grown _ _ &x14
            (&grown _ _ &x15 &unity)))))))))))))))).
Qed.

(* Word.W128.Width.conversion.nat0.fast.reduction *)
Theorem reduction
  : forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.
Proof.
  intro n.
  lemma step
    : forall (m : Nat0.Fast) (k : Nat.Fast) (t : Nat0.Fast),
        t = ((pi_2 (Byte.split.nat0.fast m))%prod %. k)%nat0_fast ->
        Byte.append.nat0.fast t (pi_1 (Byte.split.nat0.fast m))%prod
        = (m %. (k * Byte.modulus)%nat_fast)%nat0_fast.
  {
    intros m k t e.
    leibniz &e in |- *.
    ipso (Byte.conversion.nat0.fast.reduction.propagation &m &k).
  }
  let r0 := (pi_2 (Byte.split.nat0.fast &n))%prod.
  let r1 := (pi_2 (Byte.split.nat0.fast &r0))%prod.
  let r2 := (pi_2 (Byte.split.nat0.fast &r1))%prod.
  let r3 := (pi_2 (Byte.split.nat0.fast &r2))%prod.
  let r4 := (pi_2 (Byte.split.nat0.fast &r3))%prod.
  let r5 := (pi_2 (Byte.split.nat0.fast &r4))%prod.
  let r6 := (pi_2 (Byte.split.nat0.fast &r5))%prod.
  let r7 := (pi_2 (Byte.split.nat0.fast &r6))%prod.
  let r8 := (pi_2 (Byte.split.nat0.fast &r7))%prod.
  let r9 := (pi_2 (Byte.split.nat0.fast &r8))%prod.
  let r10 := (pi_2 (Byte.split.nat0.fast &r9))%prod.
  let r11 := (pi_2 (Byte.split.nat0.fast &r10))%prod.
  let r12 := (pi_2 (Byte.split.nat0.fast &r11))%prod.
  let r13 := (pi_2 (Byte.split.nat0.fast &r12))%prod.
  let r14 := (pi_2 (Byte.split.nat0.fast &r13))%prod.
  let k1 := Byte.modulus.
  let k2 := (&k1 * Byte.modulus)%nat_fast.
  let k3 := (&k2 * Byte.modulus)%nat_fast.
  let k4 := (&k3 * Byte.modulus)%nat_fast.
  let k5 := (&k4 * Byte.modulus)%nat_fast.
  let k6 := (&k5 * Byte.modulus)%nat_fast.
  let k7 := (&k6 * Byte.modulus)%nat_fast.
  let k8 := (&k7 * Byte.modulus)%nat_fast.
  let k9 := (&k8 * Byte.modulus)%nat_fast.
  let k10 := (&k9 * Byte.modulus)%nat_fast.
  let k11 := (&k10 * Byte.modulus)%nat_fast.
  let k12 := (&k11 * Byte.modulus)%nat_fast.
  let k13 := (&k12 * Byte.modulus)%nat_fast.
  let k14 := (&k13 * Byte.modulus)%nat_fast.
  let k15 := (&k14 * Byte.modulus)%nat_fast.
  ipso
    (&step &n &k15 _ (&step &r0 &k14 _ (&step &r1 &k13 _ (&step &r2 &k12 _
      (&step &r3 &k11 _ (&step &r4 &k10 _ (&step &r5 &k9 _ (&step &r6 &k8 _
        (&step &r7 &k7 _ (&step &r8 &k6 _ (&step &r9 &k5 _ (&step &r10 &k4 _
          (&step &r11 &k3 _ (&step &r12 &k2 _ (&step &r13 &k1 _
            (Byte.conversion.nat0.fast.reduction &r14)))))))))))))))).
Qed.

(* Word.W128.Width.conversion.nat0.fast.section *)
Theorem section
  : forall (x : T), convert.from.nat0.fast (convert.into.nat0.fast x) = x.
Proof.
  intro x.
  lemma injective
    : forall (u : T) (v : T), convert.into.nat0.fast u = convert.into.nat0.fast v -> u = v.
  {
    intros u v e.
    match &u with | introduction u15 u14 u13 u12 u11 u10 u9 u8 u7 u6 u5 u4 u3 u2 u1 u0 end.
    match &v with | introduction v15 v14 v13 v12 v11 v10 v9 v8 v7 v6 v5 v4 v3 v2 v1 v0 end.
    simpl convert.into.nat0.fast, Word.W128.convert.into.nat0.fast in &e.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e) with | e1 q0 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e1) with | e2 q1 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e2) with | e3 q2 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e3) with | e4 q3 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e4) with | e5 q4 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e5) with | e6 q5 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e6) with | e7 q6 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e7) with | e8 q7 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e8) with | e9 q8 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e9) with | e10 q9 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e10) with | e11 q10 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e11) with | e12 q11 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e12) with | e13 q12 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e13) with | e14 q13 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e14) with | e15 q14 end.
    match (Byte.conversion.nat0.fast.appending.injectivity _ _ _ _&e15) with | _ q15 end.
    leibniz
      &q0, &q1, &q2, &q3, &q4, &q5, &q6, &q7, &q8, &q9, &q10, &q11, &q12, &q13, &q14, &q15
      in |- *.
    quod idem est.
  }
  lemma small
    : forall (m : Nat0.Fast), (m < Nat0.Fast.Positive modulus -> m %. modulus = m)%nat0_fast.
  {
    intros m h.
    mutatis mutandis in &h |- *.
    ipso (Nat0.modulo.identity _ _ &h).
  }
  lemma fixed
    : convert.into.nat0.fast (convert.from.nat0.fast (convert.into.nat0.fast &x))
      = convert.into.nat0.fast &x.
  {
    leibniz
      (reduction (convert.into.nat0.fast &x)),
      (&small (convert.into.nat0.fast &x) (boundedness &x))
      in |- *.
    quod idem est.
  }
  ipso (&injective _ _ &fixed).
Qed.

(* Word.W128.Width.conversion.nat0.fast.zero *)
Theorem zero : convert.into.nat0.fast Zero = 0%nat0_fast.
Proof.
  quod idem est.
Qed.

(* Word.W128.Width.conversion.nat0.fast.doubling *)
Theorem doubling
  : forall (x : T),
      (convert.into.nat0.fast (double x) = (10 * convert.into.nat0.fast x) %. modulus)%nat0_fast.
Proof.
  intro x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  let whole
    := Word.W128.introduction
         &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0
       in |- *.
  lemma same
    : double &whole
      = Word.W128.introduction
          (Byte.append.bit (Byte.bit.highest &x14) &x15)
          (Byte.append.bit (Byte.bit.highest &x13) &x14)
          (Byte.append.bit (Byte.bit.highest &x12) &x13)
          (Byte.append.bit (Byte.bit.highest &x11) &x12)
          (Byte.append.bit (Byte.bit.highest &x10) &x11)
          (Byte.append.bit (Byte.bit.highest &x9) &x10)
          (Byte.append.bit (Byte.bit.highest &x8) &x9)
          (Byte.append.bit (Byte.bit.highest &x7) &x8)
          (Byte.append.bit (Byte.bit.highest &x6) &x7)
          (Byte.append.bit (Byte.bit.highest &x5) &x6)
          (Byte.append.bit (Byte.bit.highest &x4) &x5)
          (Byte.append.bit (Byte.bit.highest &x3) &x4)
          (Byte.append.bit (Byte.bit.highest &x2) &x3)
          (Byte.append.bit (Byte.bit.highest &x1) &x2)
          (Byte.append.bit (Byte.bit.highest &x0) &x1)
          (Byte.append.bit Bit.Zero &x0).
  {
    simpl &whole in |- *.
    match &x15 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x14 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &x13 with | c7 c6 c5 c4 c3 c2 c1 c0 end.
    match &x12 with | d7 d6 d5 d4 d3 d2 d1 d0 end.
    match &x11 with | e7 e6 e5 e4 e3 e2 e1 e0 end.
    match &x10 with | f7 f6 f5 f4 f3 f2 f1 f0 end.
    match &x9 with | g7 g6 g5 g4 g3 g2 g1 g0 end.
    match &x8 with | h7 h6 h5 h4 h3 h2 h1 h0 end.
    match &x7 with | i7 i6 i5 i4 i3 i2 i1 i0 end.
    match &x6 with | j7 j6 j5 j4 j3 j2 j1 j0 end.
    match &x5 with | k7 k6 k5 k4 k3 k2 k1 k0 end.
    match &x4 with | l7 l6 l5 l4 l3 l2 l1 l0 end.
    match &x3 with | m7 m6 m5 m4 m3 m2 m1 m0 end.
    match &x2 with | n7 n6 n5 n4 n3 n2 n1 n0 end.
    match &x1 with | o7 o6 o5 o4 o3 o2 o1 o0 end.
    match &x0 with | p7 p6 p5 p4 p3 p2 p1 p0 end.
    quod idem est.
  }
  lemma twice
    : forall (n : Nat0.Fast), (10 * n)%nat0_fast = Nat0.Fast.append.bit Bool.false n.
  {
    intro n.
    match &n with | | p end; quod idem est.
  }
  lemma unit : forall (n : Nat0.Fast), Nat0.Fast.Zero = (n %. Nat.Fast.Unity)%nat0_fast.
  {
    intro n.
    mutatis mutandis in |- *.
    let w := Nat0.Fast.convert.into.nat0 &n in |- *.
    lemma sum : ((&w * Nat0.Positive Nat.One) + Nat0.Zero = &w)%n0.
    {
      leibniz
        (Nat0.addition.right.identity (&w * Nat0.Positive Nat.One)%n0),
        (Nat0.multiplication.right.identity &w)
        in |- *.
      quod idem est.
    }
    match
      (Nat0.division.uniqueness &w Nat.One &w Nat0.Zero
        (conjoin &sum, (Nat0.positive.order.positivity Nat.One)))
      with | _ rest end.
    ipso &rest.
  }
  leibniz &same, (&twice (convert.into.nat0.fast &whole)) in |- *.
  lemma step
    : forall (m : Nat0.Fast) (y : Byte) (c : Bit) (t : Nat0.Fast) (k : Nat.Fast),
        t = (Nat0.Fast.append.bit (Bit.convert.into.bool (Byte.bit.highest y)) m %. k)%nat0_fast ->
        Byte.append.nat0.fast t (Byte.append.bit c y)
        = (Nat0.Fast.append.bit (Bit.convert.into.bool c) (Byte.append.nat0.fast m y)
           %. (k * Byte.modulus)%nat_fast)%nat0_fast.
  {
    intros m y c t k e.
    ipso (Byte.conversion.nat0.fast.doubling.propagation &m &y &c &t &k &e).
  }
  let k0 := Nat.Fast.Unity.
  let k1 := (&k0 * Byte.modulus)%nat_fast.
  let k2 := (&k1 * Byte.modulus)%nat_fast.
  let k3 := (&k2 * Byte.modulus)%nat_fast.
  let k4 := (&k3 * Byte.modulus)%nat_fast.
  let k5 := (&k4 * Byte.modulus)%nat_fast.
  let k6 := (&k5 * Byte.modulus)%nat_fast.
  let k7 := (&k6 * Byte.modulus)%nat_fast.
  let k8 := (&k7 * Byte.modulus)%nat_fast.
  let k9 := (&k8 * Byte.modulus)%nat_fast.
  let k10 := (&k9 * Byte.modulus)%nat_fast.
  let k11 := (&k10 * Byte.modulus)%nat_fast.
  let k12 := (&k11 * Byte.modulus)%nat_fast.
  let k13 := (&k12 * Byte.modulus)%nat_fast.
  let k14 := (&k13 * Byte.modulus)%nat_fast.
  let k15 := (&k14 * Byte.modulus)%nat_fast.
  let a1 := Byte.append.nat0.fast Nat0.Fast.Zero &x15.
  let a2 := Byte.append.nat0.fast &a1 &x14.
  let a3 := Byte.append.nat0.fast &a2 &x13.
  let a4 := Byte.append.nat0.fast &a3 &x12.
  let a5 := Byte.append.nat0.fast &a4 &x11.
  let a6 := Byte.append.nat0.fast &a5 &x10.
  let a7 := Byte.append.nat0.fast &a6 &x9.
  let a8 := Byte.append.nat0.fast &a7 &x8.
  let a9 := Byte.append.nat0.fast &a8 &x7.
  let a10 := Byte.append.nat0.fast &a9 &x6.
  let a11 := Byte.append.nat0.fast &a10 &x5.
  let a12 := Byte.append.nat0.fast &a11 &x4.
  let a13 := Byte.append.nat0.fast &a12 &x3.
  let a14 := Byte.append.nat0.fast &a13 &x2.
  let a15 := Byte.append.nat0.fast &a14 &x1.
  let proof s15
    := &step Nat0.Fast.Zero &x15 (Byte.bit.highest &x14) _ &k0
         (&unit
           (Nat0.Fast.append.bit
             (Bit.convert.into.bool (Byte.bit.highest &x15)) Nat0.Fast.Zero)).
  let proof s14 := &step &a1 &x14 (Byte.bit.highest &x13) _ &k1 &s15.
  let proof s13 := &step &a2 &x13 (Byte.bit.highest &x12) _ &k2 &s14.
  let proof s12 := &step &a3 &x12 (Byte.bit.highest &x11) _ &k3 &s13.
  let proof s11 := &step &a4 &x11 (Byte.bit.highest &x10) _ &k4 &s12.
  let proof s10 := &step &a5 &x10 (Byte.bit.highest &x9) _ &k5 &s11.
  let proof s9 := &step &a6 &x9 (Byte.bit.highest &x8) _ &k6 &s10.
  let proof s8 := &step &a7 &x8 (Byte.bit.highest &x7) _ &k7 &s9.
  let proof s7 := &step &a8 &x7 (Byte.bit.highest &x6) _ &k8 &s8.
  let proof s6 := &step &a9 &x6 (Byte.bit.highest &x5) _ &k9 &s7.
  let proof s5 := &step &a10 &x5 (Byte.bit.highest &x4) _ &k10 &s6.
  let proof s4 := &step &a11 &x4 (Byte.bit.highest &x3) _ &k11 &s5.
  let proof s3 := &step &a12 &x3 (Byte.bit.highest &x2) _ &k12 &s4.
  let proof s2 := &step &a13 &x2 (Byte.bit.highest &x1) _ &k13 &s3.
  let proof s1 := &step &a14 &x1 (Byte.bit.highest &x0) _ &k14 &s2.
  ipso (&step &a15 &x0 Bit.Zero _ &k15 &s1).
Qed.

(* Word.W128.Width.conversion.nat0.fast.halving *)
Theorem halving
  : forall (x : T),
      convert.into.nat0.fast (halve x) = Nat0.Fast.halve (convert.into.nat0.fast x).
Proof.
  intro x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  let whole
    := Word.W128.introduction
         &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0
       in |- *.
  lemma same
    : halve &whole
      = Word.W128.introduction
          (Byte.prepend.bit Bit.Zero &x15)
          (Byte.prepend.bit (Byte.bit.lowest &x15) &x14)
          (Byte.prepend.bit (Byte.bit.lowest &x14) &x13)
          (Byte.prepend.bit (Byte.bit.lowest &x13) &x12)
          (Byte.prepend.bit (Byte.bit.lowest &x12) &x11)
          (Byte.prepend.bit (Byte.bit.lowest &x11) &x10)
          (Byte.prepend.bit (Byte.bit.lowest &x10) &x9)
          (Byte.prepend.bit (Byte.bit.lowest &x9) &x8)
          (Byte.prepend.bit (Byte.bit.lowest &x8) &x7)
          (Byte.prepend.bit (Byte.bit.lowest &x7) &x6)
          (Byte.prepend.bit (Byte.bit.lowest &x6) &x5)
          (Byte.prepend.bit (Byte.bit.lowest &x5) &x4)
          (Byte.prepend.bit (Byte.bit.lowest &x4) &x3)
          (Byte.prepend.bit (Byte.bit.lowest &x3) &x2)
          (Byte.prepend.bit (Byte.bit.lowest &x2) &x1)
          (Byte.prepend.bit (Byte.bit.lowest &x1) &x0).
  {
    simpl &whole in |- *.
    match &x15 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x14 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &x13 with | c7 c6 c5 c4 c3 c2 c1 c0 end.
    match &x12 with | d7 d6 d5 d4 d3 d2 d1 d0 end.
    match &x11 with | e7 e6 e5 e4 e3 e2 e1 e0 end.
    match &x10 with | f7 f6 f5 f4 f3 f2 f1 f0 end.
    match &x9 with | g7 g6 g5 g4 g3 g2 g1 g0 end.
    match &x8 with | h7 h6 h5 h4 h3 h2 h1 h0 end.
    match &x7 with | i7 i6 i5 i4 i3 i2 i1 i0 end.
    match &x6 with | j7 j6 j5 j4 j3 j2 j1 j0 end.
    match &x5 with | k7 k6 k5 k4 k3 k2 k1 k0 end.
    match &x4 with | l7 l6 l5 l4 l3 l2 l1 l0 end.
    match &x3 with | m7 m6 m5 m4 m3 m2 m1 m0 end.
    match &x2 with | n7 n6 n5 n4 n3 n2 n1 n0 end.
    match &x1 with | o7 o6 o5 o4 o3 o2 o1 o0 end.
    match &x0 with | p7 p6 p5 p4 p3 p2 p1 p0 end.
    quod idem est.
  }
  leibniz &same in |- *.
  lemma step
    : forall (m : Nat0.Fast) (z : Byte) (y : Byte) (t : Nat0.Fast),
        t = Nat0.Fast.halve (Byte.append.nat0.fast m z) ->
        Byte.append.nat0.fast t (Byte.prepend.bit (Byte.bit.lowest z) y)
        = Nat0.Fast.halve (Byte.append.nat0.fast (Byte.append.nat0.fast m z) y).
  {
    intros m z y t e.
    ipso (Byte.conversion.nat0.fast.halving.propagation &m &z &y &t &e).
  }
  let a1 := Byte.append.nat0.fast Nat0.Fast.Zero &x15.
  let a2 := Byte.append.nat0.fast &a1 &x14.
  let a3 := Byte.append.nat0.fast &a2 &x13.
  let a4 := Byte.append.nat0.fast &a3 &x12.
  let a5 := Byte.append.nat0.fast &a4 &x11.
  let a6 := Byte.append.nat0.fast &a5 &x10.
  let a7 := Byte.append.nat0.fast &a6 &x9.
  let a8 := Byte.append.nat0.fast &a7 &x8.
  let a9 := Byte.append.nat0.fast &a8 &x7.
  let a10 := Byte.append.nat0.fast &a9 &x6.
  let a11 := Byte.append.nat0.fast &a10 &x5.
  let a12 := Byte.append.nat0.fast &a11 &x4.
  let a13 := Byte.append.nat0.fast &a12 &x3.
  let a14 := Byte.append.nat0.fast &a13 &x2.
  let proof s14
    := &step Nat0.Fast.Zero &x15 &x14 _
         (symm (Byte.conversion.nat0.fast.appending.halving Nat0.Fast.Zero &x15)).
  let proof s13 := &step &a1 &x14 &x13 _ &s14.
  let proof s12 := &step &a2 &x13 &x12 _ &s13.
  let proof s11 := &step &a3 &x12 &x11 _ &s12.
  let proof s10 := &step &a4 &x11 &x10 _ &s11.
  let proof s9 := &step &a5 &x10 &x9 _ &s10.
  let proof s8 := &step &a6 &x9 &x8 _ &s9.
  let proof s7 := &step &a7 &x8 &x7 _ &s8.
  let proof s6 := &step &a8 &x7 &x6 _ &s7.
  let proof s5 := &step &a9 &x6 &x5 _ &s6.
  let proof s4 := &step &a10 &x5 &x4 _ &s5.
  let proof s3 := &step &a11 &x4 &x3 _ &s4.
  let proof s2 := &step &a12 &x3 &x2 _ &s3.
  let proof s1 := &step &a13 &x2 &x1 _ &s2.
  ipso (&step &a14 &x1 &x0 _ &s1).
Qed.

Module highest. (* Word.W128.Width.conversion.nat0.fast.highest *)

(* Word.W128.Width.conversion.nat0.fast.highest.clear *)
Theorem clear
  : forall (x : T),
      bit.highest x = Bit.Zero ->
      (convert.into.nat0.fast x < Nat0.Fast.halve (Nat0.Fast.Positive modulus))%nat0_fast.
Proof.
  intros x h.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  lemma grown
    : forall (m : Nat0.Fast) (k : Nat0.Fast) (y : Byte),
        (m < k -> Byte.append.nat0.fast m y < k * Byte.modulus)%nat0_fast.
  {
    intros m k y l.
    ipso (Byte.conversion.nat0.fast.boundedness.propagation &m &k &y &l).
  }
  let proof s15 := Byte.conversion.nat0.fast.highest.clear &x15 &h.
  let proof s14 := &grown _ _ &x14 &s15.
  let proof s13 := &grown _ _ &x13 &s14.
  let proof s12 := &grown _ _ &x12 &s13.
  let proof s11 := &grown _ _ &x11 &s12.
  let proof s10 := &grown _ _ &x10 &s11.
  let proof s9 := &grown _ _ &x9 &s10.
  let proof s8 := &grown _ _ &x8 &s9.
  let proof s7 := &grown _ _ &x7 &s8.
  let proof s6 := &grown _ _ &x6 &s7.
  let proof s5 := &grown _ _ &x5 &s6.
  let proof s4 := &grown _ _ &x4 &s5.
  let proof s3 := &grown _ _ &x3 &s4.
  let proof s2 := &grown _ _ &x2 &s3.
  let proof s1 := &grown _ _ &x1 &s2.
  ipso (&grown _ _ &x0 &s1).
Qed.

(* Word.W128.Width.conversion.nat0.fast.highest.set *)
Theorem set
  : forall (x : T),
      bit.highest x = Bit.One ->
      (Nat0.Fast.halve (Nat0.Fast.Positive modulus) <= convert.into.nat0.fast x)%nat0_fast.
Proof.
  intros x h.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  lemma raised
    : forall (m : Nat0.Fast) (k : Nat0.Fast) (y : Byte),
        (k <= m -> k * Byte.modulus <= Byte.append.nat0.fast m y)%nat0_fast.
  {
    intros m k y l.
    ipso (Byte.conversion.nat0.fast.boundedness.lower.propagation &m &k &y &l).
  }
  let proof s15 := Byte.conversion.nat0.fast.highest.set &x15 &h.
  let proof s14 := &raised _ _ &x14 &s15.
  let proof s13 := &raised _ _ &x13 &s14.
  let proof s12 := &raised _ _ &x12 &s13.
  let proof s11 := &raised _ _ &x11 &s12.
  let proof s10 := &raised _ _ &x10 &s11.
  let proof s9 := &raised _ _ &x9 &s10.
  let proof s8 := &raised _ _ &x8 &s9.
  let proof s7 := &raised _ _ &x7 &s8.
  let proof s6 := &raised _ _ &x6 &s7.
  let proof s5 := &raised _ _ &x5 &s6.
  let proof s4 := &raised _ _ &x4 &s5.
  let proof s3 := &raised _ _ &x3 &s4.
  let proof s2 := &raised _ _ &x2 &s3.
  let proof s1 := &raised _ _ &x1 &s2.
  ipso (&raised _ _ &x0 &s1).
Qed.

End highest. (* Word.W128.Width.conversion.nat0.fast.highest *)

Module halving. (* Word.W128.Width.conversion.nat0.fast.halving *)

(* Word.W128.Width.conversion.nat0.fast.halving.signed *)
Theorem signed
  : forall (x : T),
      (convert.into.nat0.fast (halve.signed x)
        = Nat0.Fast.halve (convert.into.nat0.fast x)
          + Bit.convert.into.nat0.fast (bit.highest x)
            * Nat0.Fast.halve (Nat0.Fast.Positive modulus))%nat0_fast.
Proof.
  intro x.
  leibniz <- (halving &x) in |- *.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  let y14 := Byte.prepend.bit (Byte.bit.lowest &x15) &x14.
  let y13 := Byte.prepend.bit (Byte.bit.lowest &x14) &x13.
  let y12 := Byte.prepend.bit (Byte.bit.lowest &x13) &x12.
  let y11 := Byte.prepend.bit (Byte.bit.lowest &x12) &x11.
  let y10 := Byte.prepend.bit (Byte.bit.lowest &x11) &x10.
  let y9 := Byte.prepend.bit (Byte.bit.lowest &x10) &x9.
  let y8 := Byte.prepend.bit (Byte.bit.lowest &x9) &x8.
  let y7 := Byte.prepend.bit (Byte.bit.lowest &x8) &x7.
  let y6 := Byte.prepend.bit (Byte.bit.lowest &x7) &x6.
  let y5 := Byte.prepend.bit (Byte.bit.lowest &x6) &x5.
  let y4 := Byte.prepend.bit (Byte.bit.lowest &x5) &x4.
  let y3 := Byte.prepend.bit (Byte.bit.lowest &x4) &x3.
  let y2 := Byte.prepend.bit (Byte.bit.lowest &x3) &x2.
  let y1 := Byte.prepend.bit (Byte.bit.lowest &x2) &x1.
  let y0 := Byte.prepend.bit (Byte.bit.lowest &x1) &x0.
  let whole
    := Word.W128.introduction
         &x15 &x14 &x13 &x12 &x11 &x10 &x9 &x8 &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0
       in |- *.
  lemma same
    : halve.signed &whole
      = Word.W128.introduction
          (Byte.prepend.bit (Byte.bit.highest &x15) &x15)
          &y14 &y13 &y12 &y11 &y10 &y9 &y8 &y7 &y6 &y5 &y4 &y3 &y2 &y1 &y0.
  {
    simpl &whole in |- *.
    match &x15 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x14 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &x13 with | c7 c6 c5 c4 c3 c2 c1 c0 end.
    match &x12 with | d7 d6 d5 d4 d3 d2 d1 d0 end.
    match &x11 with | e7 e6 e5 e4 e3 e2 e1 e0 end.
    match &x10 with | f7 f6 f5 f4 f3 f2 f1 f0 end.
    match &x9 with | g7 g6 g5 g4 g3 g2 g1 g0 end.
    match &x8 with | h7 h6 h5 h4 h3 h2 h1 h0 end.
    match &x7 with | i7 i6 i5 i4 i3 i2 i1 i0 end.
    match &x6 with | j7 j6 j5 j4 j3 j2 j1 j0 end.
    match &x5 with | k7 k6 k5 k4 k3 k2 k1 k0 end.
    match &x4 with | l7 l6 l5 l4 l3 l2 l1 l0 end.
    match &x3 with | m7 m6 m5 m4 m3 m2 m1 m0 end.
    match &x2 with | n7 n6 n5 n4 n3 n2 n1 n0 end.
    match &x1 with | o7 o6 o5 o4 o3 o2 o1 o0 end.
    match &x0 with | p7 p6 p5 p4 p3 p2 p1 p0 end.
    quod idem est.
  }
  lemma halved
    : halve &whole
      = Word.W128.introduction
          (Byte.prepend.bit Bit.Zero &x15)
          &y14 &y13 &y12 &y11 &y10 &y9 &y8 &y7 &y6 &y5 &y4 &y3 &y2 &y1 &y0.
  {
    simpl &whole in |- *.
    match &x15 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
    match &x14 with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &x13 with | c7 c6 c5 c4 c3 c2 c1 c0 end.
    match &x12 with | d7 d6 d5 d4 d3 d2 d1 d0 end.
    match &x11 with | e7 e6 e5 e4 e3 e2 e1 e0 end.
    match &x10 with | f7 f6 f5 f4 f3 f2 f1 f0 end.
    match &x9 with | g7 g6 g5 g4 g3 g2 g1 g0 end.
    match &x8 with | h7 h6 h5 h4 h3 h2 h1 h0 end.
    match &x7 with | i7 i6 i5 i4 i3 i2 i1 i0 end.
    match &x6 with | j7 j6 j5 j4 j3 j2 j1 j0 end.
    match &x5 with | k7 k6 k5 k4 k3 k2 k1 k0 end.
    match &x4 with | l7 l6 l5 l4 l3 l2 l1 l0 end.
    match &x3 with | m7 m6 m5 m4 m3 m2 m1 m0 end.
    match &x2 with | n7 n6 n5 n4 n3 n2 n1 n0 end.
    match &x1 with | o7 o6 o5 o4 o3 o2 o1 o0 end.
    match &x0 with | p7 p6 p5 p4 p3 p2 p1 p0 end.
    quod idem est.
  }
  leibniz &same, &halved in |- *.
  lemma carried
    : forall (n : Nat0.Fast) (c : Nat0.Fast) (y : Byte) (t : Nat0.Fast),
        t = (n + c)%nat0_fast ->
        (Byte.append.nat0.fast t y = Byte.append.nat0.fast n y + c * Byte.modulus)%nat0_fast.
  {
    intros n c y t e.
    ipso (Byte.conversion.nat0.fast.appending.additivity.propagation &n &c &y &t &e).
  }
  let proof s15 := Byte.conversion.nat0.fast.prepending (Byte.bit.highest &x15) &x15.
  let proof s14 := &carried _ _ &y14 _ &s15.
  let proof s13 := &carried _ _ &y13 _ &s14.
  let proof s12 := &carried _ _ &y12 _ &s13.
  let proof s11 := &carried _ _ &y11 _ &s12.
  let proof s10 := &carried _ _ &y10 _ &s11.
  let proof s9 := &carried _ _ &y9 _ &s10.
  let proof s8 := &carried _ _ &y8 _ &s9.
  let proof s7 := &carried _ _ &y7 _ &s8.
  let proof s6 := &carried _ _ &y6 _ &s7.
  let proof s5 := &carried _ _ &y5 _ &s6.
  let proof s4 := &carried _ _ &y4 _ &s5.
  let proof s3 := &carried _ _ &y3 _ &s4.
  let proof s2 := &carried _ _ &y2 _ &s3.
  let proof s1 := &carried _ _ &y1 _ &s2.
  let proof s0 := &carried _ _ &y0 _ &s1.
  simpl &whole in |- *.
  match &x15 with | a7 a6 a5 a4 a3 a2 a1 a0 end.
  match &a7 with | | end; ipso &s0.
Qed.

End halving. (* Word.W128.Width.conversion.nat0.fast.halving *)

End fast. (* Word.W128.Width.conversion.nat0.fast *)

End nat0. (* Word.W128.Width.conversion.nat0 *)

End conversion. (* Word.W128.Width.conversion *)

Module rotation. (* Word.W128.Width.rotation *)

Module left. (* Word.W128.Width.rotation.left *)

(* Word.W128.Width.rotation.left.period *)
Definition period := Word.W128.rotation.left.period.
(* Word.W128.Width.rotation.left.inverse *)
Definition inverse := Word.W128.rotation.left.inverse.

End left. (* Word.W128.Width.rotation.left *)

Module right. (* Word.W128.Width.rotation.right *)

(* Word.W128.Width.rotation.right.period *)
Definition period := Word.W128.rotation.right.period.
(* Word.W128.Width.rotation.right.inverse *)
Definition inverse := Word.W128.rotation.right.inverse.

End right. (* Word.W128.Width.rotation.right *)

End rotation. (* Word.W128.Width.rotation *)

End Width. (* Word.W128.Width *)

Include Word.Laws Width.

#[global] Ltac2 Set PER_REFLEXIONEM.laws as known :=
  fun () => constr:(@Word.W128.equality.reflection) :: known ().

Instance W128_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End W128. (* Word.W128 *)

Abbreviation W128 := W128.T.

End Word. (* Word *)

Existing Instance Word.W128.W128_comparable.

Export (notations) Word.W128.

(* A quad word is written in hexadecimal, most significant digit first, and
 * prints back the same way, in thirty-two digits:
 * [0x000102030405060708090A0B0C0D0E0F%w128] has the most significant byte
 * [0x00] and the least significant [0x0F].
 *)
Number Notation Word.W128.T Word.W128.convert.from.numeral Word.W128.convert.into.numeral
  : principia_w128_scope.

Bind Scope principia_w128_scope with Word.W128.T.
