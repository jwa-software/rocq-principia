(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Coding.Machine.All.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Div.
From Principia Require Import Types.Typeclass.Implies.
From Principia Require Import Types.Typeclass.Modulo.
From Principia Require Import Types.Typeclass.Mul.
From Principia Require Import Types.Typeclass.Nand.
From Principia Require Import Types.Typeclass.Negate.
From Principia Require Import Types.Typeclass.Nimplies.
From Principia Require Import Types.Typeclass.Nor.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Or.
From Principia Require Import Types.Typeclass.Ordered.
From Principia Require Import Types.Typeclass.Pow.
From Principia Require Import Types.Typeclass.Sub.
From Principia Require Import Types.Typeclass.Xnor.
From Principia Require Import Types.Typeclass.Xor.

Example coding_machine_all_delivers_bit
  : Bit
  := 1.

Example coding_machine_all_delivers_bit_notation
  : forall (b1 : Bit) (b2 : Bit), (b1 \and b2)%bit = (b2 \and b1)%bit
  := Bit.Law.and.commutativity.

Example coding_machine_all_binds_bit_scope
  : Bit.convert.into.bool 1 = true
  := Identity.reflexivity _.

Example coding_machine_all_delivers_bit_and_idempotence
  : forall (b : Bit), (b \and b)%bit = b
  := Bit.Law.and.idempotence.

Example coding_machine_all_delivers_bit_or_idempotence
  : forall (b : Bit), (b \or b)%bit = b
  := Bit.Law.or.idempotence.

Example coding_machine_all_delivers_bit_words
  : (\not 1 \or 0 \and 1)%bit = 0%bit
    /\ (1 \nand 1)%bit = 0%bit /\ (0 \nor 0)%bit = 1%bit /\ (1 \xnor 0)%bit = 0%bit
    /\ (1 \implies 0)%bit = 0%bit /\ (1 \nimplies 0)%bit = 1%bit
    /\ (0 \implies 1 \implies 0)%bit = 1%bit
  := Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _.

Fail Example coding_machine_all_refuses_bit_words_on_bools
  : Bit
  := true \and false.

Example coding_machine_all_delivers_bit_not_by_itself
  : (\not) = Bit.not /\ (fun (f : Bit -> Bit) . f 1%bit) (\not) = 0%bit
  := Identity.reflexivity _ \conj Identity.reflexivity _.

Example coding_machine_all_delivers_bit_distinctness
  : ~ (0%bit = 1%bit) /\ ~ (1%bit = 0%bit)
  := Bit.Law.distinctness.

Example coding_machine_all_delivers_bit_equality_refutation
  : forall (b1 : Bit) (b2 : Bit), Bit.equal_to b1 b2 = false <-> b2 = (\not b1)%bit
  := Bit.Law.equality.refutation.

Example coding_machine_all_delivers_bit_conversion_retraction
  : forall (b : Bool), Bit.convert.into.bool (Bit.convert.from.bool b) = b
  := Bit.Law.conversion.retraction.

Example coding_machine_all_delivers_bit_conversion_section
  : forall (b : Bit), Bit.convert.from.bool (Bit.convert.into.bool b) = b
  := Bit.Law.conversion.section.

Example coding_machine_all_computes_bit_xor
  : (1 \xor 1)%bit = 0%bit
  := Identity.reflexivity 0%bit.

Example coding_machine_all_delivers_byte
  : Byte
  := Byte.Zero.

Example coding_machine_all_delivers_byte_notation
  : forall (x : Byte) (y : Byte), (x \and y)%byte = (y \and x)%byte
  := Byte.Law.and.commutativity.

Example coding_machine_all_binds_byte_scope
  : forall (x : Byte), Byte.not (\not x) = x
  := Byte.Law.not.involution.

Example coding_machine_all_delivers_byte_and_idempotence
  : forall (x : Byte), (x \and x)%byte = x
  := Byte.Law.and.idempotence.

Example coding_machine_all_delivers_byte_or_idempotence
  : forall (x : Byte), (x \or x)%byte = x
  := Byte.Law.or.idempotence.

Example coding_machine_all_computes_byte_gates
  : Byte.nand 0xF0 0x3C = 0xCF%byte /\ Byte.nor 0xF0 0x3C = 0x03%byte
    /\ Byte.xnor 0xF0 0x3C = 0x33%byte /\ Byte.implies 0xF0 0x3C = 0x3F%byte
    /\ Byte.nimplies 0xF0 0x3C = 0xC0%byte
  := Identity.reflexivity _ \conj Identity.reflexivity _ \conj Identity.reflexivity _
      \conj Identity.reflexivity _ \conj Identity.reflexivity _.

Example coding_machine_all_delivers_word_nand
  : forall (x : Word.W16) (y : Word.W16), Word.W16.nand x y = (\not (x \and y))%w16
  := Word.W16.Law.nand.specification.

Example coding_machine_all_delivers_w16_and_commutativity_rewriting
  : forall (x : Word.W16) (y : Word.W16), x \and y = y \and x.
Proof.
  intros x y.
  leibniz (Word.W16.Law.and.commutativity &x &y) in |- *.
  quod idem est.
Qed.

Example coding_machine_all_delivers_byte_rotation_inverse
  : forall (x : Byte) (k : Nat0.Fast), Word.W8.rotate.right (Word.W8.rotate.left x k) k = x
  := Word.W8.Law.rotation.left.inverse.

Example coding_machine_all_computes_byte_shift_right
  : Word.W8.shift.right (Byte.not Byte.Zero) 11%nat0_fast
      = Byte.introduction
          0 0 0 1 1 1 1 1
  := Identity.reflexivity _.

Example coding_machine_all_computes_byte_rotate_left
  : Word.W8.rotate.left
      (Byte.introduction
        1 0 0 0 0 0 0 1)
      1%nat0_fast
      = Byte.introduction
          0 0 0 0 0 0 1 1
  := Identity.reflexivity _.

Example coding_machine_all_computes_byte_modulus
  : Byte.modulus = 100000000%nat_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_byte_convert_into_nat0_fast
  : Byte.convert.into.nat0.fast
      (Byte.introduction
        1 0 1 0 0 1 0 1)
      = 10100101%nat0_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_byte_convert_from_nat0_fast
  : Byte.convert.from.nat0.fast 1110100101%nat0_fast
      = Byte.introduction
          1 0 1 0 0 1 0 1
  := Identity.reflexivity _.

Example coding_machine_all_computes_byte_append_nat0_fast
  : Byte.append.nat0.fast 11%nat0_fast
      (Byte.introduction
        1 0 1 0 0 1 0 1)
      = 1110100101%nat0_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_byte_split_nat0_fast
  : Byte.split.nat0.fast 1110100101%nat0_fast
      = ((Byte.introduction
          1 0 1 0 0 1 0 1) \product
        11%nat0_fast)
  := Identity.reflexivity _.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_boundedness
  : forall (x : Byte), (Byte.convert.into.nat0.fast x < Byte.modulus)%nat0_fast
  := Byte.Law.conversion.nat0.fast.boundedness.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_section
  : forall (x : Byte), Byte.convert.from.nat0.fast (Byte.convert.into.nat0.fast x) = x
  := Byte.Law.conversion.nat0.fast.section.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_reduction
  : forall (n : Nat0.Fast),
      Byte.convert.into.nat0.fast (Byte.convert.from.nat0.fast n) = (n %. Byte.modulus)%nat0_fast
  := Byte.Law.conversion.nat0.fast.reduction.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_appending
  : forall (n : Nat0.Fast) (x : Byte),
      Byte.append.nat0.fast n x
        = (n * (Byte.modulus : Nat0.Fast) + Byte.convert.into.nat0.fast x)%nat0_fast
  := Byte.Law.conversion.nat0.fast.appending.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_splitting
  : forall (n : Nat0.Fast),
      Byte.split.nat0.fast n
      = ((Byte.convert.from.nat0.fast n) \product (n /. Byte.modulus)%nat0_fast)
  := Byte.Law.conversion.nat0.fast.splitting.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_splitting_inversion_appending
  : forall (n : Nat0.Fast) (x : Byte),
      Byte.split.nat0.fast (Byte.append.nat0.fast n x) = (x \product n)
  := Byte.Law.conversion.nat0.fast.splitting.inversion.appending.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_appending_injectivity
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (y : Byte) (z : Byte),
      Byte.append.nat0.fast a y = Byte.append.nat0.fast b z -> a = b /\ y = z
  := Byte.Law.conversion.nat0.fast.appending.injectivity.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_boundedness_propagation
  : forall (m : Nat0.Fast) (k : Nat0.Fast) (x : Byte),
      (m < k -> Byte.append.nat0.fast m x < k * (Byte.modulus : Nat0.Fast))%nat0_fast
  := Byte.Law.conversion.nat0.fast.boundedness.propagation.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_reduction_propagation
  : forall (n : Nat0.Fast) (k : Nat.Fast),
      (Byte.append.nat0.fast
          ((\pi_2 (Byte.split.nat0.fast n)) %. k) (\pi_1 (Byte.split.nat0.fast n))
        = n %. (k * Byte.modulus)%nat_fast)%nat0_fast
  := Byte.Law.conversion.nat0.fast.reduction.propagation.

Example coding_machine_all_computes_byte_bit_highest
  : Byte.bit.highest 0x80%byte = Bit.One /\ Byte.bit.highest 0x7F%byte = Bit.Zero
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_byte_bit_lowest
  : Byte.bit.lowest 0x01%byte = Bit.One /\ Byte.bit.lowest 0xFE%byte = Bit.Zero
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_byte_append_bit
  : Byte.append.bit Bit.One 0x81%byte = 0x03%byte
  := Identity.reflexivity _.

Example coding_machine_all_computes_byte_prepend_bit
  : Byte.prepend.bit Bit.One 0x81%byte = 0xC0%byte
  := Identity.reflexivity _.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_appending_reduction
  : forall (r : Nat0.Fast) (k : Nat.Fast) (x : Byte),
      (Byte.append.nat0.fast (r %. k) x
        = Byte.append.nat0.fast r x %. (k * Byte.modulus)%nat_fast)%nat0_fast
  := Byte.Law.conversion.nat0.fast.appending.reduction.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_appending_doubling
  : forall (n : Nat0.Fast) (x : Byte) (c : Bit),
      Nat0.Fast.append.bit (Bit.convert.into.bool c) (Byte.append.nat0.fast n x)
      = Byte.append.nat0.fast
          (Nat0.Fast.append.bit (Bit.convert.into.bool (Byte.bit.highest x)) n)
          (Byte.append.bit c x)
  := Byte.Law.conversion.nat0.fast.appending.doubling.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_appending_halving
  : forall (n : Nat0.Fast) (x : Byte),
      Nat0.Fast.halve (Byte.append.nat0.fast n x)
      = Byte.append.nat0.fast
          (Nat0.Fast.halve n)
          (Byte.prepend.bit (Byte.bit.lowest (Byte.convert.from.nat0.fast n)) x)
  := Byte.Law.conversion.nat0.fast.appending.halving.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_doubling_propagation
  : forall (n : Nat0.Fast) (x : Byte) (c : Bit) (t : Nat0.Fast) (k : Nat.Fast),
      t = (Nat0.Fast.append.bit (Bit.convert.into.bool (Byte.bit.highest x)) n %. k)%nat0_fast ->
      Byte.append.nat0.fast t (Byte.append.bit c x)
      = (Nat0.Fast.append.bit (Bit.convert.into.bool c) (Byte.append.nat0.fast n x)
          %. (k * Byte.modulus)%nat_fast)%nat0_fast
  := Byte.Law.conversion.nat0.fast.doubling.propagation.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_halving_propagation
  : forall (n : Nat0.Fast) (y : Byte) (x : Byte) (t : Nat0.Fast),
      t = Nat0.Fast.halve (Byte.append.nat0.fast n y) ->
      Byte.append.nat0.fast t (Byte.prepend.bit (Byte.bit.lowest y) x)
      = Nat0.Fast.halve (Byte.append.nat0.fast (Byte.append.nat0.fast n y) x)
  := Byte.Law.conversion.nat0.fast.halving.propagation.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_highest_clear
  : forall (x : Byte),
      Byte.bit.highest x = Bit.Zero -> (Byte.convert.into.nat0.fast x < 10000000)%nat0_fast
  := Byte.Law.conversion.nat0.fast.highest.clear.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_highest_set
  : forall (x : Byte),
      Byte.bit.highest x = Bit.One -> (10000000 <= Byte.convert.into.nat0.fast x)%nat0_fast
  := Byte.Law.conversion.nat0.fast.highest.set.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_prepending
  : forall (c : Bit) (x : Byte),
      (Byte.convert.into.nat0.fast (Byte.prepend.bit c x)
        = Byte.convert.into.nat0.fast (Byte.prepend.bit Bit.Zero x)
          + Bit.convert.into.nat0.fast c * 10000000)%nat0_fast
  := Byte.Law.conversion.nat0.fast.prepending.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_appending_additivity
  : forall (n : Nat0.Fast) (c : Nat0.Fast) (x : Byte),
      (Byte.append.nat0.fast (n + c) x
        = Byte.append.nat0.fast n x + c * (Byte.modulus : Nat0.Fast))%nat0_fast
  := Byte.Law.conversion.nat0.fast.appending.additivity.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_appending_additivity_propagation
  : forall (n : Nat0.Fast) (c : Nat0.Fast) (x : Byte) (t : Nat0.Fast),
      t = (n + c)%nat0_fast ->
      (Byte.append.nat0.fast t x
        = Byte.append.nat0.fast n x + c * (Byte.modulus : Nat0.Fast))%nat0_fast
  := Byte.Law.conversion.nat0.fast.appending.additivity.propagation.

Example coding_machine_all_delivers_byte_conversion_nat0_fast_boundedness_lower_propagation
  : forall (m : Nat0.Fast) (k : Nat0.Fast) (x : Byte),
      (k <= m -> k * (Byte.modulus : Nat0.Fast) <= Byte.append.nat0.fast m x)%nat0_fast
  := Byte.Law.conversion.nat0.fast.boundedness.lower.propagation.

Example coding_machine_all_delivers_modular_remainder_identity
  : forall (n : Nat0.Fast) (d : Nat.Fast),
      (n < Nat0.Fast.Positive d)%nat0_fast -> (n %. d)%nat0_fast = n
  := Modular.Law.remainder.identity.

Example coding_machine_all_delivers_modular_divisor_positivity
  : forall (d : Nat.Fast), (0 < Nat0.Fast.Positive d)%nat0_fast
  := Modular.Law.divisor.positivity.

Example coding_machine_all_delivers_modular_sum_wrapping
  : forall (s : Nat0.Fast) (d : Nat.Fast),
      (s < Nat0.Fast.Positive d + Nat0.Fast.Positive d)%nat0_fast ->
      s
      = (Bit.convert.into.nat0.fast
          match (s <=> (Nat0.Fast.Positive d)) with
          | Comparison.Less    => 0%bit
          | Comparison.Equal   => 1%bit
          | Comparison.Greater => 1%bit
          end
        * Nat0.Fast.Positive d
        + s %. d)%nat0_fast
  := Modular.Law.sum.wrapping.

Example coding_machine_all_delivers_modular_difference_wrapping
  : forall (x : Nat0.Fast) (t : Nat0.Fast) (d : Nat.Fast),
      (x < Nat0.Fast.Positive d)%nat0_fast ->
      (t <= Nat0.Fast.Positive d)%nat0_fast ->
      (x
        + Bit.convert.into.nat0.fast
            match (x <=> t) with
            | Comparison.Less    => 1%bit
            | Comparison.Equal   => 0%bit
            | Comparison.Greater => 0%bit
            end
          * Nat0.Fast.Positive d
        = t + Nat0.Fast.sub.saturating (x + Nat0.Fast.Positive d) t %. d)%nat0_fast
  := Modular.Law.difference.wrapping.

Example coding_machine_all_delivers_modular_predecessor_specification
  : forall (d : Nat.Fast),
      (Nat0.Fast.sub.saturating (Nat0.Fast.Positive d) 1 < Nat0.Fast.Positive d
      /\ Nat0.Fast.sub.saturating (Nat0.Fast.Positive d) 1 + 1 = Nat0.Fast.Positive d)%nat0_fast
  := Modular.Law.predecessor.specification.

Example coding_machine_all_delivers_w8
  : Word.W8 = Byte
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w8_conversion_nat0_fast_section
  : forall (x : Word.W8), Word.W8.convert.from.nat0.fast (Word.W8.convert.into.nat0.fast x) = x
  := Word.W8.Law.conversion.nat0.fast.section.

Example coding_machine_all_computes_w8_double
  : Word.W8.double 0x81%byte = 0x02%byte
  := Identity.reflexivity _.

Example coding_machine_all_computes_w8_halve
  : Word.W8.halve 0x81%byte = 0x40%byte
  := Identity.reflexivity _.

Example coding_machine_all_computes_w8_shift_left
  : Word.W8.shift.left 0x0F%byte 100%nat0_fast = 0xF0%byte
    /\ Word.W8.shift.left 0xFF%byte 1000%nat0_fast = 0x00%byte
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_w8_shift_right
  : Word.W8.shift.right 0xFF%byte 11%nat0_fast = 0x1F%byte
    /\ Word.W8.shift.right 0xFF%byte 1000%nat0_fast = 0x00%byte
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_delivers_w8_modulus_specification
  : Nat0.Fast.Positive Word.W8.modulus
    = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive 1000%nat_fast)
  := Word.W8.Law.modulus.specification.

Example coding_machine_all_delivers_w8_conversion_nat0_fast_zero
  : Word.W8.convert.into.nat0.fast Word.W8.Zero = 0%nat0_fast
  := Word.W8.Law.conversion.nat0.fast.zero.

Example coding_machine_all_delivers_w8_conversion_nat0_fast_doubling
  : forall (x : Word.W8),
      (Word.W8.convert.into.nat0.fast (Word.W8.double x)
        = (10 * Word.W8.convert.into.nat0.fast x) %. Word.W8.modulus)%nat0_fast
  := Word.W8.Law.conversion.nat0.fast.doubling.

Example coding_machine_all_delivers_w8_conversion_nat0_fast_halving
  : forall (x : Word.W8),
      Word.W8.convert.into.nat0.fast (Word.W8.halve x)
      = Nat0.Fast.halve (Word.W8.convert.into.nat0.fast x)
  := Word.W8.Law.conversion.nat0.fast.halving.

Example coding_machine_all_delivers_w8_conversion_nat0_fast_shifting_left
  : forall (x : Word.W8) (k : Nat0.Fast),
      (Word.W8.convert.into.nat0.fast (Word.W8.shift.left x k)
        = Nat0.Fast.shift.left (Word.W8.convert.into.nat0.fast x) k %. Word.W8.modulus)%nat0_fast
  := Word.W8.Law.conversion.nat0.fast.shifting.left.

Example coding_machine_all_delivers_w8_conversion_nat0_fast_shifting_right
  : forall (x : Word.W8) (k : Nat0.Fast),
      Word.W8.convert.into.nat0.fast (Word.W8.shift.right x k)
      = Nat0.Fast.shift.right (Word.W8.convert.into.nat0.fast x) k
  := Word.W8.Law.conversion.nat0.fast.shifting.right.

Example coding_machine_all_computes_w8_bit_highest
  : Word.W8.bit.highest 0x80%byte = Bit.One /\ Word.W8.bit.highest 0x7F%byte = Bit.Zero
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_w8_halve_signed
  : Word.W8.halve.signed 0x81%byte = 0xC0%byte /\ Word.W8.halve.signed 0x41%byte = 0x20%byte
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_w8_shift_right_signed
  : Word.W8.shift.right.signed 0x90%byte 11%nat0_fast = 0xF2%byte
    /\ Word.W8.shift.right.signed 0x90%byte 1000%nat0_fast = 0xFF%byte
    /\ Word.W8.shift.right.signed 0x70%byte 1000%nat0_fast = 0x00%byte
  := Conjunction.introduction (Identity.reflexivity _)
      (Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _)).

Example coding_machine_all_delivers_w8_conversion_nat0_fast_highest_clear
  : forall (x : Word.W8),
      Word.W8.bit.highest x = Bit.Zero ->
      (Word.W8.convert.into.nat0.fast x
        < Nat0.Fast.halve (Nat0.Fast.Positive Word.W8.modulus))%nat0_fast
  := Word.W8.Law.conversion.nat0.fast.highest.clear.

Example coding_machine_all_delivers_w8_conversion_nat0_fast_highest_set
  : forall (x : Word.W8),
      Word.W8.bit.highest x = Bit.One ->
      (Nat0.Fast.halve (Nat0.Fast.Positive Word.W8.modulus)
        <= Word.W8.convert.into.nat0.fast x)%nat0_fast
  := Word.W8.Law.conversion.nat0.fast.highest.set.

Example coding_machine_all_delivers_w8_conversion_nat0_fast_halving_signed
  : forall (x : Word.W8),
      (Word.W8.convert.into.nat0.fast (Word.W8.halve.signed x)
        = Nat0.Fast.halve (Word.W8.convert.into.nat0.fast x)
          + Bit.convert.into.nat0.fast (Word.W8.bit.highest x)
            * Nat0.Fast.halve (Nat0.Fast.Positive Word.W8.modulus))%nat0_fast
  := Word.W8.Law.conversion.nat0.fast.halving.signed.

Example coding_machine_all_computes_w16_convert_into_nat0_fast
  : Word.W16.convert.into.nat0.fast 0x0102%w16 = 100000010%nat0_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_w16_convert_from_nat0_fast
  : Word.W16.convert.from.nat0.fast 10000000100000010%nat0_fast = 0x0102%w16
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w16_conversion_nat0_fast_boundedness
  : forall (x : Word.W16), (Word.W16.convert.into.nat0.fast x < Word.W16.modulus)%nat0_fast
  := Word.W16.Law.conversion.nat0.fast.boundedness.

Example coding_machine_all_delivers_w16_conversion_nat0_fast_reduction
  : forall (n : Nat0.Fast),
      Word.W16.convert.into.nat0.fast (Word.W16.convert.from.nat0.fast n)
      = (n %. Word.W16.modulus)%nat0_fast
  := Word.W16.Law.conversion.nat0.fast.reduction.

Example coding_machine_all_delivers_w16_conversion_nat0_fast_section
  : forall (x : Word.W16),
      Word.W16.convert.from.nat0.fast (Word.W16.convert.into.nat0.fast x) = x
  := Word.W16.Law.conversion.nat0.fast.section.

Example coding_machine_all_computes_w16_double
  : Word.W16.double 0x8081%w16 = 0x0102%w16
  := Identity.reflexivity _.

Example coding_machine_all_computes_w16_halve
  : Word.W16.halve 0x8101%w16 = 0x4080%w16
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w16_modulus_specification
  : Nat0.Fast.Positive Word.W16.modulus
    = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive 10000%nat_fast)
  := Word.W16.Law.modulus.specification.

Example coding_machine_all_delivers_w16_conversion_nat0_fast_zero
  : Word.W16.convert.into.nat0.fast Word.W16.Zero = 0%nat0_fast
  := Word.W16.Law.conversion.nat0.fast.zero.

Example coding_machine_all_delivers_w16_conversion_nat0_fast_doubling
  : forall (x : Word.W16),
      (Word.W16.convert.into.nat0.fast (Word.W16.double x)
        = (10 * Word.W16.convert.into.nat0.fast x) %. Word.W16.modulus)%nat0_fast
  := Word.W16.Law.conversion.nat0.fast.doubling.

Example coding_machine_all_delivers_w16_conversion_nat0_fast_halving
  : forall (x : Word.W16),
      Word.W16.convert.into.nat0.fast (Word.W16.halve x)
      = Nat0.Fast.halve (Word.W16.convert.into.nat0.fast x)
  := Word.W16.Law.conversion.nat0.fast.halving.

Example coding_machine_all_delivers_w16_conversion_nat0_fast_shifting_left
  : forall (x : Word.W16) (k : Nat0.Fast),
      (Word.W16.convert.into.nat0.fast (Word.W16.shift.left x k)
        = Nat0.Fast.shift.left (Word.W16.convert.into.nat0.fast x) k
          %. Word.W16.modulus)%nat0_fast
  := Word.W16.Law.conversion.nat0.fast.shifting.left.

Example coding_machine_all_delivers_w16_conversion_nat0_fast_shifting_right
  : forall (x : Word.W16) (k : Nat0.Fast),
      Word.W16.convert.into.nat0.fast (Word.W16.shift.right x k)
      = Nat0.Fast.shift.right (Word.W16.convert.into.nat0.fast x) k
  := Word.W16.Law.conversion.nat0.fast.shifting.right.

Example coding_machine_all_computes_w16_bit_highest
  : Word.W16.bit.highest 0x8000%w16 = Bit.One /\ Word.W16.bit.highest 0x7FFF%w16 = Bit.Zero
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_w16_halve_signed
  : Word.W16.halve.signed 0x8101%w16 = 0xC080%w16
    /\ Word.W16.halve.signed 0x4101%w16 = 0x2080%w16
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_w16_shift_right_signed
  : Word.W16.shift.right.signed 0x9000%w16 101%nat0_fast = 0xFC80%w16
    /\ Word.W16.shift.right.signed 0x9000%w16 10000%nat0_fast = 0xFFFF%w16
    /\ Word.W16.shift.right.signed 0x7000%w16 10000%nat0_fast = 0x0000%w16
  := Conjunction.introduction (Identity.reflexivity _)
      (Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _)).

Example coding_machine_all_delivers_w16_conversion_nat0_fast_highest_clear
  : forall (x : Word.W16),
      Word.W16.bit.highest x = Bit.Zero ->
      (Word.W16.convert.into.nat0.fast x
        < Nat0.Fast.halve (Nat0.Fast.Positive Word.W16.modulus))%nat0_fast
  := Word.W16.Law.conversion.nat0.fast.highest.clear.

Example coding_machine_all_delivers_w16_conversion_nat0_fast_highest_set
  : forall (x : Word.W16),
      Word.W16.bit.highest x = Bit.One ->
      (Nat0.Fast.halve (Nat0.Fast.Positive Word.W16.modulus)
        <= Word.W16.convert.into.nat0.fast x)%nat0_fast
  := Word.W16.Law.conversion.nat0.fast.highest.set.

Example coding_machine_all_delivers_w16_conversion_nat0_fast_halving_signed
  : forall (x : Word.W16),
      (Word.W16.convert.into.nat0.fast (Word.W16.halve.signed x)
        = Nat0.Fast.halve (Word.W16.convert.into.nat0.fast x)
          + Bit.convert.into.nat0.fast (Word.W16.bit.highest x)
            * Nat0.Fast.halve (Nat0.Fast.Positive Word.W16.modulus))%nat0_fast
  := Word.W16.Law.conversion.nat0.fast.halving.signed.

Example coding_machine_all_computes_w32_convert_into_nat0_fast
  : Word.W32.convert.into.nat0.fast 0x00000102%w32 = 100000010%nat0_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_w32_convert_from_nat0_fast
  : Word.W32.convert.from.nat0.fast 100000010%nat0_fast = 0x00000102%w32
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w32_conversion_nat0_fast_boundedness
  : forall (x : Word.W32), (Word.W32.convert.into.nat0.fast x < Word.W32.modulus)%nat0_fast
  := Word.W32.Law.conversion.nat0.fast.boundedness.

Example coding_machine_all_delivers_w32_conversion_nat0_fast_reduction
  : forall (n : Nat0.Fast),
      Word.W32.convert.into.nat0.fast (Word.W32.convert.from.nat0.fast n)
      = (n %. Word.W32.modulus)%nat0_fast
  := Word.W32.Law.conversion.nat0.fast.reduction.

Example coding_machine_all_delivers_w32_conversion_nat0_fast_section
  : forall (x : Word.W32),
      Word.W32.convert.from.nat0.fast (Word.W32.convert.into.nat0.fast x) = x
  := Word.W32.Law.conversion.nat0.fast.section.

Example coding_machine_all_computes_w32_double
  : Word.W32.double 0x80808081%w32 = 0x01010102%w32
  := Identity.reflexivity _.

Example coding_machine_all_computes_w32_halve
  : Word.W32.halve 0x81010101%w32 = 0x40808080%w32
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w32_modulus_specification
  : Nat0.Fast.Positive Word.W32.modulus
    = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive 100000%nat_fast)
  := Word.W32.Law.modulus.specification.

Example coding_machine_all_delivers_w32_conversion_nat0_fast_zero
  : Word.W32.convert.into.nat0.fast Word.W32.Zero = 0%nat0_fast
  := Word.W32.Law.conversion.nat0.fast.zero.

Example coding_machine_all_delivers_w32_conversion_nat0_fast_doubling
  : forall (x : Word.W32),
      (Word.W32.convert.into.nat0.fast (Word.W32.double x)
        = (10 * Word.W32.convert.into.nat0.fast x) %. Word.W32.modulus)%nat0_fast
  := Word.W32.Law.conversion.nat0.fast.doubling.

Example coding_machine_all_delivers_w32_conversion_nat0_fast_halving
  : forall (x : Word.W32),
      Word.W32.convert.into.nat0.fast (Word.W32.halve x)
      = Nat0.Fast.halve (Word.W32.convert.into.nat0.fast x)
  := Word.W32.Law.conversion.nat0.fast.halving.

Example coding_machine_all_delivers_w32_conversion_nat0_fast_shifting_left
  : forall (x : Word.W32) (k : Nat0.Fast),
      (Word.W32.convert.into.nat0.fast (Word.W32.shift.left x k)
        = Nat0.Fast.shift.left (Word.W32.convert.into.nat0.fast x) k
          %. Word.W32.modulus)%nat0_fast
  := Word.W32.Law.conversion.nat0.fast.shifting.left.

Example coding_machine_all_delivers_w32_conversion_nat0_fast_shifting_right
  : forall (x : Word.W32) (k : Nat0.Fast),
      Word.W32.convert.into.nat0.fast (Word.W32.shift.right x k)
      = Nat0.Fast.shift.right (Word.W32.convert.into.nat0.fast x) k
  := Word.W32.Law.conversion.nat0.fast.shifting.right.

Example coding_machine_all_computes_w32_bit_highest
  : Word.W32.bit.highest 0x80000000%w32 = Bit.One
    /\ Word.W32.bit.highest 0x7FFFFFFF%w32 = Bit.Zero
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_w32_halve_signed
  : Word.W32.halve.signed 0x81010101%w32 = 0xC0808080%w32
    /\ Word.W32.halve.signed 0x41010101%w32 = 0x20808080%w32
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_w32_shift_right_signed
  : Word.W32.shift.right.signed 0x90000000%w32 1001%nat0_fast = 0xFFC80000%w32
    /\ Word.W32.shift.right.signed 0x90000000%w32 100000%nat0_fast = 0xFFFFFFFF%w32
    /\ Word.W32.shift.right.signed 0x70000000%w32 100000%nat0_fast = 0x00000000%w32
  := Conjunction.introduction (Identity.reflexivity _)
      (Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _)).

Example coding_machine_all_delivers_w32_conversion_nat0_fast_highest_clear
  : forall (x : Word.W32),
      Word.W32.bit.highest x = Bit.Zero ->
      (Word.W32.convert.into.nat0.fast x
        < Nat0.Fast.halve (Nat0.Fast.Positive Word.W32.modulus))%nat0_fast
  := Word.W32.Law.conversion.nat0.fast.highest.clear.

Example coding_machine_all_delivers_w32_conversion_nat0_fast_highest_set
  : forall (x : Word.W32),
      Word.W32.bit.highest x = Bit.One ->
      (Nat0.Fast.halve (Nat0.Fast.Positive Word.W32.modulus)
        <= Word.W32.convert.into.nat0.fast x)%nat0_fast
  := Word.W32.Law.conversion.nat0.fast.highest.set.

Example coding_machine_all_delivers_w32_conversion_nat0_fast_halving_signed
  : forall (x : Word.W32),
      (Word.W32.convert.into.nat0.fast (Word.W32.halve.signed x)
        = Nat0.Fast.halve (Word.W32.convert.into.nat0.fast x)
          + Bit.convert.into.nat0.fast (Word.W32.bit.highest x)
            * Nat0.Fast.halve (Nat0.Fast.Positive Word.W32.modulus))%nat0_fast
  := Word.W32.Law.conversion.nat0.fast.halving.signed.

Example coding_machine_all_computes_w64_convert_into_nat0_fast
  : Word.W64.convert.into.nat0.fast 0x0000000000000102%w64 = 100000010%nat0_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_w64_convert_from_nat0_fast
  : Word.W64.convert.from.nat0.fast 100000010%nat0_fast = 0x0000000000000102%w64
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w64_conversion_nat0_fast_boundedness
  : forall (x : Word.W64), (Word.W64.convert.into.nat0.fast x < Word.W64.modulus)%nat0_fast
  := Word.W64.Law.conversion.nat0.fast.boundedness.

Example coding_machine_all_delivers_w64_conversion_nat0_fast_reduction
  : forall (n : Nat0.Fast),
      Word.W64.convert.into.nat0.fast (Word.W64.convert.from.nat0.fast n)
      = (n %. Word.W64.modulus)%nat0_fast
  := Word.W64.Law.conversion.nat0.fast.reduction.

Example coding_machine_all_delivers_w64_conversion_nat0_fast_section
  : forall (x : Word.W64),
      Word.W64.convert.from.nat0.fast (Word.W64.convert.into.nat0.fast x) = x
  := Word.W64.Law.conversion.nat0.fast.section.

Example coding_machine_all_computes_w64_double
  : Word.W64.double 0x8080808080808081%w64 = 0x0101010101010102%w64
  := Identity.reflexivity _.

Example coding_machine_all_computes_w64_halve
  : Word.W64.halve 0x8101010101010101%w64 = 0x4080808080808080%w64
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w64_modulus_specification
  : Nat0.Fast.Positive Word.W64.modulus
    = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive 1000000%nat_fast)
  := Word.W64.Law.modulus.specification.

Example coding_machine_all_delivers_w64_conversion_nat0_fast_zero
  : Word.W64.convert.into.nat0.fast Word.W64.Zero = 0%nat0_fast
  := Word.W64.Law.conversion.nat0.fast.zero.

Example coding_machine_all_delivers_w64_conversion_nat0_fast_doubling
  : forall (x : Word.W64),
      (Word.W64.convert.into.nat0.fast (Word.W64.double x)
        = (10 * Word.W64.convert.into.nat0.fast x) %. Word.W64.modulus)%nat0_fast
  := Word.W64.Law.conversion.nat0.fast.doubling.

Example coding_machine_all_delivers_w64_conversion_nat0_fast_halving
  : forall (x : Word.W64),
      Word.W64.convert.into.nat0.fast (Word.W64.halve x)
      = Nat0.Fast.halve (Word.W64.convert.into.nat0.fast x)
  := Word.W64.Law.conversion.nat0.fast.halving.

Example coding_machine_all_delivers_w64_conversion_nat0_fast_shifting_left
  : forall (x : Word.W64) (k : Nat0.Fast),
      (Word.W64.convert.into.nat0.fast (Word.W64.shift.left x k)
        = Nat0.Fast.shift.left (Word.W64.convert.into.nat0.fast x) k
          %. Word.W64.modulus)%nat0_fast
  := Word.W64.Law.conversion.nat0.fast.shifting.left.

Example coding_machine_all_delivers_w64_conversion_nat0_fast_shifting_right
  : forall (x : Word.W64) (k : Nat0.Fast),
      Word.W64.convert.into.nat0.fast (Word.W64.shift.right x k)
      = Nat0.Fast.shift.right (Word.W64.convert.into.nat0.fast x) k
  := Word.W64.Law.conversion.nat0.fast.shifting.right.

Example coding_machine_all_computes_w64_bit_highest
  : Word.W64.bit.highest 0x8000000000000000%w64 = Bit.One
    /\ Word.W64.bit.highest 0x7FFFFFFFFFFFFFFF%w64 = Bit.Zero
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_w64_halve_signed
  : Word.W64.halve.signed 0x8101010101010101%w64 = 0xC080808080808080%w64
    /\ Word.W64.halve.signed 0x4101010101010101%w64 = 0x2080808080808080%w64
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_w64_shift_right_signed
  : Word.W64.shift.right.signed 0x9000000000000000%w64 10001%nat0_fast
    = 0xFFFFC80000000000%w64
    /\ Word.W64.shift.right.signed 0x9000000000000000%w64 1000000%nat0_fast
        = 0xFFFFFFFFFFFFFFFF%w64
    /\ Word.W64.shift.right.signed 0x7000000000000000%w64 1000000%nat0_fast
        = 0x0000000000000000%w64
  := Conjunction.introduction (Identity.reflexivity _)
      (Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _)).

Example coding_machine_all_delivers_w64_conversion_nat0_fast_highest_clear
  : forall (x : Word.W64),
      Word.W64.bit.highest x = Bit.Zero ->
      (Word.W64.convert.into.nat0.fast x
        < Nat0.Fast.halve (Nat0.Fast.Positive Word.W64.modulus))%nat0_fast
  := Word.W64.Law.conversion.nat0.fast.highest.clear.

Example coding_machine_all_delivers_w64_conversion_nat0_fast_highest_set
  : forall (x : Word.W64),
      Word.W64.bit.highest x = Bit.One ->
      (Nat0.Fast.halve (Nat0.Fast.Positive Word.W64.modulus)
        <= Word.W64.convert.into.nat0.fast x)%nat0_fast
  := Word.W64.Law.conversion.nat0.fast.highest.set.

Example coding_machine_all_delivers_w64_conversion_nat0_fast_halving_signed
  : forall (x : Word.W64),
      (Word.W64.convert.into.nat0.fast (Word.W64.halve.signed x)
        = Nat0.Fast.halve (Word.W64.convert.into.nat0.fast x)
          + Bit.convert.into.nat0.fast (Word.W64.bit.highest x)
            * Nat0.Fast.halve (Nat0.Fast.Positive Word.W64.modulus))%nat0_fast
  := Word.W64.Law.conversion.nat0.fast.halving.signed.

Example coding_machine_all_computes_w128_convert_into_nat0_fast
  : Word.W128.convert.into.nat0.fast 0x00000000000000000000000000000102%w128
      = 100000010%nat0_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_w128_convert_from_nat0_fast
  : Word.W128.convert.from.nat0.fast 100000010%nat0_fast
      = 0x00000000000000000000000000000102%w128
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w128_conversion_nat0_fast_boundedness
  : forall (x : Word.W128),
      (Word.W128.convert.into.nat0.fast x < Word.W128.modulus)%nat0_fast
  := Word.W128.Law.conversion.nat0.fast.boundedness.

Example coding_machine_all_delivers_w128_conversion_nat0_fast_reduction
  : forall (n : Nat0.Fast),
      Word.W128.convert.into.nat0.fast (Word.W128.convert.from.nat0.fast n)
      = (n %. Word.W128.modulus)%nat0_fast
  := Word.W128.Law.conversion.nat0.fast.reduction.

Example coding_machine_all_delivers_w128_conversion_nat0_fast_section
  : forall (x : Word.W128),
      Word.W128.convert.from.nat0.fast (Word.W128.convert.into.nat0.fast x) = x
  := Word.W128.Law.conversion.nat0.fast.section.

Example coding_machine_all_computes_w128_double
  : Word.W128.double 0x80808080808080808080808080808081%w128
    = 0x01010101010101010101010101010102%w128
  := Identity.reflexivity _.

Example coding_machine_all_computes_w128_halve
  : Word.W128.halve 0x81010101010101010101010101010101%w128
    = 0x40808080808080808080808080808080%w128
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w128_modulus_specification
  : Nat0.Fast.Positive Word.W128.modulus
    = Nat0.Fast.shift.left 1%nat0_fast (Nat0.Fast.Positive 10000000%nat_fast)
  := Word.W128.Law.modulus.specification.

Example coding_machine_all_delivers_w128_conversion_nat0_fast_zero
  : Word.W128.convert.into.nat0.fast Word.W128.Zero = 0%nat0_fast
  := Word.W128.Law.conversion.nat0.fast.zero.

Example coding_machine_all_delivers_w128_conversion_nat0_fast_doubling
  : forall (x : Word.W128),
      (Word.W128.convert.into.nat0.fast (Word.W128.double x)
        = (10 * Word.W128.convert.into.nat0.fast x) %. Word.W128.modulus)%nat0_fast
  := Word.W128.Law.conversion.nat0.fast.doubling.

Example coding_machine_all_delivers_w128_conversion_nat0_fast_halving
  : forall (x : Word.W128),
      Word.W128.convert.into.nat0.fast (Word.W128.halve x)
      = Nat0.Fast.halve (Word.W128.convert.into.nat0.fast x)
  := Word.W128.Law.conversion.nat0.fast.halving.

Example coding_machine_all_delivers_w128_conversion_nat0_fast_shifting_left
  : forall (x : Word.W128) (k : Nat0.Fast),
      (Word.W128.convert.into.nat0.fast (Word.W128.shift.left x k)
        = Nat0.Fast.shift.left (Word.W128.convert.into.nat0.fast x) k
          %. Word.W128.modulus)%nat0_fast
  := Word.W128.Law.conversion.nat0.fast.shifting.left.

Example coding_machine_all_delivers_w128_conversion_nat0_fast_shifting_right
  : forall (x : Word.W128) (k : Nat0.Fast),
      Word.W128.convert.into.nat0.fast (Word.W128.shift.right x k)
      = Nat0.Fast.shift.right (Word.W128.convert.into.nat0.fast x) k
  := Word.W128.Law.conversion.nat0.fast.shifting.right.

Example coding_machine_all_computes_w128_bit_highest
  : Word.W128.bit.highest 0x80000000000000000000000000000000%w128 = Bit.One
    /\ Word.W128.bit.highest 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF%w128 = Bit.Zero
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_w128_halve_signed
  : Word.W128.halve.signed 0x81010101010101010101010101010101%w128
    = 0xC0808080808080808080808080808080%w128
    /\ Word.W128.halve.signed 0x41010101010101010101010101010101%w128
        = 0x20808080808080808080808080808080%w128
  := Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _).

Example coding_machine_all_computes_w128_shift_right_signed
  : Word.W128.shift.right.signed 0x90000000000000000000000000000000%w128 100001%nat0_fast
    = 0xFFFFFFFFC80000000000000000000000%w128
    /\ Word.W128.shift.right.signed 0x90000000000000000000000000000000%w128
        10000000%nat0_fast
        = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF%w128
    /\ Word.W128.shift.right.signed 0x70000000000000000000000000000000%w128
        10000000%nat0_fast
        = 0x00000000000000000000000000000000%w128
  := Conjunction.introduction (Identity.reflexivity _)
      (Conjunction.introduction (Identity.reflexivity _) (Identity.reflexivity _)).

Example coding_machine_all_delivers_w128_conversion_nat0_fast_highest_clear
  : forall (x : Word.W128),
      Word.W128.bit.highest x = Bit.Zero ->
      (Word.W128.convert.into.nat0.fast x
        < Nat0.Fast.halve (Nat0.Fast.Positive Word.W128.modulus))%nat0_fast
  := Word.W128.Law.conversion.nat0.fast.highest.clear.

Example coding_machine_all_delivers_w128_conversion_nat0_fast_highest_set
  : forall (x : Word.W128),
      Word.W128.bit.highest x = Bit.One ->
      (Nat0.Fast.halve (Nat0.Fast.Positive Word.W128.modulus)
        <= Word.W128.convert.into.nat0.fast x)%nat0_fast
  := Word.W128.Law.conversion.nat0.fast.highest.set.

Example coding_machine_all_delivers_w128_conversion_nat0_fast_halving_signed
  : forall (x : Word.W128),
      (Word.W128.convert.into.nat0.fast (Word.W128.halve.signed x)
        = Nat0.Fast.halve (Word.W128.convert.into.nat0.fast x)
          + Bit.convert.into.nat0.fast (Word.W128.bit.highest x)
            * Nat0.Fast.halve (Nat0.Fast.Positive Word.W128.modulus))%nat0_fast
  := Word.W128.Law.conversion.nat0.fast.halving.signed.

Example coding_machine_all_delivers_bit_binary_carry
  : forall (carry : Bit) (a : Bit) (b : Bit),
      (Bit.convert.into.nat0.fast carry + Bit.convert.into.nat0.fast a
        + Bit.convert.into.nat0.fast b
        = 10 * Bit.convert.into.nat0.fast (\pi_1 (Bit.add.with'.carry carry a b))
          + Bit.convert.into.nat0.fast (\pi_2 (Bit.add.with'.carry carry a b)))%nat0_fast
  := Bit.Law.conversion.binary.carry.

Example coding_machine_all_delivers_u8
  : U8
  := U8.One.

Example coding_machine_all_computes_u8_modulus
  : U8.modulus = 100000000%nat_fast
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u8_carry
  : forall (carry : Bit) (x : U8) (y : U8),
      (Bit.convert.into.nat0.fast carry + (x : Nat0.Fast) + (y : Nat0.Fast)
        = (U8.modulus : Nat0.Fast)
          * Bit.convert.into.nat0.fast (\pi_1 (U8.add.with'.carry carry x y))
          + (\pi_2 (U8.add.with'.carry carry x y) : Nat0.Fast))%nat0_fast
  := U8.Law.conversion.carry.

Example coding_machine_all_delivers_u8_addition
  : forall (x : U8) (y : U8),
      (U8.convert.into.nat0.fast (x + y)%u8
        = ((x : Nat0.Fast) + (y : Nat0.Fast)) %.U8.modulus)%nat0_fast
  := U8.Law.conversion.addition.

Example coding_machine_all_delivers_u8_multiplication
  : forall (x : U8) (y : U8),
      (U8.convert.into.nat0.fast (x * y)%u8
        = ((x : Nat0.Fast) * (y : Nat0.Fast)) %.U8.modulus)%nat0_fast
  := U8.Law.conversion.multiplication.

Example coding_machine_all_delivers_u8_negation
  : forall (x : U8),
      (((((- x)%u8 : U8) : Nat0.Fast) + (x : Nat0.Fast)) %. U8.modulus = 0)%nat0_fast
  := U8.Law.conversion.negation.

Example coding_machine_all_delivers_u8_left_shift
  : forall (x : U8) (k : Nat0.Fast),
      (U8.convert.into.nat0.fast (U8.shift.left x k)
        = Nat0.Fast.shift.left x k %. U8.modulus)%nat0_fast
  := U8.Law.conversion.shifting.left.

Example coding_machine_all_delivers_u8_right_shift
  : forall (x : U8) (k : Nat0.Fast),
      U8.convert.into.nat0.fast (U8.shift.right x k) = Nat0.Fast.shift.right x k
  := U8.Law.conversion.shifting.right.

Example coding_machine_all_delivers_u8_section
  : forall (x : U8), U8.convert.from.nat0.fast (U8.convert.into.nat0.fast x) = x
  := U8.Law.conversion.section.

Example coding_machine_all_computes_u8_value
  : U8.convert.into.nat0.fast 200%u8 = 11001000%nat0_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_u8_convert_into_bin_signed
  : U8.convert.into.bin.signed 200%u8 = 11001000%b
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u8_distributivity
  : forall (x : U8) (y : U8) (z : U8),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%u8
  := U8.Law.multiplication.distributivity.over.addition.

Example coding_machine_all_computes_u8_reduction
  : U8.convert.into.nat0.fast (U8.convert.from.nat0.fast 100101100%nat0_fast) = 101100%nat0_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_u8_multiplication
  : U8.convert.into.nat0.fast (20 * 13)%u8 = 100%nat0_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_u8_negation
  : (- U8.One = 255)%u8
  := Identity.reflexivity _.

Example coding_machine_all_computes_u8_carry_out
  : (\pi_1 (U8.add.with'.carry 0 255 1)) = 1%bit
  := Identity.reflexivity _.

Example coding_machine_all_computes_u8_comparison
  : (0%u8 <=> 1%u8) = Comparison.Less
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u8_division
  : forall (x : U8) (y : U8) (d : Nat.Fast),
      U8.convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map U8.convert.into.nat0.fast (x /. y)%u8 = Some ((x : Nat0.Fast) /. d)%nat0_fast
  := U8.Law.conversion.division.

Example coding_machine_all_delivers_u8_modulo
  : forall (x : U8) (y : U8) (d : Nat.Fast),
      U8.convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map U8.convert.into.nat0.fast (x %. y)%u8 = Some ((x : Nat0.Fast) %. d)%nat0_fast
  := U8.Law.conversion.modulo.

Example coding_machine_all_delivers_u8_division_dividend_reconstruction
  : forall (x : U8) (y : U8) (q : U8) (r : U8),
      (x /. y)%u8 = Some q -> (x %. y)%u8 = Some r -> ((q * y) + r)%u8 = x
  := U8.Law.division.dividend.reconstruction.

Example coding_machine_all_delivers_u8_bin_signed_section
  : forall (x : U8), U8.convert.from.bin.signed (U8.convert.into.bin.signed x) = x
  := U8.Law.conversion.bin.signed.section.

Example coding_machine_all_computes_u8_division
  : (200 /. 7)%u8 = Some 28%u8
  := Identity.reflexivity _.

Example coding_machine_all_computes_u8_modulo
  : (200 %. 7)%u8 = Some 4%u8
  := Identity.reflexivity _.

Example coding_machine_all_computes_u8_division_by_zero
  : (200 /. 0)%u8 = None
  := Identity.reflexivity _.

Example coding_machine_all_computes_u8_convert_from_bin_signed
  : U8.convert.from.bin.signed (-1)%b = 255%u8
  := Identity.reflexivity _.

Example coding_machine_all_reads_bit_literal
  : (\xor) 1%bit 1%bit = 0%bit
  := Identity.reflexivity _.

Fail Example coding_machine_all_refuses_bit_literal_two
  : Bit
  := 2%bit.

Example coding_machine_all_reads_byte_literal
  : 0xFF%byte = Byte.not Byte.Zero
  := Identity.reflexivity _.

Example coding_machine_all_reads_byte_literal_zero
  : 0x0%byte = Byte.Zero
  := Identity.reflexivity _.

Example coding_machine_all_reads_byte_literal_leading_zeros
  : 0x00F0%byte = Word.W8.shift.left 0x0F 100%nat0_fast
  := Identity.reflexivity _.

Fail Example coding_machine_all_refuses_byte_literal_decimal
  : Byte
  := 200%byte.

Fail Example coding_machine_all_refuses_byte_literal_large
  : Byte
  := 0x1FF%byte.

Example coding_machine_all_reads_u8_literal
  : U8.convert.into.nat0.fast 200%u8 = 200%nat0_fast_decimal
  := Identity.reflexivity _.

Example coding_machine_all_reads_u8_literal_hexadecimal
  : 0xFF%u8 = U8.introduction (Byte.not Byte.Zero)
  := Identity.reflexivity _.

Example coding_machine_all_reads_u8_literal_arithmetic
  : (100 + 200 = 44)%u8
  := Identity.reflexivity _.

Fail Example coding_machine_all_refuses_u8_literal_large
  : U8
  := 256%u8.

Fail Example coding_machine_all_refuses_u8_literal_long
  : U8
  := 99999999999999999999%u8.

Example coding_machine_all_delivers_u8_bits_retraction
  : forall (b : Byte), U8.convert.into.bits (U8.convert.from.bits b) = b
  := U8.Law.conversion.bits.retraction.

Example coding_machine_all_delivers_u8_bits_section
  : forall (x : U8), U8.convert.from.bits (U8.convert.into.bits x) = x
  := U8.Law.conversion.bits.section.

Example coding_machine_all_delivers_coercion_u8_to_nat0_fast
  : forall (x : U8),
      Nat0.Fast.add x x = Nat0.Fast.add (U8.convert.into.nat0.fast x) (U8.convert.into.nat0.fast x).
Proof.
  intro x.
  quod idem est.
Qed.

Example coding_machine_all_delivers_i8
  : I8
  := I8.One.

Example coding_machine_all_computes_i8_modulus
  : I8.modulus = 100000000%nat_fast
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i8_addition
  : forall (x : I8) (y : I8),
      (\pi_1 (I8.add.with'.overflow x y)) = 0%bit ->
      I8.convert.into.bin.signed (x + y)%i8 = ((x : Bin.Signed) + (y : Bin.Signed))%b
  := I8.Law.conversion.addition.

Example coding_machine_all_delivers_i8_section
  : forall (x : I8), I8.convert.from.bin.signed (I8.convert.into.bin.signed x) = x
  := I8.Law.conversion.section.

Example coding_machine_all_delivers_i8_reinterpretation_section
  : forall (x : I8), I8.convert.from.nat0.fast (I8.reinterpret.unsigned x) = x
  := I8.Law.reinterpretation.section.

Example coding_machine_all_computes_i8_value
  : I8.convert.into.bin.signed (-128)%i8 = (-10000000)%b
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_convert_from_bin_signed
  : I8.convert.from.bin.signed 11001000%b = (-56)%i8
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i8_division_positive
  : forall (x : I8) (y : I8) (d : Nat.Fast),
      I8.convert.into.bin.signed y = Bin.Signed.Positive d
        -> Option.map I8.convert.into.bin.signed (x /. y)%i8 = Some ((x : Bin.Signed) /. d)%b
  := I8.Law.conversion.division.positive.

Example coding_machine_all_delivers_i8_division_negative
  : forall (x : I8) (y : I8) (d : Nat.Fast),
      I8.convert.into.bin.signed y = Bin.Signed.Negative d
      -> ~ (I8.convert.into.bin.signed x = (-10000000)%b /\ d = Nat.Fast.Unity)
      -> Option.map I8.convert.into.bin.signed (x /. y)%i8
        = Some (Bin.Signed.negate ((x : Bin.Signed) /. d)%b)
  := I8.Law.conversion.division.negative.

Example coding_machine_all_delivers_i8_retraction_nonnegative
  : forall (n : Nat0.Fast),
      (n < 10000000)%nat0_fast
      -> I8.convert.into.bin.signed
        (I8.convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n))
        = Bin.Signed.convert.from.nat0.fast n
  := I8.Law.conversion.retraction.nonnegative.

Example coding_machine_all_delivers_i8_retraction_negative
  : forall (p : Nat.Fast),
      (p <= 10000000)%nat0_fast
      -> I8.convert.into.bin.signed (I8.convert.from.bin.signed (Bin.Signed.Negative p))
        = Bin.Signed.Negative p
  := I8.Law.conversion.retraction.negative.

Example coding_machine_all_computes_i8_division
  : ((-7) /. 2)%i8 = Some (-3)%i8
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_division_by_negative
  : (7 /. (-2))%i8 = Some (-3)%i8
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_division_overflow
  : ((-128) /. (-1))%i8 = Some (-128)%i8
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_division_by_zero
  : (100 /. 0)%i8 = None
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i8_modulo_positive
  : forall (x : I8) (y : I8) (d : Nat.Fast),
      I8.convert.into.bin.signed y = Bin.Signed.Positive d
        -> Option.map I8.convert.into.bin.signed (x %. y)%i8 = Some ((x : Bin.Signed) %. d)%b
  := I8.Law.conversion.modulo.positive.

Example coding_machine_all_delivers_i8_modulo_negative
  : forall (x : I8) (y : I8) (d : Nat.Fast),
      I8.convert.into.bin.signed y = Bin.Signed.Negative d
        -> Option.map I8.convert.into.bin.signed (x %. y)%i8 = Some ((x : Bin.Signed) %. d)%b
  := I8.Law.conversion.modulo.negative.

Example coding_machine_all_computes_i8_modulo
  : ((-7) %. 2)%i8 = Some (-1)%i8
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_modulo_by_negative
  : (7 %. (-2))%i8 = Some 1%i8
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_modulo_minimum
  : ((-128) %. (-1))%i8 = Some 0%i8
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_modulo_by_zero
  : (100 %. 0)%i8 = None
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i8_division_dividend_reconstruction
  : forall (x : I8) (y : I8) (q : I8) (r : I8),
      (x /. y)%i8 = Some q -> (x %. y)%i8 = Some r -> ((q * y) + r)%i8 = x
  := I8.Law.division.dividend.reconstruction.

Example coding_machine_all_delivers_i8_distributivity
  : forall (x : I8) (y : I8) (z : I8),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%i8
  := I8.Law.multiplication.distributivity.over.addition.

Example coding_machine_all_reads_i8_literal_bounds
  : I8.convert.into.bin.signed (-128)%i8 = (-10000000)%b
    /\ I8.convert.into.bin.signed 127%i8 = 1111111%b
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_i8_wrap
  : (127 + 1 = -128)%i8
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_overflow
  : (\pi_1 (I8.add.with'.overflow 127 1)) = 1%bit
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_no_overflow
  : (\pi_1 (I8.add.with'.overflow 100 (-50))) = 0%bit
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_minimum
  : I8.Min = (-128)%i8
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_maximum
  : I8.Max = 127%i8
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_addition_clear
  : I8.add.with'.overflow 100 27 = (0%bit \product 127%i8)
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_addition_past_maximum
  : I8.add.with'.overflow 127 1 = (1%bit \product (-128)%i8)
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_addition_past_minimum
  : I8.add.with'.overflow (-128) (-1) = (1%bit \product 127%i8)
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_negation_minimum
  : (- (-128) = -128)%i8
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_subtraction_past_maximum
  : I8.sub.with'.overflow (-128) 1 = (1%bit \product 127%i8)
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_subtraction_past_minimum
  : I8.sub.with'.overflow 0 (-128) = (1%bit \product (-128)%i8)
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_subtraction_clear
  : I8.sub.with'.overflow 100 27 = (0%bit \product 73%i8)
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i8_negation_minimum
  : (- I8.Min = I8.Min)%i8
  := I8.Law.negation.minimum.

Example coding_machine_all_delivers_i8_wrapping_negation
  : forall (a : Bin.Signed), I8.convert.from.bin.signed (Bin.Signed.negate a)
    = (- I8.convert.from.bin.signed a)%i8
  := I8.Law.wrapping.negation.

Example coding_machine_all_delivers_i8_wrapping_summation
  : forall (x : I8) (y : I8), (x + y)%i8
    = I8.convert.from.bin.signed (I8.convert.into.bin.signed x + I8.convert.into.bin.signed y)%b
  := I8.Law.wrapping.summation.

Example coding_machine_all_delivers_i8_wrapping_difference
  : forall (x : I8) (y : I8), (x - y)%i8
    = I8.convert.from.bin.signed (I8.convert.into.bin.signed x - I8.convert.into.bin.signed y)%b
  := I8.Law.wrapping.difference.

Example coding_machine_all_delivers_i8_wrapping_upper
  : forall (s : Bin.Signed),
      (1111111 < s /\ s < 110000000)%b
        -> I8.convert.into.bin.signed (I8.convert.from.bin.signed s) = (s - 100000000)%b
  := I8.Law.wrapping.upper.

Example coding_machine_all_delivers_i8_wrapping_lower
  : forall (s : Bin.Signed),
      (s < (-10000000) /\ (-110000000) < s)%b
        -> I8.convert.into.bin.signed (I8.convert.from.bin.signed s) = (s + 100000000)%b
  := I8.Law.wrapping.lower.

Example coding_machine_all_delivers_i8_negation_exactness
  : forall (x : I8), ~ (x = I8.Min)
    -> I8.convert.into.bin.signed (- x)%i8 = Bin.Signed.negate (I8.convert.into.bin.signed x)
  := I8.Law.negation.exactness.

Example coding_machine_all_delivers_i8_incrementation_exactness
  : forall (x : I8), ~ (x = I8.Max)
    -> I8.convert.into.bin.signed (x + I8.One)%i8 = (I8.convert.into.bin.signed x + 1)%b
  := I8.Law.incrementation.exactness.

Example coding_machine_all_delivers_i8_decrementation_exactness
  : forall (x : I8), ~ (x = I8.Min)
    -> I8.convert.into.bin.signed (x - I8.One)%i8 = (I8.convert.into.bin.signed x - 1)%b
  := I8.Law.decrementation.exactness.

Example coding_machine_all_delivers_i8_overflow_addition_wrapping
  : forall (x : I8) (y : I8),
      (\pi_1 (I8.add.with'.overflow x y)) = 1%bit
      -> I8.convert.into.bin.signed (x + y)%i8
        = (I8.convert.into.bin.signed x + I8.convert.into.bin.signed y - 100000000)%b
        \/ I8.convert.into.bin.signed (x + y)%i8
          = (I8.convert.into.bin.signed x + I8.convert.into.bin.signed y + 100000000)%b
  := I8.Law.overflow.addition.wrapping.

Example coding_machine_all_delivers_i8_overflow_addition_monotonicity
  : forall (x : I8) (y : I8) (z : I8),
      (\pi_1 (I8.add.with'.overflow x y)) = 0%bit
      -> (\pi_1 (I8.add.with'.overflow x z)) = 0%bit
      -> (y < z -> x + y < x + z)%i8
  := I8.Law.overflow.addition.monotonicity.

Example coding_machine_all_delivers_i8_overflow_subtraction_specification
  : forall (x : I8) (y : I8),
      (\pi_1 (I8.sub.with'.overflow x y)) = 0%bit
      <-> ((-10000000) <= (I8.convert.into.bin.signed x - I8.convert.into.bin.signed y)
          /\ (I8.convert.into.bin.signed x - I8.convert.into.bin.signed y) <= 1111111)%b
  := I8.Law.overflow.subtraction.specification.

Example coding_machine_all_delivers_i8_overflow_subtraction_exactness
  : forall (x : I8) (y : I8),
      (\pi_1 (I8.sub.with'.overflow x y)) = 0%bit
      -> I8.convert.into.bin.signed (x - y)%i8
        = (I8.convert.into.bin.signed x - I8.convert.into.bin.signed y)%b
  := I8.Law.overflow.subtraction.exactness.

Example coding_machine_all_delivers_i8_overflow_subtraction_left_monotonicity
  : forall (x : I8) (y : I8) (z : I8),
      (\pi_1 (I8.sub.with'.overflow y x)) = 0%bit
      -> (\pi_1 (I8.sub.with'.overflow z x)) = 0%bit
      -> (y < z -> y - x < z - x)%i8
  := I8.Law.overflow.subtraction.left.monotonicity.

Example coding_machine_all_delivers_i8_overflow_subtraction_right_antitonicity
  : forall (x : I8) (y : I8) (z : I8),
      (\pi_1 (I8.sub.with'.overflow x z)) = 0%bit
      -> (\pi_1 (I8.sub.with'.overflow x y)) = 0%bit
      -> (y < z -> x - z < x - y)%i8
  := I8.Law.overflow.subtraction.right.antitonicity.

Example coding_machine_all_delivers_i8_negation_reversal
  : forall (x : I8) (y : I8),
      ~ (x = I8.Min) -> ~ (y = I8.Min) -> ((x < y <-> - y < - x)%i8)
  := I8.Law.negation.reversal.

Example coding_machine_all_delivers_i8_incrementation_extensivity
  : forall (x : I8), ~ (x = I8.Max) -> (x < x + I8.One)%i8
  := I8.Law.incrementation.extensivity.

Example coding_machine_all_delivers_i8_incrementation_specification
  : forall (x : I8) (y : I8), (x < y -> x + I8.One <= y)%i8
  := I8.Law.incrementation.specification.

Example coding_machine_all_delivers_i8_incrementation_sufficiency
  : forall (x : I8) (y : I8), ~ (x = I8.Max) -> (x + I8.One <= y -> x < y)%i8
  := I8.Law.incrementation.sufficiency.

Example coding_machine_all_delivers_i8_decrementation_extensivity
  : forall (x : I8), ~ (x = I8.Min) -> (x - I8.One < x)%i8
  := I8.Law.decrementation.extensivity.

Example coding_machine_all_computes_i64_addition_past_maximum
  : I64.add.with'.overflow 9223372036854775807 1
    = (1%bit \product (-9223372036854775808)%i64)
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_addition_to_maximum
  : I64.add.with'.overflow 9223372036854775806 1 = (0%bit \product 9223372036854775807%i64)
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i16_bound_lower
  : forall (x : I16), (I16.Min <= x)%i16
  := I16.Law.bound.lower.

Example coding_machine_all_delivers_i16_overflow_subtraction_exactness
  : forall (x : I16) (y : I16),
      (\pi_1 (I16.sub.with'.overflow x y)) = 0%bit
      -> I16.convert.into.bin.signed (x - y)%i16
        = (I16.convert.into.bin.signed x - I16.convert.into.bin.signed y)%b
  := I16.Law.overflow.subtraction.exactness.

Example coding_machine_all_delivers_i16_incrementation_specification
  : forall (x : I16) (y : I16), (x < y -> x + I16.One <= y)%i16
  := I16.Law.incrementation.specification.

Example coding_machine_all_delivers_i32_bound_upper
  : forall (x : I32), (x <= I32.Max)%i32
  := I32.Law.bound.upper.

Example coding_machine_all_delivers_i32_overflow_addition_monotonicity
  : forall (x : I32) (y : I32) (z : I32),
      (\pi_1 (I32.add.with'.overflow x y)) = 0%bit
      -> (\pi_1 (I32.add.with'.overflow x z)) = 0%bit
      -> (y < z -> x + y < x + z)%i32
  := I32.Law.overflow.addition.monotonicity.

Example coding_machine_all_delivers_i32_negation_minimum
  : (- I32.Min = I32.Min)%i32
  := I32.Law.negation.minimum.

Example coding_machine_all_delivers_i64_overflow_addition_specification
  : forall (x : I64) (y : I64),
      (\pi_1 (I64.add.with'.overflow x y)) = 0%bit
      <-> ((-1000000000000000000000000000000000000000000000000000000000000000)
            <= (I64.convert.into.bin.signed x + I64.convert.into.bin.signed y)
          /\ (I64.convert.into.bin.signed x + I64.convert.into.bin.signed y)
                <= 111111111111111111111111111111111111111111111111111111111111111)%b
  := I64.Law.overflow.addition.specification.

Example coding_machine_all_delivers_i64_negation_exactness
  : forall (x : I64), ~ (x = I64.Min)
    -> I64.convert.into.bin.signed (- x)%i64 = Bin.Signed.negate (I64.convert.into.bin.signed x)
  := I64.Law.negation.exactness.

Example coding_machine_all_computes_u8_maximum
  : U8.Max = 255%u8
  := Identity.reflexivity _.

Example coding_machine_all_computes_u8_addition_past_maximum
  : U8.add.with'.carry 0 200 100 = (1%bit \product 44%u8)
  := Identity.reflexivity _.

Example coding_machine_all_computes_u8_subtraction_below_zero
  : U8.sub.with'.borrow 0 3 5 = (1%bit \product 254%u8)
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u8_bound_range
  : forall (x : U8),
      (U8.convert.into.nat0.fast x <= U8.convert.into.nat0.fast U8.Max)%nat0_fast
  := U8.Law.bound.range.

Example coding_machine_all_delivers_u8_bound_lower
  : forall (x : U8), (U8.Zero <= x)%u8
  := U8.Law.bound.lower.

Example coding_machine_all_delivers_u8_bound_upper
  : forall (x : U8), (x <= U8.Max)%u8
  := U8.Law.bound.upper.

Example coding_machine_all_delivers_u8_overflow_addition_specification
  : forall (x : U8) (y : U8),
      (\pi_1 (U8.add.with'.carry 0 x y)) = 0%bit
      <-> (U8.convert.into.nat0.fast x + U8.convert.into.nat0.fast y
          < Nat0.Fast.Positive U8.modulus)%nat0_fast
  := U8.Law.overflow.addition.specification.

Example coding_machine_all_delivers_u8_overflow_addition_exactness
  : forall (x : U8) (y : U8),
      (\pi_1 (U8.add.with'.carry 0 x y)) = 0%bit
      -> (U8.convert.into.nat0.fast (x + y)%u8
          = U8.convert.into.nat0.fast x + U8.convert.into.nat0.fast y)%nat0_fast
  := U8.Law.overflow.addition.exactness.

Example coding_machine_all_delivers_u8_overflow_addition_monotonicity
  : forall (x : U8) (y : U8) (z : U8),
      (\pi_1 (U8.add.with'.carry 0 x y)) = 0%bit
      -> (\pi_1 (U8.add.with'.carry 0 x z)) = 0%bit
      -> (y < z -> x + y < x + z)%u8
  := U8.Law.overflow.addition.monotonicity.

Example coding_machine_all_delivers_u8_overflow_subtraction_specification
  : forall (x : U8) (y : U8),
      (\pi_1 (U8.sub.with'.borrow 0 x y)) = 0%bit <-> (y <= x)%u8
  := U8.Law.overflow.subtraction.specification.

Example coding_machine_all_delivers_u8_overflow_subtraction_exactness
  : forall (x : U8) (y : U8),
      (\pi_1 (U8.sub.with'.borrow 0 x y)) = 0%bit
      -> (U8.convert.into.nat0.fast y + U8.convert.into.nat0.fast (x - y)%u8
          = U8.convert.into.nat0.fast x)%nat0_fast
  := U8.Law.overflow.subtraction.exactness.

Example coding_machine_all_delivers_u8_incrementation_exactness
  : forall (x : U8),
      ~ (x = U8.Max)
      -> (U8.convert.into.nat0.fast (x + U8.One)%u8 = U8.convert.into.nat0.fast x + 1)%nat0_fast
  := U8.Law.incrementation.exactness.

Example coding_machine_all_delivers_u8_incrementation_extensivity
  : forall (x : U8), ~ (x = U8.Max) -> (x < x + U8.One)%u8
  := U8.Law.incrementation.extensivity.

Example coding_machine_all_delivers_u8_incrementation_specification
  : forall (x : U8) (y : U8), (x < y -> x + U8.One <= y)%u8
  := U8.Law.incrementation.specification.

Example coding_machine_all_delivers_u8_incrementation_sufficiency
  : forall (x : U8) (y : U8), ~ (x = U8.Max) -> (x + U8.One <= y -> x < y)%u8
  := U8.Law.incrementation.sufficiency.

Example coding_machine_all_delivers_u8_decrementation_exactness
  : forall (x : U8),
      ~ (x = U8.Zero)
      -> (U8.convert.into.nat0.fast (x - U8.One)%u8 + 1 = U8.convert.into.nat0.fast x)%nat0_fast
  := U8.Law.decrementation.exactness.

Example coding_machine_all_delivers_u8_decrementation_extensivity
  : forall (x : U8), ~ (x = U8.Zero) -> (x - U8.One < x)%u8
  := U8.Law.decrementation.extensivity.

Example coding_machine_all_delivers_u8_incrementation_exactness_rewriting
  : forall (x : U8),
      ~ (x = U8.Max)
      -> (U8.convert.into.nat0.fast (x + U8.One)%u8 + 0
          = U8.convert.into.nat0.fast x + 1 + 0)%nat0_fast.
Proof.
  intros x h.
  leibniz (U8.Law.incrementation.exactness &x &h) in |- *.
  quod idem est.
Qed.

Example coding_machine_all_computes_u16_maximum
  : U16.Max = 65535%u16
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u16_overflow_subtraction_specification
  : forall (x : U16) (y : U16),
      (\pi_1 (U16.sub.with'.borrow 0 x y)) = 0%bit <-> (y <= x)%u16
  := U16.Law.overflow.subtraction.specification.

Example coding_machine_all_delivers_u16_incrementation_specification
  : forall (x : U16) (y : U16), (x < y -> x + U16.One <= y)%u16
  := U16.Law.incrementation.specification.

Example coding_machine_all_computes_u32_maximum
  : U32.Max = 4294967295%u32
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u32_bound_upper
  : forall (x : U32), (x <= U32.Max)%u32
  := U32.Law.bound.upper.

Example coding_machine_all_delivers_u32_overflow_addition_monotonicity
  : forall (x : U32) (y : U32) (z : U32),
      (\pi_1 (U32.add.with'.carry 0 x y)) = 0%bit
      -> (\pi_1 (U32.add.with'.carry 0 x z)) = 0%bit
      -> (y < z -> x + y < x + z)%u32
  := U32.Law.overflow.addition.monotonicity.

Example coding_machine_all_computes_u64_maximum
  : U64.Max = 18446744073709551615%u64
  := Identity.reflexivity _.

Example coding_machine_all_computes_u64_addition_past_maximum
  : U64.add.with'.carry 0 18446744073709551615 1 = (1%bit \product 0%u64)
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u64_overflow_addition_specification
  : forall (x : U64) (y : U64),
      (\pi_1 (U64.add.with'.carry 0 x y)) = 0%bit
      <-> (U64.convert.into.nat0.fast x + U64.convert.into.nat0.fast y
          < Nat0.Fast.Positive U64.modulus)%nat0_fast
  := U64.Law.overflow.addition.specification.

Example coding_machine_all_delivers_u64_decrementation_exactness
  : forall (x : U64),
      ~ (x = U64.Zero)
      -> (U64.convert.into.nat0.fast (x - U64.One)%u64 + 1
          = U64.convert.into.nat0.fast x)%nat0_fast
  := U64.Law.decrementation.exactness.

Example coding_machine_all_computes_u8_multiplication_past_maximum
  : U8.mul.with'.overflow 16 16 = (1%bit \product 0%u8)
  := Identity.reflexivity _.

Example coding_machine_all_computes_u8_multiplication_to_maximum
  : U8.mul.with'.overflow 15 17 = (0%bit \product 255%u8)
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u8_overflow_multiplication_specification
  : forall (x : U8) (y : U8),
      (\pi_1 (U8.mul.with'.overflow x y)) = 0%bit
      <-> (U8.convert.into.nat0.fast x * U8.convert.into.nat0.fast y
          < Nat0.Fast.Positive U8.modulus)%nat0_fast
  := U8.Law.overflow.multiplication.specification.

Example coding_machine_all_delivers_u8_overflow_multiplication_exactness
  : forall (x : U8) (y : U8),
      (\pi_1 (U8.mul.with'.overflow x y)) = 0%bit
      -> (U8.convert.into.nat0.fast (x * y)%u8
          = U8.convert.into.nat0.fast x * U8.convert.into.nat0.fast y)%nat0_fast
  := U8.Law.overflow.multiplication.exactness.

Example coding_machine_all_delivers_u8_overflow_multiplication_monotonicity
  : forall (x : U8) (y : U8) (z : U8),
      (\pi_1 (U8.mul.with'.overflow x y)) = 0%bit
      -> (\pi_1 (U8.mul.with'.overflow x z)) = 0%bit
      -> (U8.Zero < x -> y < z -> x * y < x * z)%u8
  := U8.Law.overflow.multiplication.monotonicity.

Example coding_machine_all_delivers_u64_overflow_multiplication_exactness
  : forall (x : U64) (y : U64),
      (\pi_1 (U64.mul.with'.overflow x y)) = 0%bit
      -> (U64.convert.into.nat0.fast (x * y)%u64
          = U64.convert.into.nat0.fast x * U64.convert.into.nat0.fast y)%nat0_fast
  := U64.Law.overflow.multiplication.exactness.

Example coding_machine_all_computes_i8_multiplication_past_maximum
  : I8.mul.with'.overflow 16 8 = (1%bit \product (-128)%i8)
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_multiplication_to_minimum
  : I8.mul.with'.overflow (-16) 8 = (0%bit \product (-128)%i8)
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_multiplication_minimum_by_minus_one
  : I8.mul.with'.overflow (-128) (-1) = (1%bit \product (-128)%i8)
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i8_overflow_multiplication_specification
  : forall (x : I8) (y : I8),
      (\pi_1 (I8.mul.with'.overflow x y)) = 0%bit
      <-> ((-10000000) <= I8.convert.into.bin.signed x * I8.convert.into.bin.signed y
          /\ I8.convert.into.bin.signed x * I8.convert.into.bin.signed y <= 1111111)%b
  := I8.Law.overflow.multiplication.specification.

Example coding_machine_all_delivers_i8_overflow_multiplication_exactness
  : forall (x : I8) (y : I8),
      (\pi_1 (I8.mul.with'.overflow x y)) = 0%bit
      -> I8.convert.into.bin.signed (x * y)%i8
        = (I8.convert.into.bin.signed x * I8.convert.into.bin.signed y)%b
  := I8.Law.overflow.multiplication.exactness.

Example coding_machine_all_delivers_i8_overflow_multiplication_monotonicity
  : forall (x : I8) (y : I8) (z : I8),
      (\pi_1 (I8.mul.with'.overflow x y)) = 0%bit
      -> (\pi_1 (I8.mul.with'.overflow x z)) = 0%bit
      -> (0 < I8.convert.into.bin.signed x)%b -> (y < z -> x * y < x * z)%i8
  := I8.Law.overflow.multiplication.monotonicity.

Example coding_machine_all_delivers_i8_wrapping_multiplicativity
  : forall (a : Bin.Signed) (b : Bin.Signed), I8.convert.from.bin.signed (a * b)%b
    = (I8.convert.from.bin.signed a * I8.convert.from.bin.signed b)%i8
  := I8.Law.wrapping.multiplicativity.

Example coding_machine_all_delivers_i64_overflow_multiplication_exactness
  : forall (x : I64) (y : I64),
      (\pi_1 (I64.mul.with'.overflow x y)) = 0%bit
      -> I64.convert.into.bin.signed (x * y)%i64
        = (I64.convert.into.bin.signed x * I64.convert.into.bin.signed y)%b
  := I64.Law.overflow.multiplication.exactness.

Example coding_machine_all_delivers_i8_bound_range
  : forall (x : I8),
    ((-10000000) <= I8.convert.into.bin.signed x /\ I8.convert.into.bin.signed x <= 1111111)%b
  := I8.Law.bound.range.

Example coding_machine_all_delivers_i8_bound_lower
  : forall (x : I8), (I8.Min <= x)%i8
  := I8.Law.bound.lower.

Example coding_machine_all_delivers_i8_bound_upper
  : forall (x : I8), (x <= I8.Max)%i8
  := I8.Law.bound.upper.

Example coding_machine_all_delivers_i8_negation_additivity
  : forall (x : I8) (y : I8), (- (x + y) = - x + - y)%i8
  := I8.Law.negation.additivity.

Example coding_machine_all_delivers_i8_negation_additivity_rewriting
  : forall (x : I8) (y : I8), (- (x + y) + y = - x + - y + y)%i8.
Proof.
  intros x y.
  leibniz (I8.Law.negation.additivity &x &y) in |- *.
  quod idem est.
Qed.

Example coding_machine_all_delivers_i8_wrapping_additivity
  : forall (a : Bin.Signed) (b : Bin.Signed), I8.convert.from.bin.signed (a + b)%b
    = (I8.convert.from.bin.signed a + I8.convert.from.bin.signed b)%i8
  := I8.Law.wrapping.additivity.

Example coding_machine_all_delivers_i8_sign_clear
  : forall (x : I8), I8.bit.sign x = 0%bit -> (0 <= I8.convert.into.bin.signed x)%b
  := I8.Law.sign.clear.

Example coding_machine_all_delivers_i8_sign_set
  : forall (x : I8), I8.bit.sign x = 1%bit -> (I8.convert.into.bin.signed x < 0)%b
  := I8.Law.sign.set.

Example coding_machine_all_delivers_i8_wrapping_retraction
  : forall (z : Bin.Signed), ((-10000000) <= z /\ z <= 1111111)%b
    -> I8.convert.into.bin.signed (I8.convert.from.bin.signed z) = z
  := I8.Law.wrapping.retraction.

Example coding_machine_all_delivers_i8_overflow_addition_specification
  : forall (x : I8) (y : I8),
      (\pi_1 (I8.add.with'.overflow x y)) = 0%bit
      <-> ((-10000000) <= (I8.convert.into.bin.signed x + I8.convert.into.bin.signed y)
          /\ (I8.convert.into.bin.signed x + I8.convert.into.bin.signed y) <= 1111111)%b
  := I8.Law.overflow.addition.specification.

Example coding_machine_all_computes_i8_multiplication
  : ((-3) * 5 = -15)%i8
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_negation
  : (- (-128) = -128)%i8
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_signed_comparison
  : ((-1)%i8 <=> 1%i8) = Comparison.Less
  := Identity.reflexivity _.

Example coding_machine_all_computes_i8_arithmetic_shift
  : I8.shift.right (-4) 1%nat0_fast = (-2)%i8 /\ I8.shift.right (-1) 11%nat0_fast = (-1)%i8
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_reads_i8_literal_hexadecimal
  : 0x7F%i8 = 127%i8
  := Identity.reflexivity _.

Fail Example coding_machine_all_refuses_i8_literal_large
  : I8
  := 128%i8.

Fail Example coding_machine_all_refuses_i8_literal_small
  : I8
  := (-129)%i8.

Example coding_machine_all_delivers_i8_bits_retraction
  : forall (b : Byte), I8.convert.into.bits (I8.convert.from.bits b) = b
  := I8.Law.conversion.bits.retraction.

Example coding_machine_all_delivers_i8_bits_section
  : forall (x : I8), I8.convert.from.bits (I8.convert.into.bits x) = x
  := I8.Law.conversion.bits.section.

Example coding_machine_all_delivers_i8_conversion_shifting_right_halving
  : forall (x : I8),
      I8.convert.into.bin.signed x
      = (10 * I8.convert.into.bin.signed (I8.shift.right x 1%nat0_fast)
          + Bin.Signed.convert.from.nat0.fast
              (I8.reinterpret.unsigned x %. 10%nat_fast)%nat0_fast)%b
  := I8.Law.conversion.shifting.right.halving.

Example coding_machine_all_delivers_coercion_i8_to_bin_signed
  : forall (x : I8), Bin.Signed.negate x = Bin.Signed.negate (I8.convert.into.bin.signed x).
Proof.
  intro x.
  quod idem est.
Qed.

Example coding_machine_all_computes_byte_reinterpretation
  : I8.convert.from.bits (U8.convert.into.bits 255) = (-1)%i8
  := Identity.reflexivity _.

Example coding_machine_all_delivers_arm_names
  : Word.ARM.H.T = Word.W16 /\ Word.ARM.W.T = Word.W32
    /\ Word.ARM.D.T = Word.W64 /\ Word.ARM.Q.T = Word.W128
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example coding_machine_all_delivers_x86_names
  : Word.X86.W.T = Word.W16 /\ Word.X86.D.T = Word.W32 /\ Word.X86.Q.T = Word.W64
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example coding_machine_all_delivers_mips_names
  : Word.MIPS.H.T = Word.W16 /\ Word.MIPS.W.T = Word.W32 /\ Word.MIPS.D.T = Word.W64
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example coding_machine_all_delivers_riscv_names
  : Word.RISCV.H.T = Word.W16 /\ Word.RISCV.W.T = Word.W32
    /\ Word.RISCV.D.T = Word.W64 /\ Word.RISCV.Q.T = Word.W128
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

(* Two names of one width share its functions, not copies of them. *)
Example coding_machine_all_delivers_architecture_alias
  : Word.X86.D.and = Word.ARM.W.and
  := Identity.reflexivity Word.W32.and.

Example coding_machine_all_delivers_w16
  : Word.W16
  := Word.W16.Zero.

Example coding_machine_all_delivers_w16_notation
  : forall (x : Word.W16) (y : Word.W16), (x \and y)%w16 = (y \and x)%w16
  := Word.W16.Law.and.commutativity.

Example coding_machine_all_binds_w16_scope
  : forall (x : Word.W16), Word.W16.not (\not x) = x
  := Word.W16.Law.not.involution.

Example coding_machine_all_delivers_w16_rotation_inverse
  : forall (x : Word.W16) (k : Nat0.Fast), Word.W16.rotate.right (Word.W16.rotate.left x k) k = x
  := Word.W16.Law.rotation.left.inverse.

Example coding_machine_all_reads_w16_literal
  : 0x1234%w16 = Word.W16.introduction 0x12%byte 0x34%byte
  := Identity.reflexivity _.

Example coding_machine_all_computes_w16_and
  : (0x00FF \and 0x0F0F)%w16 = 0x000F%w16
  := Identity.reflexivity _.

Example coding_machine_all_computes_w16_shift_left
  : Word.W16.shift.left 0x0080 1%nat0_fast = 0x0100%w16
  := Identity.reflexivity _.

Example coding_machine_all_computes_w16_rotate_left
  : Word.W16.rotate.left 0x8001 1%nat0_fast = 0x0003%w16
  := Identity.reflexivity _.

Example coding_machine_all_computes_w16_convert_into_bytes
  : Word.W16.convert.into.bytes Endian.Little 0x1234 = (0x34%byte :: 0x12%byte :: [])%list
    /\ Word.W16.convert.into.bytes Endian.Big 0x1234 = (0x12%byte :: 0x34%byte :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_w16_convert_from_bytes
  : Word.W16.convert.from.bytes Endian.Little (0x34%byte :: 0x12%byte :: [])%list = Some 0x1234%w16
    /\ Word.W16.convert.from.bytes Endian.Big (0x12%byte :: 0x34%byte :: [])%list = Some 0x1234%w16
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_delivers_w16_bytes_section
  : forall (e : Endian) (x : Word.W16),
      Word.W16.convert.from.bytes e (Word.W16.convert.into.bytes e x) = Some x
  := Word.W16.Law.conversion.bytes.section.

Example coding_machine_all_delivers_w16_bytes_injectivity
  : forall (e : Endian) (x : Word.W16) (y : Word.W16),
      Word.W16.convert.into.bytes e x = Word.W16.convert.into.bytes e y -> x = y
  := Word.W16.Law.conversion.bytes.injectivity.

Example coding_machine_all_delivers_w16_conversion_bytes_and
  : forall (e : Endian) (x : Word.W16) (y : Word.W16),
      Word.W16.convert.into.bytes e (x \and y)%w16
      = List.zip.with' Byte.and (Word.W16.convert.into.bytes e x) (Word.W16.convert.into.bytes e y)
  := Word.W16.Law.conversion.bytes.and.

(* Each width, and so each architecture's name for it, is a [Word.Width]. *)
Module coding_machine_all_delivers_word_width_w16 : Word.Width := Word.W16.Width.
Module coding_machine_all_delivers_word_width_w32 : Word.Width := Word.W32.Width.
Module coding_machine_all_delivers_word_width_w64 : Word.Width := Word.W64.Width.
Module coding_machine_all_delivers_word_width_w128 : Word.Width := Word.W128.Width.
Module coding_machine_all_delivers_word_width_arm : Word.Width := Word.ARM.Q.Width.

Example coding_machine_all_delivers_w128_xor_irreflexivity
  : forall (x : Word.W128), (x \xor x)%w128 = Word.W128.Zero
  := Word.W128.Law.xor.irreflexivity.

Example coding_machine_all_delivers_w128_xor_inverse
  : forall (x : Word.W128), (x \xor x)%w128 = Word.W128.Zero /\ (x \xor x)%w128 = Word.W128.Zero
  := Word.W128.Law.xor.inverse.

Example coding_machine_all_delivers_w128_and_idempotence
  : forall (x : Word.W128), (x \and x)%w128 = x
  := Word.W128.Law.and.idempotence.

Example coding_machine_all_delivers_w128_or_idempotence
  : forall (x : Word.W128), (x \or x)%w128 = x
  := Word.W128.Law.or.idempotence.

Example coding_machine_all_computes_w64_equal_to
  : Word.W64.equal_to 0x0123456789ABCDEF 0x0123456789ABCDEF = true
    /\ Word.W64.equal_to 0x0123456789ABCDEF 0x0123456789ABCDEE = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Fail Example coding_machine_all_refuses_w16_literal_decimal
  : Word.W16
  := 200%w16.

Fail Example coding_machine_all_refuses_w16_literal_large
  : Word.W16
  := 0x10000%w16.

Example coding_machine_all_delivers_u16
  : U16
  := U16.One.

Example coding_machine_all_computes_u16_modulus
  : U16.modulus = 10000000000000000%nat_fast
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u16_carry
  : forall (carry : Bit) (x : U16) (y : U16),
      (Bit.convert.into.nat0.fast carry + (x : Nat0.Fast) + (y : Nat0.Fast)
        = (U16.modulus : Nat0.Fast)
          * Bit.convert.into.nat0.fast (\pi_1 (U16.add.with'.carry carry x y))
          + (\pi_2 (U16.add.with'.carry carry x y) : Nat0.Fast))%nat0_fast
  := U16.Law.conversion.carry.

Example coding_machine_all_delivers_u16_addition
  : forall (x : U16) (y : U16),
      (U16.convert.into.nat0.fast (x + y)%u16
        = ((x : Nat0.Fast) + (y : Nat0.Fast)) %.U16.modulus)%nat0_fast
  := U16.Law.conversion.addition.

Example coding_machine_all_delivers_u16_multiplication
  : forall (x : U16) (y : U16),
      (U16.convert.into.nat0.fast (x * y)%u16
        = ((x : Nat0.Fast) * (y : Nat0.Fast)) %.U16.modulus)%nat0_fast
  := U16.Law.conversion.multiplication.

Example coding_machine_all_delivers_u16_negation
  : forall (x : U16),
      (((((- x)%u16 : U16) : Nat0.Fast) + (x : Nat0.Fast)) %. U16.modulus = 0)%nat0_fast
  := U16.Law.conversion.negation.

Example coding_machine_all_delivers_u16_left_shift
  : forall (x : U16) (k : Nat0.Fast),
      (U16.convert.into.nat0.fast (U16.shift.left x k)
        = Nat0.Fast.shift.left x k %. U16.modulus)%nat0_fast
  := U16.Law.conversion.shifting.left.

Example coding_machine_all_delivers_u16_right_shift
  : forall (x : U16) (k : Nat0.Fast),
      U16.convert.into.nat0.fast (U16.shift.right x k) = Nat0.Fast.shift.right x k
  := U16.Law.conversion.shifting.right.

Example coding_machine_all_delivers_u16_section
  : forall (x : U16), U16.convert.from.nat0.fast (U16.convert.into.nat0.fast x) = x
  := U16.Law.conversion.section.

Example coding_machine_all_computes_u16_value
  : U16.convert.into.nat0.fast 50000%u16 = 1100001101010000%nat0_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_u16_convert_into_bin_signed
  : U16.convert.into.bin.signed 50000%u16 = 1100001101010000%b
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u16_distributivity
  : forall (x : U16) (y : U16) (z : U16),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%u16
  := U16.Law.multiplication.distributivity.over.addition.

Example coding_machine_all_computes_u16_reduction
  : U16.convert.from.nat0.fast 10001000101110000%nat0_fast = 4464%u16
  := Identity.reflexivity _.

Example coding_machine_all_computes_u16_multiplication
  : (300 * 300 = 24464)%u16
  := Identity.reflexivity _.

Example coding_machine_all_computes_u16_negation
  : (- U16.One = 65535)%u16
  := Identity.reflexivity _.

Example coding_machine_all_computes_u16_carry_out
  : (\pi_1 (U16.add.with'.carry 0 65535 1)) = 1%bit
  := Identity.reflexivity _.

Example coding_machine_all_computes_u16_comparison
  : (255%u16 <=> 256%u16) = Comparison.Less
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u16_division
  : forall (x : U16) (y : U16) (d : Nat.Fast),
      U16.convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map U16.convert.into.nat0.fast (x /. y)%u16 = Some ((x : Nat0.Fast) /. d)%nat0_fast
  := U16.Law.conversion.division.

Example coding_machine_all_delivers_u16_modulo
  : forall (x : U16) (y : U16) (d : Nat.Fast),
      U16.convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map U16.convert.into.nat0.fast (x %. y)%u16 = Some ((x : Nat0.Fast) %. d)%nat0_fast
  := U16.Law.conversion.modulo.

Example coding_machine_all_delivers_u16_division_dividend_reconstruction
  : forall (x : U16) (y : U16) (q : U16) (r : U16),
      (x /. y)%u16 = Some q -> (x %. y)%u16 = Some r -> ((q * y) + r)%u16 = x
  := U16.Law.division.dividend.reconstruction.

Example coding_machine_all_delivers_u16_bin_signed_section
  : forall (x : U16), U16.convert.from.bin.signed (U16.convert.into.bin.signed x) = x
  := U16.Law.conversion.bin.signed.section.

Example coding_machine_all_computes_u16_division
  : (60000 /. 7)%u16 = Some 8571%u16
  := Identity.reflexivity _.

Example coding_machine_all_computes_u16_modulo
  : (60000 %. 7)%u16 = Some 3%u16
  := Identity.reflexivity _.

Example coding_machine_all_computes_u16_division_by_zero
  : (60000 /. 0)%u16 = None
  := Identity.reflexivity _.

Example coding_machine_all_computes_u16_convert_from_bin_signed
  : U16.convert.from.bin.signed (-1)%b = 65535%u16
  := Identity.reflexivity _.

Example coding_machine_all_reads_u16_literal_hexadecimal
  : 0xFFFF%u16
    = U16.introduction (Word.W16.introduction (Byte.not Byte.Zero) (Byte.not Byte.Zero))
  := Identity.reflexivity _.

Example coding_machine_all_reads_u16_literal_arithmetic
  : (60000 + 10000 = 4464)%u16
  := Identity.reflexivity _.

Fail Example coding_machine_all_refuses_u16_literal_large
  : U16
  := 65536%u16.

Fail Example coding_machine_all_refuses_u16_literal_long
  : U16
  := 99999999999999999999%u16.

Example coding_machine_all_computes_u16_convert_into_bits
  : U16.convert.into.bits 0x1234 = 0x1234%w16
  := Identity.reflexivity _.

Example coding_machine_all_computes_u16_convert_from_bits
  : U16.convert.from.bits 0x1234%w16 = 0x1234%u16
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u16_bits_retraction
  : forall (w : Word.W16), U16.convert.into.bits (U16.convert.from.bits w) = w
  := U16.Law.conversion.bits.retraction.

Example coding_machine_all_delivers_u16_bits_section
  : forall (x : U16), U16.convert.from.bits (U16.convert.into.bits x) = x
  := U16.Law.conversion.bits.section.

Example coding_machine_all_delivers_coercion_u16_to_nat0_fast
  : forall (x : U16),
      Nat0.Fast.add x x
        = Nat0.Fast.add (U16.convert.into.nat0.fast x) (U16.convert.into.nat0.fast x).
Proof.
  intro x.
  quod idem est.
Qed.

Example coding_machine_all_delivers_i16
  : I16
  := I16.One.

Example coding_machine_all_computes_i16_modulus
  : I16.modulus = 10000000000000000%nat_fast
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i16_addition
  : forall (x : I16) (y : I16),
      (\pi_1 (I16.add.with'.overflow x y)) = 0%bit ->
      I16.convert.into.bin.signed (x + y)%i16 = ((x : Bin.Signed) + (y : Bin.Signed))%b
  := I16.Law.conversion.addition.

Example coding_machine_all_delivers_i16_section
  : forall (x : I16), I16.convert.from.bin.signed (I16.convert.into.bin.signed x) = x
  := I16.Law.conversion.section.

Example coding_machine_all_delivers_i16_reinterpretation_section
  : forall (x : I16), I16.convert.from.nat0.fast (I16.reinterpret.unsigned x) = x
  := I16.Law.reinterpretation.section.

Example coding_machine_all_computes_i16_value
  : I16.convert.into.bin.signed (-1000)%i16 = (-1111101000)%b
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_convert_from_bin_signed
  : I16.convert.from.bin.signed 1001110001000000%b = (-25536)%i16
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i16_division_positive
  : forall (x : I16) (y : I16) (d : Nat.Fast),
      I16.convert.into.bin.signed y = Bin.Signed.Positive d
        -> Option.map I16.convert.into.bin.signed (x /. y)%i16 = Some ((x : Bin.Signed) /. d)%b
  := I16.Law.conversion.division.positive.

Example coding_machine_all_delivers_i16_division_negative
  : forall (x : I16) (y : I16) (d : Nat.Fast),
      I16.convert.into.bin.signed y = Bin.Signed.Negative d
      -> ~ (I16.convert.into.bin.signed x = (-1000000000000000)%b /\ d = Nat.Fast.Unity)
      -> Option.map I16.convert.into.bin.signed (x /. y)%i16
        = Some (Bin.Signed.negate ((x : Bin.Signed) /. d)%b)
  := I16.Law.conversion.division.negative.

Example coding_machine_all_delivers_i16_retraction_nonnegative
  : forall (n : Nat0.Fast),
      (n < 1000000000000000)%nat0_fast
      -> I16.convert.into.bin.signed
        (I16.convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n))
        = Bin.Signed.convert.from.nat0.fast n
  := I16.Law.conversion.retraction.nonnegative.

Example coding_machine_all_delivers_i16_retraction_negative
  : forall (p : Nat.Fast),
      (p <= 1000000000000000)%nat0_fast
      -> I16.convert.into.bin.signed (I16.convert.from.bin.signed (Bin.Signed.Negative p))
        = Bin.Signed.Negative p
  := I16.Law.conversion.retraction.negative.

Example coding_machine_all_computes_i16_division
  : ((-30000) /. 7)%i16 = Some (-4285)%i16
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_division_by_negative
  : (30000 /. (-7))%i16 = Some (-4285)%i16
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_division_overflow
  : ((-32768) /. (-1))%i16 = Some (-32768)%i16
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_division_by_zero
  : (1000 /. 0)%i16 = None
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i16_modulo_positive
  : forall (x : I16) (y : I16) (d : Nat.Fast),
      I16.convert.into.bin.signed y = Bin.Signed.Positive d
        -> Option.map I16.convert.into.bin.signed (x %. y)%i16 = Some ((x : Bin.Signed) %. d)%b
  := I16.Law.conversion.modulo.positive.

Example coding_machine_all_delivers_i16_modulo_negative
  : forall (x : I16) (y : I16) (d : Nat.Fast),
      I16.convert.into.bin.signed y = Bin.Signed.Negative d
        -> Option.map I16.convert.into.bin.signed (x %. y)%i16 = Some ((x : Bin.Signed) %. d)%b
  := I16.Law.conversion.modulo.negative.

Example coding_machine_all_computes_i16_modulo
  : ((-30000) %. 7)%i16 = Some (-5)%i16
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_modulo_by_negative
  : (30000 %. (-7))%i16 = Some 5%i16
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_modulo_minimum
  : ((-32768) %. (-1))%i16 = Some 0%i16
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_modulo_by_zero
  : (1000 %. 0)%i16 = None
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i16_division_dividend_reconstruction
  : forall (x : I16) (y : I16) (q : I16) (r : I16),
      (x /. y)%i16 = Some q -> (x %. y)%i16 = Some r -> ((q * y) + r)%i16 = x
  := I16.Law.division.dividend.reconstruction.

Example coding_machine_all_delivers_i16_distributivity
  : forall (x : I16) (y : I16) (z : I16),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%i16
  := I16.Law.multiplication.distributivity.over.addition.

Example coding_machine_all_reads_i16_literal_bounds
  : I16.convert.into.bin.signed (-32768)%i16 = (-1000000000000000)%b
    /\ I16.convert.into.bin.signed 32767%i16 = 111111111111111%b
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_i16_wrap
  : (32767 + 1 = -32768)%i16
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_overflow
  : (\pi_1 (I16.add.with'.overflow 32767 1)) = 1%bit
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_no_overflow
  : (\pi_1 (I16.add.with'.overflow 1000 (-500))) = 0%bit
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_multiplication
  : ((-300) * 300 = -24464)%i16
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_negation
  : (- (-32768) = -32768)%i16
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_signed_comparison
  : ((-1)%i16 <=> 1%i16) = Comparison.Less
  := Identity.reflexivity _.

Example coding_machine_all_computes_i16_arithmetic_shift
  : I16.shift.right (-4) 1%nat0_fast = (-2)%i16 /\ I16.shift.right (-1) 1111%nat0_fast = (-1)%i16
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_reads_i16_literal_hexadecimal
  : 0x7FFF%i16 = 32767%i16
  := Identity.reflexivity _.

Fail Example coding_machine_all_refuses_i16_literal_large
  : I16
  := 32768%i16.

Fail Example coding_machine_all_refuses_i16_literal_small
  : I16
  := (-32769)%i16.

Example coding_machine_all_delivers_i16_bits_retraction
  : forall (w : Word.W16), I16.convert.into.bits (I16.convert.from.bits w) = w
  := I16.Law.conversion.bits.retraction.

Example coding_machine_all_delivers_i16_bits_section
  : forall (x : I16), I16.convert.from.bits (I16.convert.into.bits x) = x
  := I16.Law.conversion.bits.section.

Example coding_machine_all_delivers_i16_conversion_shifting_right_halving
  : forall (x : I16),
      I16.convert.into.bin.signed x
      = (10 * I16.convert.into.bin.signed (I16.shift.right x 1%nat0_fast)
          + Bin.Signed.convert.from.nat0.fast
              (I16.reinterpret.unsigned x %. 10%nat_fast)%nat0_fast)%b
  := I16.Law.conversion.shifting.right.halving.

Example coding_machine_all_delivers_coercion_i16_to_bin_signed
  : forall (x : I16), Bin.Signed.negate x = Bin.Signed.negate (I16.convert.into.bin.signed x).
Proof.
  intro x.
  quod idem est.
Qed.

Example coding_machine_all_computes_w16_reinterpretation
  : I16.convert.from.bits (U16.convert.into.bits 65535) = (-1)%i16
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w32
  : Word.W32
  := Word.W32.Zero.

Example coding_machine_all_delivers_w32_notation
  : forall (x : Word.W32) (y : Word.W32), (x \or y)%w32 = (y \or x)%w32
  := Word.W32.Law.or.commutativity.

Example coding_machine_all_binds_w32_scope
  : forall (x : Word.W32), Word.W32.not (\not x) = x
  := Word.W32.Law.not.involution.

Example coding_machine_all_delivers_w32_rotation_inverse
  : forall (x : Word.W32) (k : Nat0.Fast), Word.W32.rotate.left (Word.W32.rotate.right x k) k = x
  := Word.W32.Law.rotation.right.inverse.

Example coding_machine_all_reads_w32_literal
  : 0x12345678%w32 = Word.W32.introduction 0x12%byte 0x34%byte 0x56%byte 0x78%byte
  := Identity.reflexivity _.

Example coding_machine_all_computes_w32_and
  : (0x0000FFFF \and 0x0F0F0F0F)%w32 = 0x00000F0F%w32
  := Identity.reflexivity _.

Example coding_machine_all_computes_w32_shift_left
  : Word.W32.shift.left 0x00808080 1%nat0_fast = 0x01010100%w32
  := Identity.reflexivity _.

Example coding_machine_all_computes_w32_shift_right
  : Word.W32.shift.right 0x01010100 1%nat0_fast = 0x00808080%w32
  := Identity.reflexivity _.

Example coding_machine_all_computes_w32_rotate_left
  : Word.W32.rotate.left 0x80000001 1%nat0_fast = 0x00000003%w32
  := Identity.reflexivity _.

Example coding_machine_all_computes_w32_convert_into_bytes
  : Word.W32.convert.into.bytes Endian.Little 0x12345678
      = (0x78%byte :: 0x56%byte :: 0x34%byte :: 0x12%byte :: [])%list
    /\ Word.W32.convert.into.bytes Endian.Big 0x12345678
        = (0x12%byte :: 0x34%byte :: 0x56%byte :: 0x78%byte :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_w32_convert_from_bytes
  : Word.W32.convert.from.bytes Endian.Little
      (0x78%byte :: 0x56%byte :: 0x34%byte :: 0x12%byte :: [])%list = Some 0x12345678%w32
    /\ Word.W32.convert.from.bytes Endian.Big
        (0x12%byte :: 0x34%byte :: 0x56%byte :: 0x78%byte :: [])%list = Some 0x12345678%w32
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_delivers_w32_bytes_section
  : forall (e : Endian) (x : Word.W32),
      Word.W32.convert.from.bytes e (Word.W32.convert.into.bytes e x) = Some x
  := Word.W32.Law.conversion.bytes.section.

Fail Example coding_machine_all_refuses_w32_literal_decimal
  : Word.W32
  := 200%w32.

Fail Example coding_machine_all_refuses_w32_literal_large
  : Word.W32
  := 0x100000000%w32.

Example coding_machine_all_delivers_u32
  : U32
  := U32.One.

Example coding_machine_all_computes_u32_modulus
  : U32.modulus = 100000000000000000000000000000000%nat_fast
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u32_carry
  : forall (carry : Bit) (x : U32) (y : U32),
      (Bit.convert.into.nat0.fast carry + (x : Nat0.Fast) + (y : Nat0.Fast)
        = (U32.modulus : Nat0.Fast)
          * Bit.convert.into.nat0.fast (\pi_1 (U32.add.with'.carry carry x y))
          + (\pi_2 (U32.add.with'.carry carry x y) : Nat0.Fast))%nat0_fast
  := U32.Law.conversion.carry.

Example coding_machine_all_delivers_u32_addition
  : forall (x : U32) (y : U32),
      (U32.convert.into.nat0.fast (x + y)%u32
        = ((x : Nat0.Fast) + (y : Nat0.Fast)) %.U32.modulus)%nat0_fast
  := U32.Law.conversion.addition.

Example coding_machine_all_delivers_u32_multiplication
  : forall (x : U32) (y : U32),
      (U32.convert.into.nat0.fast (x * y)%u32
        = ((x : Nat0.Fast) * (y : Nat0.Fast)) %.U32.modulus)%nat0_fast
  := U32.Law.conversion.multiplication.

Example coding_machine_all_delivers_u32_negation
  : forall (x : U32),
      (((((- x)%u32 : U32) : Nat0.Fast) + (x : Nat0.Fast)) %. U32.modulus = 0)%nat0_fast
  := U32.Law.conversion.negation.

Example coding_machine_all_delivers_u32_left_shift
  : forall (x : U32) (k : Nat0.Fast),
      (U32.convert.into.nat0.fast (U32.shift.left x k)
        = Nat0.Fast.shift.left x k %. U32.modulus)%nat0_fast
  := U32.Law.conversion.shifting.left.

Example coding_machine_all_delivers_u32_right_shift
  : forall (x : U32) (k : Nat0.Fast),
      U32.convert.into.nat0.fast (U32.shift.right x k) = Nat0.Fast.shift.right x k
  := U32.Law.conversion.shifting.right.

Example coding_machine_all_delivers_u32_section
  : forall (x : U32), U32.convert.from.nat0.fast (U32.convert.into.nat0.fast x) = x
  := U32.Law.conversion.section.

Example coding_machine_all_computes_u32_value
  : U32.convert.into.nat0.fast 3000000000%u32 = 10110010110100000101111000000000%nat0_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_u32_convert_into_bin_signed
  : U32.convert.into.bin.signed 3000000000%u32 = 10110010110100000101111000000000%b
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u32_distributivity
  : forall (x : U32) (y : U32) (z : U32),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%u32
  := U32.Law.multiplication.distributivity.over.addition.

Example coding_machine_all_computes_u32_reduction
  : U32.convert.from.nat0.fast 100000000000000000001000101110000%nat0_fast = 4464%u32
  := Identity.reflexivity _.

Example coding_machine_all_computes_u32_multiplication
  : (70000 * 70000 = 605032704)%u32
  := Identity.reflexivity _.

Example coding_machine_all_computes_u32_negation
  : (- U32.One = 4294967295)%u32
  := Identity.reflexivity _.

Example coding_machine_all_computes_u32_carry_out
  : (\pi_1 (U32.add.with'.carry 0 4294967295 1)) = 1%bit
  := Identity.reflexivity _.

Example coding_machine_all_computes_u32_comparison
  : (65535%u32 <=> 65536%u32) = Comparison.Less
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u32_division
  : forall (x : U32) (y : U32) (d : Nat.Fast),
      U32.convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map U32.convert.into.nat0.fast (x /. y)%u32 = Some ((x : Nat0.Fast) /. d)%nat0_fast
  := U32.Law.conversion.division.

Example coding_machine_all_delivers_u32_modulo
  : forall (x : U32) (y : U32) (d : Nat.Fast),
      U32.convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map U32.convert.into.nat0.fast (x %. y)%u32 = Some ((x : Nat0.Fast) %. d)%nat0_fast
  := U32.Law.conversion.modulo.

Example coding_machine_all_delivers_u32_division_dividend_reconstruction
  : forall (x : U32) (y : U32) (q : U32) (r : U32),
      (x /. y)%u32 = Some q -> (x %. y)%u32 = Some r -> ((q * y) + r)%u32 = x
  := U32.Law.division.dividend.reconstruction.

Example coding_machine_all_delivers_u32_bin_signed_section
  : forall (x : U32), U32.convert.from.bin.signed (U32.convert.into.bin.signed x) = x
  := U32.Law.conversion.bin.signed.section.

Example coding_machine_all_computes_u32_division
  : (4000000000 /. 7)%u32 = Some 571428571%u32
  := Identity.reflexivity _.

Example coding_machine_all_computes_u32_modulo
  : (4000000000 %. 7)%u32 = Some 3%u32
  := Identity.reflexivity _.

Example coding_machine_all_computes_u32_division_by_zero
  : (4000000000 /. 0)%u32 = None
  := Identity.reflexivity _.

Example coding_machine_all_computes_u32_convert_from_bin_signed
  : U32.convert.from.bin.signed (-1)%b = 4294967295%u32
  := Identity.reflexivity _.

Example coding_machine_all_reads_u32_literal_hexadecimal
  : 0xFFFFFFFF%u32
    = U32.introduction
        (Word.W32.introduction
          (Byte.not Byte.Zero) (Byte.not Byte.Zero) (Byte.not Byte.Zero) (Byte.not Byte.Zero))
  := Identity.reflexivity _.

Example coding_machine_all_reads_u32_literal_arithmetic
  : (4000000000 + 300000000 = 5032704)%u32
  := Identity.reflexivity _.

Fail Example coding_machine_all_refuses_u32_literal_large
  : U32
  := 4294967296%u32.

Fail Example coding_machine_all_refuses_u32_literal_long
  : U32
  := 99999999999999999999%u32.

Example coding_machine_all_computes_u32_convert_into_bits
  : U32.convert.into.bits 0x12345678 = 0x12345678%w32
  := Identity.reflexivity _.

Example coding_machine_all_computes_u32_convert_from_bits
  : U32.convert.from.bits 0x12345678%w32 = 0x12345678%u32
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u32_bits_retraction
  : forall (w : Word.W32), U32.convert.into.bits (U32.convert.from.bits w) = w
  := U32.Law.conversion.bits.retraction.

Example coding_machine_all_delivers_u32_bits_section
  : forall (x : U32), U32.convert.from.bits (U32.convert.into.bits x) = x
  := U32.Law.conversion.bits.section.

Example coding_machine_all_delivers_coercion_u32_to_nat0_fast
  : forall (x : U32),
      Nat0.Fast.add x x
        = Nat0.Fast.add (U32.convert.into.nat0.fast x) (U32.convert.into.nat0.fast x).
Proof.
  intro x.
  quod idem est.
Qed.

Example coding_machine_all_delivers_i32
  : I32
  := I32.One.

Example coding_machine_all_computes_i32_modulus
  : I32.modulus = 100000000000000000000000000000000%nat_fast
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i32_addition
  : forall (x : I32) (y : I32),
      (\pi_1 (I32.add.with'.overflow x y)) = 0%bit ->
      I32.convert.into.bin.signed (x + y)%i32 = ((x : Bin.Signed) + (y : Bin.Signed))%b
  := I32.Law.conversion.addition.

Example coding_machine_all_delivers_i32_section
  : forall (x : I32), I32.convert.from.bin.signed (I32.convert.into.bin.signed x) = x
  := I32.Law.conversion.section.

Example coding_machine_all_delivers_i32_reinterpretation_section
  : forall (x : I32), I32.convert.from.nat0.fast (I32.reinterpret.unsigned x) = x
  := I32.Law.reinterpretation.section.

Example coding_machine_all_computes_i32_value
  : I32.convert.into.bin.signed (-1000000)%i32 = (-11110100001001000000)%b
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_convert_from_bin_signed
  : I32.convert.from.bin.signed 10110010110100000101111000000000%b = (-1294967296)%i32
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i32_division_positive
  : forall (x : I32) (y : I32) (d : Nat.Fast),
      I32.convert.into.bin.signed y = Bin.Signed.Positive d
        -> Option.map I32.convert.into.bin.signed (x /. y)%i32 = Some ((x : Bin.Signed) /. d)%b
  := I32.Law.conversion.division.positive.

Example coding_machine_all_delivers_i32_division_negative
  : forall (x : I32) (y : I32) (d : Nat.Fast),
      I32.convert.into.bin.signed y = Bin.Signed.Negative d
      ->
        ~ (I32.convert.into.bin.signed x = (-10000000000000000000000000000000)%b
          /\ d = Nat.Fast.Unity)
      -> Option.map I32.convert.into.bin.signed (x /. y)%i32
        = Some (Bin.Signed.negate ((x : Bin.Signed) /. d)%b)
  := I32.Law.conversion.division.negative.

Example coding_machine_all_delivers_i32_retraction_nonnegative
  : forall (n : Nat0.Fast),
      (n < 10000000000000000000000000000000)%nat0_fast
      -> I32.convert.into.bin.signed
        (I32.convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n))
        = Bin.Signed.convert.from.nat0.fast n
  := I32.Law.conversion.retraction.nonnegative.

Example coding_machine_all_delivers_i32_retraction_negative
  : forall (p : Nat.Fast),
      (p <= 10000000000000000000000000000000)%nat0_fast
      -> I32.convert.into.bin.signed (I32.convert.from.bin.signed (Bin.Signed.Negative p))
        = Bin.Signed.Negative p
  := I32.Law.conversion.retraction.negative.

Example coding_machine_all_computes_i32_division
  : ((-2000000000) /. 3)%i32 = Some (-666666666)%i32
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_division_by_negative
  : (2000000000 /. (-3))%i32 = Some (-666666666)%i32
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_division_overflow
  : ((-2147483648) /. (-1))%i32 = Some (-2147483648)%i32
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_division_by_zero
  : (1000 /. 0)%i32 = None
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i32_modulo_positive
  : forall (x : I32) (y : I32) (d : Nat.Fast),
      I32.convert.into.bin.signed y = Bin.Signed.Positive d
        -> Option.map I32.convert.into.bin.signed (x %. y)%i32 = Some ((x : Bin.Signed) %. d)%b
  := I32.Law.conversion.modulo.positive.

Example coding_machine_all_delivers_i32_modulo_negative
  : forall (x : I32) (y : I32) (d : Nat.Fast),
      I32.convert.into.bin.signed y = Bin.Signed.Negative d
        -> Option.map I32.convert.into.bin.signed (x %. y)%i32 = Some ((x : Bin.Signed) %. d)%b
  := I32.Law.conversion.modulo.negative.

Example coding_machine_all_computes_i32_modulo
  : ((-2000000000) %. 3)%i32 = Some (-2)%i32
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_modulo_by_negative
  : (2000000000 %. (-3))%i32 = Some 2%i32
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_modulo_minimum
  : ((-2147483648) %. (-1))%i32 = Some 0%i32
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_modulo_by_zero
  : (1000 %. 0)%i32 = None
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i32_division_dividend_reconstruction
  : forall (x : I32) (y : I32) (q : I32) (r : I32),
      (x /. y)%i32 = Some q -> (x %. y)%i32 = Some r -> ((q * y) + r)%i32 = x
  := I32.Law.division.dividend.reconstruction.

Example coding_machine_all_delivers_i32_distributivity
  : forall (x : I32) (y : I32) (z : I32),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%i32
  := I32.Law.multiplication.distributivity.over.addition.

Example coding_machine_all_reads_i32_literal_bounds
  : I32.convert.into.bin.signed (-2147483648)%i32 = (-10000000000000000000000000000000)%b
    /\ I32.convert.into.bin.signed 2147483647%i32 = 1111111111111111111111111111111%b
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_i32_wrap
  : (2147483647 + 1 = -2147483648)%i32
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_overflow
  : (\pi_1 (I32.add.with'.overflow 2147483647 1)) = 1%bit
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_no_overflow
  : (\pi_1 (I32.add.with'.overflow 1000000 (-500000))) = 0%bit
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_multiplication
  : ((-70000) * 70000 = -605032704)%i32
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_negation
  : (- (-2147483648) = -2147483648)%i32
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_signed_comparison
  : ((-1)%i32 <=> 1%i32) = Comparison.Less
  := Identity.reflexivity _.

Example coding_machine_all_computes_i32_arithmetic_shift
  : I32.shift.right (-4) 1%nat0_fast = (-2)%i32 /\ I32.shift.right (-1) 11111%nat0_fast = (-1)%i32
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_reads_i32_literal_hexadecimal
  : 0x7FFFFFFF%i32 = 2147483647%i32
  := Identity.reflexivity _.

Fail Example coding_machine_all_refuses_i32_literal_large
  : I32
  := 2147483648%i32.

Fail Example coding_machine_all_refuses_i32_literal_small
  : I32
  := (-2147483649)%i32.

Example coding_machine_all_delivers_i32_bits_retraction
  : forall (w : Word.W32), I32.convert.into.bits (I32.convert.from.bits w) = w
  := I32.Law.conversion.bits.retraction.

Example coding_machine_all_delivers_i32_bits_section
  : forall (x : I32), I32.convert.from.bits (I32.convert.into.bits x) = x
  := I32.Law.conversion.bits.section.

Example coding_machine_all_delivers_i32_conversion_shifting_right_halving
  : forall (x : I32),
      I32.convert.into.bin.signed x
      = (10 * I32.convert.into.bin.signed (I32.shift.right x 1%nat0_fast)
          + Bin.Signed.convert.from.nat0.fast
              (I32.reinterpret.unsigned x %. 10%nat_fast)%nat0_fast)%b
  := I32.Law.conversion.shifting.right.halving.

Example coding_machine_all_delivers_coercion_i32_to_bin_signed
  : forall (x : I32), Bin.Signed.negate x = Bin.Signed.negate (I32.convert.into.bin.signed x).
Proof.
  intro x.
  quod idem est.
Qed.

Example coding_machine_all_computes_w32_reinterpretation
  : I32.convert.from.bits (U32.convert.into.bits 4294967295) = (-1)%i32
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w64
  : Word.W64
  := Word.W64.Zero.

Example coding_machine_all_delivers_w64_notation
  : forall (x : Word.W64) (y : Word.W64), (x \xor y)%w64 = (y \xor x)%w64
  := Word.W64.Law.xor.commutativity.

Example coding_machine_all_binds_w64_scope
  : forall (x : Word.W64), Word.W64.not (\not x) = x
  := Word.W64.Law.not.involution.

Example coding_machine_all_delivers_w64_rotation_inverse
  : forall (x : Word.W64) (k : Nat0.Fast), Word.W64.rotate.right (Word.W64.rotate.left x k) k = x
  := Word.W64.Law.rotation.left.inverse.

Example coding_machine_all_reads_w64_literal
  : 0x0123456789ABCDEF%w64
    = Word.W64.introduction
        0x01%byte 0x23%byte 0x45%byte 0x67%byte 0x89%byte 0xAB%byte 0xCD%byte 0xEF%byte
  := Identity.reflexivity _.

Example coding_machine_all_computes_w64_or
  : (0x00000000000000F0 \or 0x000000000000000F)%w64 = 0x00000000000000FF%w64
  := Identity.reflexivity _.

Example coding_machine_all_computes_w64_shift_left
  : Word.W64.shift.left 0x0080808080808080 1%nat0_fast = 0x0101010101010100%w64
  := Identity.reflexivity _.

Example coding_machine_all_computes_w64_rotate_right
  : Word.W64.rotate.right 0x0000000000000001 1%nat0_fast = 0x8000000000000000%w64
  := Identity.reflexivity _.

Example coding_machine_all_computes_w64_convert_into_bytes
  : Word.W64.convert.into.bytes Endian.Big 0x0123456789ABCDEF
      = (0x01%byte :: 0x23%byte :: 0x45%byte :: 0x67%byte
          :: 0x89%byte :: 0xAB%byte :: 0xCD%byte :: 0xEF%byte :: [])%list
    /\ Word.W64.convert.into.bytes Endian.Little 0x0123456789ABCDEF
        = (0xEF%byte :: 0xCD%byte :: 0xAB%byte :: 0x89%byte
            :: 0x67%byte :: 0x45%byte :: 0x23%byte :: 0x01%byte :: [])%list
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_delivers_w64_bytes_section
  : forall (e : Endian) (x : Word.W64),
      Word.W64.convert.from.bytes e (Word.W64.convert.into.bytes e x) = Some x
  := Word.W64.Law.conversion.bytes.section.

Fail Example coding_machine_all_refuses_w64_literal_decimal
  : Word.W64
  := 200%w64.

Fail Example coding_machine_all_refuses_w64_literal_large
  : Word.W64
  := 0x10000000000000000%w64.

Example coding_machine_all_delivers_u64
  : U64
  := U64.One.

Example coding_machine_all_computes_u64_modulus
  : U64.modulus = 10000000000000000000000000000000000000000000000000000000000000000%nat_fast
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u64_carry
  : forall (carry : Bit) (x : U64) (y : U64),
      (Bit.convert.into.nat0.fast carry + (x : Nat0.Fast) + (y : Nat0.Fast)
        = (U64.modulus : Nat0.Fast)
          * Bit.convert.into.nat0.fast (\pi_1 (U64.add.with'.carry carry x y))
          + (\pi_2 (U64.add.with'.carry carry x y) : Nat0.Fast))%nat0_fast
  := U64.Law.conversion.carry.

Example coding_machine_all_delivers_u64_addition
  : forall (x : U64) (y : U64),
      (U64.convert.into.nat0.fast (x + y)%u64
        = ((x : Nat0.Fast) + (y : Nat0.Fast)) %.U64.modulus)%nat0_fast
  := U64.Law.conversion.addition.

Example coding_machine_all_delivers_u64_multiplication
  : forall (x : U64) (y : U64),
      (U64.convert.into.nat0.fast (x * y)%u64
        = ((x : Nat0.Fast) * (y : Nat0.Fast)) %.U64.modulus)%nat0_fast
  := U64.Law.conversion.multiplication.

Example coding_machine_all_delivers_u64_negation
  : forall (x : U64),
      (((((- x)%u64 : U64) : Nat0.Fast) + (x : Nat0.Fast)) %. U64.modulus = 0)%nat0_fast
  := U64.Law.conversion.negation.

Example coding_machine_all_delivers_u64_left_shift
  : forall (x : U64) (k : Nat0.Fast),
      (U64.convert.into.nat0.fast (U64.shift.left x k)
        = Nat0.Fast.shift.left x k %. U64.modulus)%nat0_fast
  := U64.Law.conversion.shifting.left.

Example coding_machine_all_delivers_u64_right_shift
  : forall (x : U64) (k : Nat0.Fast),
      U64.convert.into.nat0.fast (U64.shift.right x k) = Nat0.Fast.shift.right x k
  := U64.Law.conversion.shifting.right.

Example coding_machine_all_delivers_u64_section
  : forall (x : U64), U64.convert.from.nat0.fast (U64.convert.into.nat0.fast x) = x
  := U64.Law.conversion.section.

Example coding_machine_all_computes_u64_value
  : U64.convert.into.nat0.fast 10000000000000000000%u64
    = 1000101011000111001000110000010010001001111010000000000000000000%nat0_fast
  := Identity.reflexivity _.

Example coding_machine_all_computes_u64_convert_into_bin_signed
  : U64.convert.into.bin.signed 10000000000000000000%u64
    = 1000101011000111001000110000010010001001111010000000000000000000%b
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u64_distributivity
  : forall (x : U64) (y : U64) (z : U64),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%u64
  := U64.Law.multiplication.distributivity.over.addition.

Example coding_machine_all_computes_u64_reduction
  : U64.convert.from.nat0.fast
      10000000000000000000000000000000000000000000000000001000101110000%nat0_fast
    = 4464%u64
  := Identity.reflexivity _.

Example coding_machine_all_computes_u64_multiplication
  : (5000000000 * 5000000000 = 6553255926290448384)%u64
  := Identity.reflexivity _.

Example coding_machine_all_computes_u64_negation
  : (- U64.One = 18446744073709551615)%u64
  := Identity.reflexivity _.

Example coding_machine_all_computes_u64_carry_out
  : (\pi_1 (U64.add.with'.carry 0 18446744073709551615 1)) = 1%bit
  := Identity.reflexivity _.

Example coding_machine_all_computes_u64_comparison
  : (4294967295%u64 <=> 4294967296%u64) = Comparison.Less
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u64_division
  : forall (x : U64) (y : U64) (d : Nat.Fast),
      U64.convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map U64.convert.into.nat0.fast (x /. y)%u64 = Some ((x : Nat0.Fast) /. d)%nat0_fast
  := U64.Law.conversion.division.

Example coding_machine_all_delivers_u64_modulo
  : forall (x : U64) (y : U64) (d : Nat.Fast),
      U64.convert.into.nat0.fast y = Nat0.Fast.Positive d
      -> Option.map U64.convert.into.nat0.fast (x %. y)%u64 = Some ((x : Nat0.Fast) %. d)%nat0_fast
  := U64.Law.conversion.modulo.

Example coding_machine_all_delivers_u64_division_dividend_reconstruction
  : forall (x : U64) (y : U64) (q : U64) (r : U64),
      (x /. y)%u64 = Some q -> (x %. y)%u64 = Some r -> ((q * y) + r)%u64 = x
  := U64.Law.division.dividend.reconstruction.

Example coding_machine_all_delivers_u64_bin_signed_section
  : forall (x : U64), U64.convert.from.bin.signed (U64.convert.into.bin.signed x) = x
  := U64.Law.conversion.bin.signed.section.

Example coding_machine_all_computes_u64_division
  : (18446744073709551615 /. 4294967297)%u64 = Some 4294967295%u64
  := Identity.reflexivity _.

Example coding_machine_all_computes_u64_modulo
  : (18446744073709551615 %. 1000)%u64 = Some 615%u64
  := Identity.reflexivity _.

Example coding_machine_all_computes_u64_division_by_zero
  : (18446744073709551615 /. 0)%u64 = None
  := Identity.reflexivity _.

Example coding_machine_all_computes_u64_convert_from_bin_signed
  : U64.convert.from.bin.signed (-1)%b = 18446744073709551615%u64
  := Identity.reflexivity _.

Example coding_machine_all_reads_u64_literal_hexadecimal
  : 0xFFFFFFFFFFFFFFFF%u64
    = U64.introduction
        (Word.W64.introduction
          (Byte.not Byte.Zero) (Byte.not Byte.Zero) (Byte.not Byte.Zero) (Byte.not Byte.Zero)
          (Byte.not Byte.Zero) (Byte.not Byte.Zero) (Byte.not Byte.Zero) (Byte.not Byte.Zero))
  := Identity.reflexivity _.

Example coding_machine_all_reads_u64_literal_arithmetic
  : (10000000000000000000 + 10000000000000000000 = 1553255926290448384)%u64
  := Identity.reflexivity _.

Fail Example coding_machine_all_refuses_u64_literal_large
  : U64
  := 18446744073709551616%u64.

Fail Example coding_machine_all_refuses_u64_literal_long
  : U64
  := 999999999999999999999999%u64.

Example coding_machine_all_computes_u64_convert_into_bits
  : U64.convert.into.bits 0x0123456789ABCDEF = 0x0123456789ABCDEF%w64
  := Identity.reflexivity _.

Example coding_machine_all_computes_u64_convert_from_bits
  : U64.convert.from.bits 0x0123456789ABCDEF%w64 = 0x0123456789ABCDEF%u64
  := Identity.reflexivity _.

Example coding_machine_all_delivers_u64_bits_retraction
  : forall (w : Word.W64), U64.convert.into.bits (U64.convert.from.bits w) = w
  := U64.Law.conversion.bits.retraction.

Example coding_machine_all_delivers_u64_bits_section
  : forall (x : U64), U64.convert.from.bits (U64.convert.into.bits x) = x
  := U64.Law.conversion.bits.section.

Example coding_machine_all_delivers_coercion_u64_to_nat0_fast
  : forall (x : U64),
      Nat0.Fast.add x x
        = Nat0.Fast.add (U64.convert.into.nat0.fast x) (U64.convert.into.nat0.fast x).
Proof.
  intro x.
  quod idem est.
Qed.

Example coding_machine_all_delivers_i64
  : I64
  := I64.One.

Example coding_machine_all_computes_i64_modulus
  : I64.modulus = 10000000000000000000000000000000000000000000000000000000000000000%nat_fast
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i64_addition
  : forall (x : I64) (y : I64),
      (\pi_1 (I64.add.with'.overflow x y)) = 0%bit ->
      I64.convert.into.bin.signed (x + y)%i64 = ((x : Bin.Signed) + (y : Bin.Signed))%b
  := I64.Law.conversion.addition.

Example coding_machine_all_delivers_i64_section
  : forall (x : I64), I64.convert.from.bin.signed (I64.convert.into.bin.signed x) = x
  := I64.Law.conversion.section.

Example coding_machine_all_delivers_i64_reinterpretation_section
  : forall (x : I64), I64.convert.from.nat0.fast (I64.reinterpret.unsigned x) = x
  := I64.Law.reinterpretation.section.

Example coding_machine_all_computes_i64_value
  : I64.convert.into.bin.signed (-1000000000000)%i64 = (-1110100011010100101001010001000000000000)%b
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_convert_from_bin_signed
  : I64.convert.from.bin.signed 1000101011000111001000110000010010001001111010000000000000000000%b
    = (-8446744073709551616)%i64
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i64_division_positive
  : forall (x : I64) (y : I64) (d : Nat.Fast),
      I64.convert.into.bin.signed y = Bin.Signed.Positive d
        -> Option.map I64.convert.into.bin.signed (x /. y)%i64 = Some ((x : Bin.Signed) /. d)%b
  := I64.Law.conversion.division.positive.

Example coding_machine_all_delivers_i64_division_negative
  : forall (x : I64) (y : I64) (d : Nat.Fast),
      I64.convert.into.bin.signed y = Bin.Signed.Negative d
      ->
        ~ (I64.convert.into.bin.signed x
          = (-1000000000000000000000000000000000000000000000000000000000000000)%b
            /\ d = Nat.Fast.Unity)
      -> Option.map I64.convert.into.bin.signed (x /. y)%i64
        = Some (Bin.Signed.negate ((x : Bin.Signed) /. d)%b)
  := I64.Law.conversion.division.negative.

Example coding_machine_all_delivers_i64_retraction_nonnegative
  : forall (n : Nat0.Fast),
      (n < 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast
      -> I64.convert.into.bin.signed
        (I64.convert.from.bin.signed (Bin.Signed.convert.from.nat0.fast n))
        = Bin.Signed.convert.from.nat0.fast n
  := I64.Law.conversion.retraction.nonnegative.

Example coding_machine_all_delivers_i64_retraction_negative
  : forall (p : Nat.Fast),
      (p <= 1000000000000000000000000000000000000000000000000000000000000000)%nat0_fast
      -> I64.convert.into.bin.signed (I64.convert.from.bin.signed (Bin.Signed.Negative p))
        = Bin.Signed.Negative p
  := I64.Law.conversion.retraction.negative.

Example coding_machine_all_computes_i64_division
  : ((-9000000000000000000) /. 7)%i64 = Some (-1285714285714285714)%i64
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_division_by_negative
  : (9000000000000000000 /. (-7))%i64 = Some (-1285714285714285714)%i64
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_division_overflow
  : ((-9223372036854775808) /. (-1))%i64 = Some (-9223372036854775808)%i64
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_division_by_zero
  : (1000 /. 0)%i64 = None
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i64_modulo_positive
  : forall (x : I64) (y : I64) (d : Nat.Fast),
      I64.convert.into.bin.signed y = Bin.Signed.Positive d
        -> Option.map I64.convert.into.bin.signed (x %. y)%i64 = Some ((x : Bin.Signed) %. d)%b
  := I64.Law.conversion.modulo.positive.

Example coding_machine_all_delivers_i64_modulo_negative
  : forall (x : I64) (y : I64) (d : Nat.Fast),
      I64.convert.into.bin.signed y = Bin.Signed.Negative d
        -> Option.map I64.convert.into.bin.signed (x %. y)%i64 = Some ((x : Bin.Signed) %. d)%b
  := I64.Law.conversion.modulo.negative.

Example coding_machine_all_computes_i64_modulo
  : ((-9000000000000000000) %. 7)%i64 = Some (-2)%i64
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_modulo_by_negative
  : (9000000000000000000 %. (-7))%i64 = Some 2%i64
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_modulo_minimum
  : ((-9223372036854775808) %. (-1))%i64 = Some 0%i64
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_modulo_by_zero
  : (1000 %. 0)%i64 = None
  := Identity.reflexivity _.

Example coding_machine_all_delivers_i64_division_dividend_reconstruction
  : forall (x : I64) (y : I64) (q : I64) (r : I64),
      (x /. y)%i64 = Some q -> (x %. y)%i64 = Some r -> ((q * y) + r)%i64 = x
  := I64.Law.division.dividend.reconstruction.

Example coding_machine_all_delivers_i64_distributivity
  : forall (x : I64) (y : I64) (z : I64),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%i64
  := I64.Law.multiplication.distributivity.over.addition.

Example coding_machine_all_reads_i64_literal_bounds
  : I64.convert.into.bin.signed (-9223372036854775808)%i64
      = (-1000000000000000000000000000000000000000000000000000000000000000)%b
    /\ I64.convert.into.bin.signed 9223372036854775807%i64
        = 111111111111111111111111111111111111111111111111111111111111111%b
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_i64_wrap
  : (9223372036854775807 + 1 = -9223372036854775808)%i64
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_overflow
  : (\pi_1 (I64.add.with'.overflow 9223372036854775807 1)) = 1%bit
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_no_overflow
  : (\pi_1 (I64.add.with'.overflow 1000000000000 (-500000000000))) = 0%bit
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_multiplication
  : ((-5000000000) * 5000000000 = -6553255926290448384)%i64
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_negation
  : (- (-9223372036854775808) = -9223372036854775808)%i64
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_signed_comparison
  : ((-1)%i64 <=> 1%i64) = Comparison.Less
  := Identity.reflexivity _.

Example coding_machine_all_computes_i64_arithmetic_shift
  : I64.shift.right (-4) 1%nat0_fast = (-2)%i64 /\ I64.shift.right (-1) 111111%nat0_fast = (-1)%i64
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_reads_i64_literal_hexadecimal
  : 0x7FFFFFFFFFFFFFFF%i64 = 9223372036854775807%i64
  := Identity.reflexivity _.

Fail Example coding_machine_all_refuses_i64_literal_large
  : I64
  := 9223372036854775808%i64.

Fail Example coding_machine_all_refuses_i64_literal_small
  : I64
  := (-9223372036854775809)%i64.

Example coding_machine_all_delivers_i64_bits_retraction
  : forall (w : Word.W64), I64.convert.into.bits (I64.convert.from.bits w) = w
  := I64.Law.conversion.bits.retraction.

Example coding_machine_all_delivers_i64_bits_section
  : forall (x : I64), I64.convert.from.bits (I64.convert.into.bits x) = x
  := I64.Law.conversion.bits.section.

Example coding_machine_all_delivers_i64_conversion_shifting_right_halving
  : forall (x : I64),
      I64.convert.into.bin.signed x
      = (10 * I64.convert.into.bin.signed (I64.shift.right x 1%nat0_fast)
          + Bin.Signed.convert.from.nat0.fast
              (I64.reinterpret.unsigned x %. 10%nat_fast)%nat0_fast)%b
  := I64.Law.conversion.shifting.right.halving.

Example coding_machine_all_delivers_coercion_i64_to_bin_signed
  : forall (x : I64), Bin.Signed.negate x = Bin.Signed.negate (I64.convert.into.bin.signed x).
Proof.
  intro x.
  quod idem est.
Qed.

Example coding_machine_all_computes_w64_reinterpretation
  : I64.convert.from.bits (U64.convert.into.bits 18446744073709551615) = (-1)%i64
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w128
  : Word.W128
  := Word.W128.Zero.

Example coding_machine_all_delivers_w128_notation
  : forall (x : Word.W128) (y : Word.W128), (x \or y)%w128 = (y \or x)%w128
  := Word.W128.Law.or.commutativity.

Example coding_machine_all_binds_w128_scope
  : forall (x : Word.W128), Word.W128.not (\not x) = x
  := Word.W128.Law.not.involution.

Example coding_machine_all_delivers_w128_rotation_inverse
  : forall (x : Word.W128) (k : Nat0.Fast), Word.W128.rotate.left (Word.W128.rotate.right x k) k = x
  := Word.W128.Law.rotation.right.inverse.

Example coding_machine_all_reads_w128_literal
  : 0x000102030405060708090A0B0C0D0E0F%w128
    = Word.W128.introduction
        0x00%byte 0x01%byte 0x02%byte 0x03%byte 0x04%byte 0x05%byte 0x06%byte 0x07%byte
        0x08%byte 0x09%byte 0x0A%byte 0x0B%byte 0x0C%byte 0x0D%byte 0x0E%byte 0x0F%byte
  := Identity.reflexivity _.

Example coding_machine_all_computes_w128_xor_of_equals
  : (0x0123456789ABCDEF0123456789ABCDEF \xor 0x0123456789ABCDEF0123456789ABCDEF)%w128 = 0x0%w128
  := Identity.reflexivity _.

Example coding_machine_all_computes_w128_xor
  : Word.W128.xor 0xFF 0xF0 = 0x0F%w128
  := Identity.reflexivity _.

Example coding_machine_all_computes_w128_shift_right
  : Word.W128.shift.right 0x80000000000000000000000000000000 1111111%nat0_fast = 0x1%w128
  := Identity.reflexivity _.

Example coding_machine_all_computes_w128_rotate_left
  : Word.W128.rotate.left 0x80000000000000000000000000000001 1%nat0_fast = 0x3%w128
  := Identity.reflexivity _.

Example coding_machine_all_delivers_w128_bytes_section
  : forall (e : Endian) (x : Word.W128),
      Word.W128.convert.from.bytes e (Word.W128.convert.into.bytes e x) = Some x
  := Word.W128.Law.conversion.bytes.section.

Fail Example coding_machine_all_refuses_w128_literal_decimal
  : Word.W128
  := 200%w128.

Fail Example coding_machine_all_refuses_w128_literal_large
  : Word.W128
  := 0x100000000000000000000000000000000%w128.

Example coding_machine_all_delivers_u8_ordered
  : forall (x : U8) (y : U8), (x < y)%u8 \/ x = y \/ (y < x)%u8
  := Ordered.trichotomy.

Example coding_machine_all_delivers_u16_ordered
  : forall (x : U16) (y : U16), (x < y)%u16 \/ x = y \/ (y < x)%u16
  := Ordered.trichotomy.

Example coding_machine_all_delivers_u32_ordered
  : forall (x : U32) (y : U32), (x < y)%u32 \/ x = y \/ (y < x)%u32
  := Ordered.trichotomy.

Example coding_machine_all_delivers_u64_ordered
  : forall (x : U64) (y : U64), (x < y)%u64 \/ x = y \/ (y < x)%u64
  := Ordered.trichotomy.

Example coding_machine_all_delivers_i8_ordered
  : forall (x : I8) (y : I8), (x < y)%i8 \/ x = y \/ (y < x)%i8
  := Ordered.trichotomy.

Example coding_machine_all_delivers_i16_ordered
  : forall (x : I16) (y : I16), (x < y)%i16 \/ x = y \/ (y < x)%i16
  := Ordered.trichotomy.

Example coding_machine_all_delivers_i32_ordered
  : forall (x : I32) (y : I32), (x < y)%i32 \/ x = y \/ (y < x)%i32
  := Ordered.trichotomy.

Example coding_machine_all_delivers_i64_ordered
  : forall (x : I64) (y : I64), (x < y)%i64 \/ x = y \/ (y < x)%i64
  := Ordered.trichotomy.

Example coding_machine_all_computes_u8_subtraction
  : (3 - 5)%u8 = U8.negate 2%u8 /\ ((10 - 3) - 2)%u8 = 5%u8
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_delivers_u8_subtraction_specification
  : forall (x : U8) (y : U8), (x - y = x + (- y))%u8
  := U8.Law.subtraction.specification.

Example coding_machine_all_delivers_u8_subtraction_inversion_addition
  : forall (x : U8) (y : U8), ((x + y) - y = x)%u8
  := U8.Law.subtraction.inversion.addition.

Example coding_machine_all_delivers_u8_addition_inversion_subtraction
  : forall (x : U8) (y : U8), ((x - y) + y = x)%u8
  := U8.Law.addition.inversion.subtraction.

Example coding_machine_all_delivers_u8_subtraction_right_identity
  : forall (x : U8), (x - U8.Zero = x)%u8
  := U8.Law.subtraction.right.identity.

Example coding_machine_all_computes_u16_subtraction
  : (3 - 5)%u16 = U16.negate 2%u16 /\ ((10 - 3) - 2)%u16 = 5%u16
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_delivers_u16_subtraction_specification
  : forall (x : U16) (y : U16), (x - y = x + (- y))%u16
  := U16.Law.subtraction.specification.

Example coding_machine_all_delivers_u16_subtraction_inversion_addition
  : forall (x : U16) (y : U16), ((x + y) - y = x)%u16
  := U16.Law.subtraction.inversion.addition.

Example coding_machine_all_delivers_u16_addition_inversion_subtraction
  : forall (x : U16) (y : U16), ((x - y) + y = x)%u16
  := U16.Law.addition.inversion.subtraction.

Example coding_machine_all_delivers_u16_subtraction_right_identity
  : forall (x : U16), (x - U16.Zero = x)%u16
  := U16.Law.subtraction.right.identity.

Example coding_machine_all_computes_u32_subtraction
  : (3 - 5)%u32 = U32.negate 2%u32 /\ ((10 - 3) - 2)%u32 = 5%u32
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_delivers_u32_subtraction_specification
  : forall (x : U32) (y : U32), (x - y = x + (- y))%u32
  := U32.Law.subtraction.specification.

Example coding_machine_all_delivers_u32_subtraction_inversion_addition
  : forall (x : U32) (y : U32), ((x + y) - y = x)%u32
  := U32.Law.subtraction.inversion.addition.

Example coding_machine_all_delivers_u32_addition_inversion_subtraction
  : forall (x : U32) (y : U32), ((x - y) + y = x)%u32
  := U32.Law.addition.inversion.subtraction.

Example coding_machine_all_delivers_u32_subtraction_right_identity
  : forall (x : U32), (x - U32.Zero = x)%u32
  := U32.Law.subtraction.right.identity.

Example coding_machine_all_computes_u64_subtraction
  : (3 - 5)%u64 = U64.negate 2%u64 /\ ((10 - 3) - 2)%u64 = 5%u64
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_delivers_u64_subtraction_specification
  : forall (x : U64) (y : U64), (x - y = x + (- y))%u64
  := U64.Law.subtraction.specification.

Example coding_machine_all_delivers_u64_subtraction_inversion_addition
  : forall (x : U64) (y : U64), ((x + y) - y = x)%u64
  := U64.Law.subtraction.inversion.addition.

Example coding_machine_all_delivers_u64_addition_inversion_subtraction
  : forall (x : U64) (y : U64), ((x - y) + y = x)%u64
  := U64.Law.addition.inversion.subtraction.

Example coding_machine_all_delivers_u64_subtraction_right_identity
  : forall (x : U64), (x - U64.Zero = x)%u64
  := U64.Law.subtraction.right.identity.

Example coding_machine_all_computes_i8_subtraction
  : (3 - 5)%i8 = (-2)%i8 /\ ((10 - 3) - 2)%i8 = 5%i8
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_delivers_i8_subtraction_specification
  : forall (x : I8) (y : I8), (x - y = x + (- y))%i8
  := I8.Law.subtraction.specification.

Example coding_machine_all_delivers_i8_subtraction_inversion_addition
  : forall (x : I8) (y : I8), ((x + y) - y = x)%i8
  := I8.Law.subtraction.inversion.addition.

Example coding_machine_all_delivers_i8_addition_inversion_subtraction
  : forall (x : I8) (y : I8), ((x - y) + y = x)%i8
  := I8.Law.addition.inversion.subtraction.

Example coding_machine_all_delivers_i8_subtraction_right_identity
  : forall (x : I8), (x - I8.Zero = x)%i8
  := I8.Law.subtraction.right.identity.

Example coding_machine_all_computes_i16_subtraction
  : (3 - 5)%i16 = (-2)%i16 /\ ((10 - 3) - 2)%i16 = 5%i16
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_delivers_i16_subtraction_specification
  : forall (x : I16) (y : I16), (x - y = x + (- y))%i16
  := I16.Law.subtraction.specification.

Example coding_machine_all_delivers_i16_subtraction_inversion_addition
  : forall (x : I16) (y : I16), ((x + y) - y = x)%i16
  := I16.Law.subtraction.inversion.addition.

Example coding_machine_all_delivers_i16_addition_inversion_subtraction
  : forall (x : I16) (y : I16), ((x - y) + y = x)%i16
  := I16.Law.addition.inversion.subtraction.

Example coding_machine_all_delivers_i16_subtraction_right_identity
  : forall (x : I16), (x - I16.Zero = x)%i16
  := I16.Law.subtraction.right.identity.

Example coding_machine_all_computes_i32_subtraction
  : (3 - 5)%i32 = (-2)%i32 /\ ((10 - 3) - 2)%i32 = 5%i32
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_delivers_i32_subtraction_specification
  : forall (x : I32) (y : I32), (x - y = x + (- y))%i32
  := I32.Law.subtraction.specification.

Example coding_machine_all_delivers_i32_subtraction_inversion_addition
  : forall (x : I32) (y : I32), ((x + y) - y = x)%i32
  := I32.Law.subtraction.inversion.addition.

Example coding_machine_all_delivers_i32_addition_inversion_subtraction
  : forall (x : I32) (y : I32), ((x - y) + y = x)%i32
  := I32.Law.addition.inversion.subtraction.

Example coding_machine_all_delivers_i32_subtraction_right_identity
  : forall (x : I32), (x - I32.Zero = x)%i32
  := I32.Law.subtraction.right.identity.

Example coding_machine_all_computes_i64_subtraction
  : (3 - 5)%i64 = (-2)%i64 /\ ((10 - 3) - 2)%i64 = 5%i64
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_delivers_i64_subtraction_specification
  : forall (x : I64) (y : I64), (x - y = x + (- y))%i64
  := I64.Law.subtraction.specification.

Example coding_machine_all_delivers_i64_subtraction_inversion_addition
  : forall (x : I64) (y : I64), ((x + y) - y = x)%i64
  := I64.Law.subtraction.inversion.addition.

Example coding_machine_all_delivers_i64_addition_inversion_subtraction
  : forall (x : I64) (y : I64), ((x - y) + y = x)%i64
  := I64.Law.addition.inversion.subtraction.

Example coding_machine_all_delivers_i64_subtraction_right_identity
  : forall (x : I64), (x - I64.Zero = x)%i64
  := I64.Law.subtraction.right.identity.

Example coding_machine_all_delivers_f32
  : F32
  := F32.zero.positive.

Example coding_machine_all_computes_f32_classify_negative_zero
  : F32.classify (F32.convert.from.bits 0x80000000%u32) = IEEE754.Classification.NegativeZero
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_classify_positive_subnormal
  : F32.classify (F32.convert.from.bits 0x00000001%u32) = IEEE754.Classification.PositiveSubnormal
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_classify_positive_normal
  : F32.classify (F32.convert.from.bits 0x3F800000%u32) = IEEE754.Classification.PositiveNormal
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_classify_positive_infinity
  : F32.classify (F32.convert.from.bits 0x7F800000%u32) = IEEE754.Classification.PositiveInfinity
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_classify_quiet_nan
  : F32.classify (F32.convert.from.bits 0x7FC00000%u32) = IEEE754.Classification.QuietNaN
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_classify_signaling_nan
  : F32.classify (F32.convert.from.bits 0x7F800001%u32) = IEEE754.Classification.SignalingNaN
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_convert_into_representation
  : F32.convert.into.representation (F32.convert.from.bits 0x3F800000%u32)
      = F32.Representation.Finite 0 100000000000000000000000%nat0_fast (-10111)%b \verum
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_nan_quiet
  : F32.convert.into.bits F32.nan.quiet = 0x7FC00000%u32
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_test_sign_minus
  : F32.test.sign.minus F32.infinity.negative = true
    /\ F32.test.sign.minus (F32.convert.from.bits 0xFFC00000%u32) = true
    /\ F32.test.sign.minus (F32.convert.from.bits 0x7FC00000%u32) = false
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example coding_machine_all_computes_f32_test_nan_signaling
  : F32.test.nan.signaling (F32.convert.from.bits 0x7F800001%u32) = true
  := Identity.reflexivity _.

Example coding_machine_all_delivers_f32_conversion_representation_retraction
  : forall (r : F32.Representation),
      F32.convert.into.representation (F32.convert.from.representation r) = r
  := F32.Law.conversion.representation.retraction.

Example coding_machine_all_delivers_f32_conversion_representation_section
  : forall (x : F32), F32.convert.from.representation (F32.convert.into.representation x) = x
  := F32.Law.conversion.representation.section.

Example coding_machine_all_delivers_f32_narrowing_rational_failure
  : forall (x : F32), F32.convert.into.rational x = None <-> F32.test.finite x = false
  := F32.Law.narrowing.rational.failure.

Example coding_machine_all_delivers_f32_conversion_representation_injectivity
  : forall (x : F32) (y : F32),
      F32.convert.into.representation x = F32.convert.into.representation y -> x = y
  := F32.Law.conversion.representation.injectivity.

Example coding_machine_all_delivers_f32_negation_involution
  : forall (x : F32), F32.negate (F32.negate x) = x
  := F32.Law.negation.involution.

Example coding_machine_all_delivers_f32_negation_sign
  : forall (x : F32), F32.test.sign.minus (F32.negate x) = \not (F32.test.sign.minus x)
  := F32.Law.negation.sign.

Example coding_machine_all_computes_f32_round_ties_even_tie
  : F32.convert.into.representation
      (F32.round.ties.even 0 16777217%nat0_fast_decimal 1%nat_fast 0%b)
      = F32.Representation.Finite 0 8388608%nat0_fast_decimal 1%b \verum
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_round_ties_away_tie
  : F32.convert.into.representation
      (F32.round.ties.away 0 16777217%nat0_fast_decimal 1%nat_fast 0%b)
      = F32.Representation.Finite 0 8388609%nat0_fast_decimal 1%b \verum
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_round_ties_even_underflow
  : F32.round.ties.even
      0 1%nat0_fast (2%nat_fast_decimal ^ 150%nat_fast_decimal)%nat_fast 0%b
      = F32.zero.positive
    /\ F32.round.ties.even
        1 1%nat0_fast (2%nat_fast_decimal ^ 150%nat_fast_decimal)%nat_fast 0%b
        = F32.zero.negative
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_f32_round_ties_away_underflow
  : F32.convert.into.representation
      (F32.round.ties.away
        0 1%nat0_fast (2%nat_fast_decimal ^ 150%nat_fast_decimal)%nat_fast 0%b)
      = F32.Representation.Finite 0 1%nat0_fast (- (149%nat0_fast_decimal : Bin.Signed))%b \verum
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_round_overflow
  : F32.round.ties.even
      0 (2%nat0_fast_decimal ^ 128%nat0_fast_decimal)%nat0_fast 1%nat_fast 0%b
      = F32.infinity.positive
    /\ F32.round.ties.away
        0 (2%nat0_fast_decimal ^ 128%nat0_fast_decimal)%nat0_fast 1%nat_fast 0%b
        = F32.infinity.positive
    /\ F32.round.ties.even
        1 (2%nat0_fast_decimal ^ 128%nat0_fast_decimal)%nat0_fast 1%nat_fast 0%b
        = F32.infinity.negative
    /\ F32.round.ties.away
        1 (2%nat0_fast_decimal ^ 128%nat0_fast_decimal)%nat0_fast 1%nat_fast 0%b
        = F32.infinity.negative
  := (Identity.reflexivity _) \conj
      ((Identity.reflexivity _) \conj
        ((Identity.reflexivity _) \conj (Identity.reflexivity _))).

Example coding_machine_all_computes_f32_round_ties_even_representable
  : F32.convert.into.representation
      (F32.round.ties.even 0 3%nat0_fast_decimal 1%nat_fast 0%b)
      = F32.Representation.Finite
          0 12582912%nat0_fast_decimal (- (22%nat0_fast_decimal : Bin.Signed))%b \verum
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_add
  : F32.convert.into.bits
      (F32.add IEEE754.Rounding.TiesToEven
        (F32.convert.from.bits 0x3DCCCCCD%u32) (F32.convert.from.bits 0x3E4CCCCD%u32))
      = 0x3E99999A%u32
  := Identity.reflexivity _.

Example coding_machine_all_delivers_f64
  : F64
  := F64.zero.positive.

Example coding_machine_all_computes_f64_classify_negative_zero
  : F64.classify (F64.convert.from.bits 0x8000000000000000%u64)
      = IEEE754.Classification.NegativeZero
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_classify_positive_subnormal
  : F64.classify (F64.convert.from.bits 0x0000000000000001%u64)
      = IEEE754.Classification.PositiveSubnormal
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_classify_positive_normal
  : F64.classify (F64.convert.from.bits 0x3FF0000000000000%u64)
      = IEEE754.Classification.PositiveNormal
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_classify_positive_infinity
  : F64.classify (F64.convert.from.bits 0x7FF0000000000000%u64)
      = IEEE754.Classification.PositiveInfinity
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_classify_quiet_nan
  : F64.classify (F64.convert.from.bits 0x7FF8000000000000%u64) = IEEE754.Classification.QuietNaN
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_classify_signaling_nan
  : F64.classify (F64.convert.from.bits 0x7FF0000000000001%u64)
      = IEEE754.Classification.SignalingNaN
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_convert_into_representation
  : F64.convert.into.representation (F64.convert.from.bits 0x3FF0000000000000%u64)
      = F64.Representation.Finite
          0 10000000000000000000000000000000000000000000000000000%nat0_fast (-110100)%b \verum
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_nan_quiet
  : F64.convert.into.bits F64.nan.quiet = 0x7FF8000000000000%u64
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_test_sign_minus
  : F64.test.sign.minus (F64.convert.from.bits 0xFFF8000000000000%u64) = true
    /\ F64.test.sign.minus (F64.convert.from.bits 0x7FF8000000000000%u64) = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_delivers_f64_conversion_representation_retraction
  : forall (r : F64.Representation),
      F64.convert.into.representation (F64.convert.from.representation r) = r
  := F64.Law.conversion.representation.retraction.

Example coding_machine_all_delivers_f64_conversion_representation_section
  : forall (x : F64), F64.convert.from.representation (F64.convert.into.representation x) = x
  := F64.Law.conversion.representation.section.

Example coding_machine_all_computes_f64_round_ties_even_tie
  : F64.convert.into.representation
      (F64.round.ties.even 0 9007199254740995%nat0_fast_decimal 1%nat_fast 0%b)
      = F64.Representation.Finite 0 4503599627370498%nat0_fast_decimal 1%b \verum
    /\ F64.convert.into.representation
        (F64.round.ties.even 0 9007199254740997%nat0_fast_decimal 1%nat_fast 0%b)
        = F64.Representation.Finite 0 4503599627370498%nat0_fast_decimal 1%b \verum
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_f64_round_ties_away_tie
  : F64.convert.into.representation
      (F64.round.ties.away 0 9007199254740997%nat0_fast_decimal 1%nat_fast 0%b)
      = F64.Representation.Finite 0 4503599627370499%nat0_fast_decimal 1%b \verum
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_add
  : F64.convert.into.bits
      (F64.add IEEE754.Rounding.TiesToEven
        (F64.convert.from.bits 0x3FB999999999999A%u64)
        (F64.convert.from.bits 0x3FC999999999999A%u64))
      = 0x3FD3333333333334%u64
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_add_zero
  : F64.add IEEE754.Rounding.TiesToEven F64.zero.negative F64.zero.positive = F64.zero.positive
    /\ F64.add IEEE754.Rounding.TiesToEven F64.zero.negative F64.zero.negative = F64.zero.negative
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_f64_sub_nan
  : F64.sub IEEE754.Rounding.TiesToEven F64.infinity.positive F64.infinity.positive = F64.nan.quiet
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_mul_nan
  : F64.mul IEEE754.Rounding.TiesToEven F64.zero.positive F64.infinity.positive = F64.nan.quiet
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_div
  : F64.convert.into.bits
      (F64.div IEEE754.Rounding.TiesToEven
        (F64.convert.from.bits 0x3FF0000000000000%u64)
        (F64.convert.from.bits 0x4008000000000000%u64))
      = 0x3FD5555555555555%u64
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_div_nan
  : F64.div IEEE754.Rounding.TiesToEven F64.zero.positive F64.zero.positive = F64.nan.quiet
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_div_infinity
  : F64.div IEEE754.Rounding.TiesToEven
      (F64.convert.from.bits 0x3FF0000000000000%u64) F64.zero.positive
      = F64.infinity.positive
    /\ F64.div IEEE754.Rounding.TiesToEven
        (F64.convert.from.bits 0x3FF0000000000000%u64) F64.zero.negative
        = F64.infinity.negative
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_f64_root_square
  : F64.convert.into.bits
      (F64.root.square IEEE754.Rounding.TiesToEven (F64.convert.from.bits 0x4000000000000000%u64))
      = 0x3FF6A09E667F3BCD%u64
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_root_square_nan
  : F64.root.square IEEE754.Rounding.TiesToEven (F64.convert.from.bits 0xBFF0000000000000%u64)
      = F64.nan.quiet
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_root_square_zero
  : F64.root.square IEEE754.Rounding.TiesToEven F64.zero.negative = F64.zero.negative
  := Identity.reflexivity _.

Example coding_machine_all_delivers_f32_ordered
  : forall (x : F32) (y : F32), F32.totalOrder.LessThan x y \/ x = y \/ F32.totalOrder.LessThan y x
  := Ordered.trichotomy.

Example coding_machine_all_delivers_f64_ordered
  : forall (x : F64) (y : F64), F64.totalOrder.LessThan x y \/ x = y \/ F64.totalOrder.LessThan y x
  := Ordered.trichotomy.

Example coding_machine_all_computes_f32_totalOrder_zero
  : (F32.zero.negative <=> F32.zero.positive) = Comparison.Less
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_totalOrder_nan
  : (F32.infinity.positive <=> F32.nan.quiet) = Comparison.Less
    /\ ((F32.convert.from.bits 0xFFC00000%u32) <=> F32.infinity.negative)
        = Comparison.Less
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_f32_totalOrder_numbers
  : ((F32.convert.from.bits 0x3F800000%u32) <=> (F32.convert.from.bits 0x40000000%u32))
      = Comparison.Less
    /\ ((F32.convert.from.bits 0xC0000000%u32) <=> (F32.convert.from.bits 0xBF800000%u32))
        = Comparison.Less
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_f64_totalOrder_zero
  : (F64.zero.negative <=> F64.zero.positive) = Comparison.Less
  := Identity.reflexivity _.

Example coding_machine_all_computes_f32_numeric_compare
  : F32.numeric.compare F32.zero.negative F32.zero.positive = Some Comparison.Equal
    /\ F32.numeric.compare F32.nan.quiet F32.nan.quiet = None
    /\ F32.numeric.compare
        (F32.convert.from.bits 0x40000000%u32) (F32.convert.from.bits 0x3F800000%u32)
        = Some Comparison.Greater
  := (Identity.reflexivity _) \conj ((Identity.reflexivity _) \conj (Identity.reflexivity _)).

Example coding_machine_all_computes_f64_numeric_compare
  : F64.numeric.compare F64.infinity.negative F64.zero.positive = Some Comparison.Less
  := Identity.reflexivity _.

Example coding_machine_all_delivers_f32_comparison_totalOrder_agreement
  : forall (x : F32) (y : F32) (qx : Rational.Rational) (qy : Rational.Rational),
      F32.convert.into.rational x = Some qx
      -> F32.convert.into.rational y = Some qy
      -> Rational.Rational.LessThan qx qy
      -> F32.totalOrder.LessThan x y
  := F32.Law.comparison.totalOrder.agreement.

Example coding_machine_all_delivers_f32_comparison_totalOrder_monotonicity
  : forall (x : F32) (y : F32) (qx : Rational.Rational) (qy : Rational.Rational),
      F32.convert.into.rational x = Some qx
      -> F32.convert.into.rational y = Some qy
      -> F32.totalOrder.LessThan x y
      -> Rational.Rational.LessThan qx qy \/ (F32.test.zero x = true /\ F32.test.zero y = true)
  := F32.Law.comparison.totalOrder.monotonicity.

Example coding_machine_all_delivers_f32_comparison_totalOrder_nan_positive
  : forall (x : F32),
      F32.test.nan x = true
      -> F32.test.sign.minus x = false
      -> F32.totalOrder.LessThan F32.infinity.positive x
  := F32.Law.comparison.totalOrder.nan.positive.

Example coding_machine_all_delivers_f64_comparison_totalOrder_nan_negative
  : forall (x : F64),
      F64.test.nan x = true
      -> F64.test.sign.minus x = true
      -> F64.totalOrder.LessThan x F64.infinity.negative
  := F64.Law.comparison.totalOrder.nan.negative.

Example coding_machine_all_delivers_f32_comparison_numeric_agreement
  : forall (x : F32) (y : F32) (qx : Rational.Rational) (qy : Rational.Rational),
      F32.convert.into.rational x = Some qx
      -> F32.convert.into.rational y = Some qy
      -> F32.numeric.compare x y = Some (qx <=> qy)
  := F32.Law.comparison.numeric.agreement.

Example coding_machine_all_delivers_f64_comparison_numeric_nan
  : forall (x : F64) (y : F64),
      F64.test.nan x = true \/ F64.test.nan y = true -> F64.numeric.compare x y = None
  := F64.Law.comparison.numeric.nan.

Example coding_machine_all_delivers_f32_comparison_numeric_reflexivity
  : forall (x : F32), F32.test.nan x = false -> F32.numeric.compare x x = Some Comparison.Equal
  := F32.Law.comparison.numeric.reflexivity.

Example coding_machine_all_delivers_f64_comparison_numeric_antisymmetry
  : forall (x : F64) (y : F64),
      F64.numeric.compare x y = Option.map Comparison.transpose (F64.numeric.compare y x)
  := F64.Law.comparison.numeric.antisymmetry.

Example coding_machine_all_delivers_f32_comparison_numeric_infinity_positive
  : forall (x : F32),
      F32.test.nan x = false
      -> x = F32.infinity.positive
        \/ F32.numeric.compare x F32.infinity.positive = Some Comparison.Less
  := F32.Law.comparison.numeric.infinity.positive.

Example coding_machine_all_delivers_f64_comparison_numeric_infinity_negative
  : forall (x : F64),
      F64.test.nan x = false
      -> x = F64.infinity.negative
        \/ F64.numeric.compare F64.infinity.negative x = Some Comparison.Less
  := F64.Law.comparison.numeric.infinity.negative.

Example coding_machine_all_computes_byte_and
  : (0xF0 \and 0x3C)%byte = 0x30%byte
  := Identity.reflexivity _.

Example coding_machine_all_computes_w64_and
  : (0x00000000FFFFFFFF \and 0x0F0F0F0F0F0F0F0F)%w64 = 0x000000000F0F0F0F%w64
  := Identity.reflexivity _.

Example coding_machine_all_computes_w128_and
  : (0x0000000000000000FFFFFFFFFFFFFFFF \and 0x0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F)%w128
    = 0x00000000000000000F0F0F0F0F0F0F0F%w128
  := Identity.reflexivity _.

Example coding_machine_all_computes_byte_not
  : \not 0xF0%byte = 0x0F%byte
  := Identity.reflexivity _.

Example coding_machine_all_computes_byte_or
  : (0xF0 \or 0x3C)%byte = 0xFC%byte
  := Identity.reflexivity _.

Example coding_machine_all_computes_byte_xor
  : (0xF0 \xor 0x3C)%byte = 0xCC%byte
  := Identity.reflexivity _.

Example coding_machine_all_computes_byte_nand
  : (0xF0 \nand 0x3C)%byte = 0xCF%byte
  := Identity.reflexivity _.

Example coding_machine_all_computes_w16_implies
  : (0x00FF \implies 0x0F0F)%w16 = 0xFF0F%w16
  := Identity.reflexivity _.

Example coding_machine_all_computes_u16_arithmetic
  : (7 + 3)%u16 = 10%u16
    /\ (3 - 7)%u16 = 65532%u16
    /\ (7 * 3)%u16 = 21%u16
    /\ (7 /. 3)%u16 = Some 2%u16
    /\ (7 %. 3)%u16 = Some 1%u16
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_i16_arithmetic
  : (7 + (-3))%i16 = 4%i16
    /\ (3 - 7)%i16 = (-4)%i16
    /\ ((-7) * 3)%i16 = (-21)%i16
    /\ ((-7) /. 2)%i16 = Some (-3)%i16
    /\ ((-7) %. 2)%i16 = Some (-1)%i16
    /\ (- 5)%i16 = (-5)%i16
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_u32_arithmetic
  : (7 + 3)%u32 = 10%u32
    /\ (3 - 7)%u32 = 4294967292%u32
    /\ (7 * 3)%u32 = 21%u32
    /\ (7 /. 3)%u32 = Some 2%u32
    /\ (7 %. 3)%u32 = Some 1%u32
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_i32_arithmetic
  : (7 + (-3))%i32 = 4%i32
    /\ (3 - 7)%i32 = (-4)%i32
    /\ ((-7) * 3)%i32 = (-21)%i32
    /\ ((-7) /. 2)%i32 = Some (-3)%i32
    /\ ((-7) %. 2)%i32 = Some (-1)%i32
    /\ (- 5)%i32 = (-5)%i32
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_u64_arithmetic
  : (7 + 3)%u64 = 10%u64
    /\ (3 - 7)%u64 = 18446744073709551612%u64
    /\ (7 * 3)%u64 = 21%u64
    /\ (7 /. 3)%u64 = Some 2%u64
    /\ (7 %. 3)%u64 = Some 1%u64
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_i64_arithmetic
  : (7 + (-3))%i64 = 4%i64
    /\ (3 - 7)%i64 = (-4)%i64
    /\ ((-7) * 3)%i64 = (-21)%i64
    /\ ((-7) /. 2)%i64 = Some (-3)%i64
    /\ ((-7) %. 2)%i64 = Some (-1)%i64
    /\ (- 5)%i64 = (-5)%i64
  := (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _)
     \conj (Identity.reflexivity _) \conj (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example coding_machine_all_computes_f32_negation
  : - F32.infinity.positive = F32.infinity.negative
  := Identity.reflexivity _.

Example coding_machine_all_computes_f64_negation
  : - F64.infinity.positive = F64.infinity.negative
  := Identity.reflexivity _.
