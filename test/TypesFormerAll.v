(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [Principia.Types.Former.All] by importing that umbrella and nothing else,
 * so anything it fails to re-export is a build failure here.
 *)
From Principia Require Import Types.Former.All.
From Principia Require Import Types.Typeclass.And.
From Principia Require Import Types.Typeclass.Not.

Example types_former_all_delivers_types
  : forall (A : Type) (B : Type),
      Option A -> Product A B -> Coproduct A B -> Result B A -> Sigma A (fun (_ : A) . B)
      -> Verum
  := fun (A : Type) (B : Type) (_ : Option A) (_ : Product A B) (_ : Coproduct A B)
      (_ : Result B A) (_ : Sigma A (fun (_ : A) . B)) . \verum.

Example types_former_all_delivers_assert
  : Assert true
  := Assert.introduction.

Example types_former_all_computes_option_map
  : Option.map (\not) (Some true) = Some false
  := Identity.reflexivity _.

Example types_former_all_computes_product_first
  : \pi_1 (true \product false) = true
  := Identity.reflexivity _.

Example types_former_all_computes_product_section
  : (\product) true false = true \product false
  := Identity.reflexivity _.

Example types_former_all_delivers_assignment
  : Assignment Bool Bool
  := (true \assignment false).

Example types_former_all_computes_assignment_key_and_value
  : Assignment.key (true \assignment false) = true
    /\ Assignment.value (true \assignment false) = false
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_former_all_delivers_assignment_comparable
  : Comparable (Assignment Bool Bool)
  := _.

(* Storing [false] at [true] in the constant [true] changes that key and no
 * other.
 *)
Example types_former_all_computes_assignment_mccarthy_store
  : Assignment.McCarthy.select
      (Assignment.McCarthy.store (fun (_ : Bool) . true) (true \assignment false)) true = false
    /\ Assignment.McCarthy.select
        (Assignment.McCarthy.store (fun (_ : Bool) . true) (true \assignment false)) false = true
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_former_all_delivers_assignment_mccarthy_inverse
  : forall (K : Type) (V : Type) (C : Comparable K) (f : K -> V) (k : K) (v : V),
      Assignment.McCarthy.select (Assignment.McCarthy.store f (k \assignment v)) k = v
  := @Assignment.McCarthy.Law.inverse.

Example types_former_all_delivers_assignment_mccarthy_preservation
  : forall (K : Type) (V : Type) (C : Comparable K) (f : K -> V) (k : K) (v : V) (j : K),
      ~ (j = k) ->
      Assignment.McCarthy.select (Assignment.McCarthy.store f (k \assignment v)) j
      = Assignment.McCarthy.select f j
  := @Assignment.McCarthy.Law.preservation.

Example types_former_all_delivers_assignment_mccarthy_absorption
  : forall (K : Type) (V : Type) (C : Comparable K) (f : K -> V) (k : K) (a : V) (b : V) (j : K),
      Assignment.McCarthy.select
        (Assignment.McCarthy.store (Assignment.McCarthy.store f (k \assignment a))
          (k \assignment b))
          j
      = Assignment.McCarthy.select (Assignment.McCarthy.store f (k \assignment b)) j
  := @Assignment.McCarthy.Law.absorption.

Example types_former_all_delivers_assignment_mccarthy_commutativity
  : forall (K : Type) (V : Type) (C : Comparable K)
      (f : K -> V) (k1 : K) (v1 : V) (k2 : K) (v2 : V) (j : K),
      ~ (k1 = k2) ->
      Assignment.McCarthy.select
        (Assignment.McCarthy.store (Assignment.McCarthy.store f (k1 \assignment v1))
          (k2 \assignment v2))
          j
      = Assignment.McCarthy.select
          (Assignment.McCarthy.store (Assignment.McCarthy.store f (k2 \assignment v2))
            (k1 \assignment v1))
            j
  := @Assignment.McCarthy.Law.commutativity.

Example types_former_all_delivers_assignment_mccarthy_identity
  : forall (K : Type) (V : Type) (C : Comparable K) (f : K -> V) (k : K) (j : K),
      Assignment.McCarthy.select
        (Assignment.McCarthy.store f (k \assignment Assignment.McCarthy.select f k)) j
      = Assignment.McCarthy.select f j
  := @Assignment.McCarthy.Law.identity.

Example types_former_all_delivers_coproduct
  : Coproduct Bool Bool
  := (true \coproduct _).

Example types_former_all_computes_result_bind
  : Result.bind (@Ok Bool Bool true) (Ok \compose (\not))
    = Ok false
  := Identity.reflexivity _.

Example types_former_all_computes_sigma_witness
  : Sigma.witness (Sigma.introduction true Assert.introduction : Sigma Bool (fun (b : Bool) . Assert b)) = true
  := Identity.reflexivity _.

Example types_former_all_delivers_option_functor
  : Option Bool
  := Functor.map (\not) (Some true).

Example types_former_all_computes_option_map_infix
  : (\not) \map (Some true) = Some false
  := Identity.reflexivity _.

Example types_former_all_computes_option_bind_infix
  : (Some true) \bind (fun (b : Bool) . Some b) \bind (Some \compose (\not)) = Some false
  := Identity.reflexivity _.

Example types_former_all_computes_option_pure
  : (\pure true : Option Bool) = Some true
  := Identity.reflexivity _.

Example types_former_all_computes_option_map_ap
  : (fun (a : Bool) (b : Bool) . a \and b) \map (Some true) \ap (Some false) = Some false
  := Identity.reflexivity _.

Example types_former_all_computes_result_ap_error
  : (Ok (\not) : Result Bool (Bool -> Bool)) \ap (Error false) = Error false
  := Identity.reflexivity _.

Example types_former_all_delivers_option_comparable
  : Bool
  := ((Some true) == (Some true)).

Example types_former_all_delivers_extended
  : forall (A : Type), A -> Product (Extended A) (Extended A)
  := fun (A : Type) (a : A) . ((Finite a) \product +inf).

Example types_former_all_computes_extended_match
  : (fun (e : Extended Bool) . match e with | -inf => false | Finite b => b | +inf => true end) -inf
    = false
  := Identity.reflexivity _.

Example types_former_all_computes_extended_words_match
  : (fun (e : Extended Bool) . match e with | \ninf => false | Finite b => b | \pinf => true end)
    \pinf
    = true
  := Identity.reflexivity _.

Example types_former_all_delivers_extended_words_symbols
  : (\ninf : Extended Bool) = -inf /\ (\pinf : Extended Bool) = +inf
  := (Identity.reflexivity _) \conj (Identity.reflexivity _).

Example types_former_all_delivers_extended_functor
  : Extended Bool
  := Functor.map (\not) (Finite true).

Example types_former_all_delivers_extended_comparable
  : Bool
  := (==) (Finite true) +inf.

Example types_former_all_computes_result_match
  : (fun (r : Result Bool Bool) . match r with | Ok b => b | Error b => \not b end) (Error true)
    = false
  := Identity.reflexivity _.
