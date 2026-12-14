(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Typeclass.Applicative.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Into.
From Principia Require Import Types.Typeclass.Monad.

#[local]
Unset Elimination Schemes.

Module Result. (* Result *)

(* The outcome of a computation that may fail: a value of [A], or an error of
 * [E] that says why there is none. The error type comes first, so that
 * [Result E] is the former of the value type.
 *)
(* Result.T *)
Inductive T (E : \Universe) (A : \Universe) : \Universe :=
  | Ok    : A -> T E A
  | Error : E -> T E A.

#[global]
Arguments Ok    {E} {A} a.
#[global]
Arguments Error {E} {A} e.

#[export]
Abbreviation Result := T.

(* Result.map *)
(* [\forall {E : \Universe} {A : \Universe} {B : \Universe}, (A -> B) -> Result E A -> Result E
 *   B]
 *)
Definition map
  := \fun {E : \Universe} {A : \Universe} {B : \Universe} (f : A -> B) (r : Result E A) .
  match r return Result E B with
  | Ok a    => Ok (f a)
  | Error e => Error e
  end.

Module map. (* Result.map *)

(* Result.map.error *)
(* [\forall {E : \Universe} {F : \Universe} {A : \Universe}, (E -> F) -> Result E A -> Result F
 *   A]
 *)
Definition error
  := \fun {E : \Universe} {F : \Universe} {A : \Universe} (g : E -> F) (r : Result E A) .
  match r return Result F A with
  | Ok a    => Ok a
  | Error e => Error (g e)
  end.

End map. (* Result.map *)

(* The value handed on to [f], which may fail in turn; an error stays as it
 * is.
 *)
(* Result.bind *)
(* [\forall {E : \Universe} {A : \Universe} {B : \Universe}, Result E A -> (A -> Result E B) ->
 *   Result E B]
 *)
Definition bind
  := \fun {E : \Universe} {A : \Universe} {B : \Universe} (r : Result E A) (f : A -> Result E B) .
  match r with
  | Ok a    => f a
  | Error e => Error e
  end.

(* The function [fs] holds applied to the value [r] holds; an error of [fs] comes first,
 * then one of [r].
 *)
(* Result.ap *)
(* [\forall {E : \Universe} {A : \Universe} {B : \Universe},
 *    Result E (A -> B) -> Result E A -> Result E B]
 *)
Definition ap
  := \fun {E : \Universe} {A : \Universe} {B : \Universe} (fs : Result E (A -> B))
    (r : Result E A) .
  match fs with
  | Ok f    => map f r
  | Error e => Error e
  end.

Module unwrap. (* Result.unwrap *)

(* The value held, or [d] when there is an error. *)
(* Result.unwrap.or *)
(* [\forall {E : \Universe} {A : \Universe}, A -> Result E A -> A] *)
Definition or := \fun {E : \Universe} {A : \Universe} (d : A) (r : Result E A) .
  match r with
  | Ok a    => a
  | Error _ => d
  end.

End unwrap. (* Result.unwrap *)

Module test. (* Result.test *)

(* Result.test.ok *)
(* [\forall {E : \Universe} {A : \Universe}, Result E A -> \Bool] *)
Definition ok := \fun {E : \Universe} {A : \Universe} (r : Result E A) .
  match r with
  | Ok _    => true
  | Error _ => false
  end.

(* Result.test.error *)
(* [\forall {E : \Universe} {A : \Universe}, Result E A -> \Bool] *)
Definition error := \fun {E : \Universe} {A : \Universe} (r : Result E A) .
  match r with
  | Ok _    => false
  | Error _ => true
  end.

End test. (* Result.test *)

Module interpret. (* Result.interpret *)

(* The value held, or the error [e] when there is none. *)
(* Result.interpret.option *)
(* [\forall {E : \Universe} {A : \Universe}, E -> Option A -> Result E A] *)
Definition option := \fun {E : \Universe} {A : \Universe} (e : E) (o : Option A) .
  match o with
  | Some a => Ok a
  | None   => Error e
  end.

End interpret. (* Result.interpret *)

(* The value held, or [None] for an error, which is dropped. *)
#[export]
Instance Result_into_option
  : \forall {E : \Universe} {A : \Universe}, Result E A \Into Option A :=
  \fun (E : \Universe) (A : \Universe) .
    ({| Into.into :=
        \fun (r : Result E A) .
          match r with
          | Ok a    => Some a
          | Error _ => None
          end |}).

(* Both hold values that the first of [tester] passes, or both hold errors
 * that the second passes.
 *)
(* Result.equal_to *)
(* [\forall {E : \Universe} {A : \Universe},
 *    (A -> A -> \Bool) \Product (E -> E -> \Bool) -> Result E A -> Result E A -> \Bool]
 *)
Definition equal_to := \fun {E : \Universe} {A : \Universe}
                    (tester : (A -> A -> \Bool) \Product (E -> E -> \Bool))
                    (r1 : Result E A) (r2 : Result E A) .
  match r1, r2 with
  | Ok a1,    Ok a2    => \pi_1 tester a1 a2
  | Error e1, Error e2 => \pi_2 tester e1 e2
  | _,               _               => false
  end.

Module hash. (* Result.hash *)

(* A bit for the constructor, then the value or the error by its absorber. *)
(* Result.hash.absorb *)
(* [\forall {E : \Universe} {A : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) \Product (E -> S -> S) -> Result E A -> S -> S]
 *)
Definition absorb
  := \fun {E : \Universe} {A : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : (A -> S -> S) \Product (E -> S -> S))
                    (r : Result E A) (s : S) .
  match r with
  | Ok a    => \pi_1 absorber a (Hasher.absorb false s)
  | Error e => \pi_2 absorber e (Hasher.absorb true s)
  end.

End hash. (* Result.hash *)

Module Law. (* Result.Law *)

(* Result.Law.distinctness *)
Theorem distinctness
  : \forall {E : \Universe} {A : \Universe} (a : A) (e : E), \neg (Ok a = Error e).
Proof.
  quod est absurdum.
Qed.

Module ok. (* Result.Law.ok *)

(* Result.Law.ok.injectivity *)
Theorem injectivity
  : \forall {E : \Universe} {A : \Universe} {a : A} {b : A},
      @Ok E A a = Ok b -> a = b.
Proof.
  intros A E a b h.
  exue &h |- facto.
  ipso facto.
Qed.

End ok. (* Result.Law.ok *)

Module error. (* Result.Law.error *)

(* Result.Law.error.injectivity *)
Theorem injectivity
  : \forall {E : \Universe} {A : \Universe} {e : E} {f : E},
      @Error E A e = Error f -> e = f.
Proof.
  intros A E e f h.
  exue &h |- facto.
  ipso facto.
Qed.

End error. (* Result.Law.error *)

Module mapping. (* Result.Law.mapping *)

(* Result.Law.mapping.identity *)
Theorem identity
  : \forall {E : \Universe} {A : \Universe} (r : Result E A), map (\fun (a : A) . a) r = r.
Proof.
  intros A E r.
  match &r with | a | e end; quod idem est.
Qed.

(* Result.Law.mapping.composition *)
Theorem composition
  : \forall {E : \Universe} {A : \Universe} {B : \Universe} {C : \Universe} (f : A -> B)
    (g : B -> C)
      (r : Result E A),
      map g (map f r) = map (\fun (a : A) . g (f a)) r.
Proof.
  intros A B C E f g r.
  match &r with | a | e end; quod idem est.
Qed.

(* Result.Law.mapping.extensionality *)
Theorem extensionality
  : \forall {E : \Universe} {A : \Universe} {B : \Universe} (f : A -> B) (g : A -> B)
      (r : Result E A),
      (\forall (a : A), f a = g a) -> map f r = map g r.
Proof.
  intros E A B f g r h.
  match &r with | Ok a | Error e end; try? [quod idem est].
  simpl.
  leibniz (&h &a) in |- *.
  quod idem est.
Qed.

Module error. (* Result.Law.mapping.error *)

(* Result.Law.mapping.error.identity *)
Theorem identity
  : \forall {E : \Universe} {A : \Universe} (r : Result E A), map.error (\fun (e : E) . e) r = r.
Proof.
  intros A E r.
  match &r with | a | e end; quod idem est.
Qed.

(* Result.Law.mapping.error.composition *)
Theorem composition
  : \forall {E : \Universe} {F : \Universe} {G : \Universe} {A : \Universe} (f : E -> F)
    (g : F -> G)
      (r : Result E A),
      map.error g (map.error f r) = map.error (\fun (e : E) . g (f e)) r.
Proof.
  intros A E F G f g r.
  match &r with | a | e end; quod idem est.
Qed.

End error. (* Result.Law.mapping.error *)

End mapping. (* Result.Law.mapping *)

Module binding. (* Result.Law.binding *)

Module left. (* Result.Law.binding.left *)

(* Result.Law.binding.left.identity *)
Theorem identity
  : \forall {E : \Universe} {A : \Universe} {B : \Universe} (a : A) (f : A -> Result E B),
      bind (Ok a) f = f a.
Proof.
  intros A B E a f.
  quod idem est.
Qed.

End left. (* Result.Law.binding.left *)

Module right. (* Result.Law.binding.right *)

(* Result.Law.binding.right.identity *)
Theorem identity
  : \forall {E : \Universe} {A : \Universe} (r : Result E A), bind r (\fun (a : A) . Ok a) = r.
Proof.
  intros A E r.
  match &r with | a | e end; quod idem est.
Qed.

End right. (* Result.Law.binding.right *)

(* Result.Law.binding.associativity *)
Theorem associativity
  : \forall {E : \Universe} {A : \Universe} {B : \Universe} {C : \Universe} (r : Result E A)
      (f : A -> Result E B) (g : B -> Result E C),
      bind (bind r f) g = bind r (\fun (a : A) . bind (f a) g).
Proof.
  intros A B C E r f g.
  match &r with | a | e end; quod idem est.
Qed.

(* Result.Law.binding.application *)
Theorem application
  : \forall {E : \Universe} {A : \Universe} {B : \Universe} (fs : Result E (A -> B))
      (r : Result E A),
      ap fs r = bind fs (\fun (f : A -> B) . bind r (\fun (a : A) . Ok (f a))).
Proof.
  intros E A B fs r.
  match &fs with | Ok f | Error e end; match &r with | Ok a | Error d end; quod idem est.
Qed.

End binding. (* Result.Law.binding *)

Module application. (* Result.Law.application *)

(* Result.Law.application.mapping *)
Theorem mapping
  : \forall {E : \Universe} {A : \Universe} {B : \Universe} (f : A -> B) (r : Result E A),
      map f r = ap (Ok f) r.
Proof.
  intros E A B f r.
  quod idem est.
Qed.

(* Result.Law.application.identity *)
Theorem identity
  : \forall {E : \Universe} {A : \Universe} (r : Result E A), ap (Ok (\fun (a : A) . a)) r = r.
Proof.
  intros E A r.
  match &r with | Ok a | Error e end; quod idem est.
Qed.

(* Result.Law.application.composition *)
Theorem composition
  : \forall {E : \Universe} {A : \Universe} {B : \Universe} {C : \Universe} (u : Result E (B -> C))
      (v : Result E (A -> B)) (w : Result E A),
      ap (ap (ap (Ok (\fun (g : B -> C) (f : A -> B) (a : A) . g (f a))) u) v) w = ap u (ap v w).
Proof.
  intros E A B C u v w.
  match &u with | Ok g | Error e end; match &v with | Ok f | Error d end;
    match &w with | Ok a | Error c end; quod idem est.
Qed.

(* Result.Law.application.homomorphism *)
Theorem homomorphism
  : \forall {E : \Universe} {A : \Universe} {B : \Universe} (f : A -> B) (a : A),
      ap (E := E) (Ok f) (Ok a) = Ok (f a).
Proof.
  intros E A B f a.
  quod idem est.
Qed.

(* Result.Law.application.interchange *)
Theorem interchange
  : \forall {E : \Universe} {A : \Universe} {B : \Universe} (u : Result E (A -> B)) (a : A),
      ap u (Ok a) = ap (Ok (\fun (f : A -> B) . f a)) u.
Proof.
  intros E A B u a.
  match &u with | Ok f | Error e end; quod idem est.
Qed.

End application. (* Result.Law.application *)

Module unwrapping. (* Result.Law.unwrapping *)

Module or. (* Result.Law.unwrapping.or *)

(* Result.Law.unwrapping.or.retraction *)
Theorem retraction
  : \forall {E : \Universe} {A : \Universe} (d : A) (a : A), unwrap.or d (@Ok E A a) = a.
Proof.
  intros A E d a.
  quod idem est.
Qed.

(* Result.Law.unwrapping.or.fallback *)
Theorem fallback
  : \forall {E : \Universe} {A : \Universe} (d : A) (e : E), unwrap.or d (@Error E A e) = d.
Proof.
  intros A E d e.
  quod idem est.
Qed.

End or. (* Result.Law.unwrapping.or *)

End unwrapping. (* Result.Law.unwrapping *)

Module classification. (* Result.Law.classification *)

Module ok. (* Result.Law.classification.ok *)

(* Result.Law.classification.ok.specification *)
Theorem specification
  : \forall {E : \Universe} {A : \Universe} (r : Result E A),
      test.ok r = true \Biconditional \forsome (a : A), r = Ok a.
Proof.
  intros A E r.
  divide et impera.
  - intro h.
    match &r with | a | e end.
    + exists &a.
      quod idem est.
    + ex &h quodlibet.
  - intro h.
    match &h with | introduction a e end.
    leibniz &e in |- *.
    quod idem est.
Qed.

End ok. (* Result.Law.classification.ok *)

Module error. (* Result.Law.classification.error *)

(* Result.Law.classification.error.specification *)
Theorem specification
  : \forall {E : \Universe} {A : \Universe} (r : Result E A),
      test.error r = true \Biconditional \forsome (e : E), r = Error e.
Proof.
  intros A E r.
  divide et impera.
  - intro h.
    match &r with | a | e end.
    + ex &h quodlibet.
    + exists &e.
      quod idem est.
  - intro h.
    match &h with | introduction e e' end.
    leibniz &e' in |- *.
    quod idem est.
Qed.

End error. (* Result.Law.classification.error *)

End classification. (* Result.Law.classification *)

Module interpretation. (* Result.Law.interpretation *)

Module option. (* Result.Law.interpretation.option *)

(* Result.Law.interpretation.option.retraction *)
Theorem retraction
  : \forall {E : \Universe} {A : \Universe} (e : E) (o : Option A),
      ((interpret.option e o) \into Option A) = o.
Proof.
  intros A E e o.
  match &o with | | a end; quod idem est.
Qed.

End option. (* Result.Law.interpretation.option *)

End interpretation. (* Result.Law.interpretation *)

Module conversion. (* Result.Law.conversion *)

Module option. (* Result.Law.conversion.option *)

(* Result.Law.conversion.option.specification *)
Theorem specification
  : \forall {E : \Universe} {A : \Universe} (r : Result E A) (a : A),
      (r \into Option A) = Some a \Biconditional r = Ok a.
Proof.
  intros A E r a.
  divide et impera.
  - intro h.
    match &r with | b | e end.
    + leibniz (Option.Law.some.injectivity &h) in |- *.
      quod idem est.
    + ex &h quodlibet.
  - intro h.
    leibniz &h in |- *.
    quod idem est.
Qed.

End option. (* Result.Law.conversion.option *)

End conversion. (* Result.Law.conversion *)

Module equality. (* Result.Law.equality *)

(* Result.Law.equality.reflection *)
Theorem reflection
  : \forall {E : \Universe} {A : \Universe} {CA : Comparable A} {CE : Comparable E}
      (r1 : Result E A) (r2 : Result E A),
      equal_to ((==) \product (==)) r1 r2 = true \Biconditional r1 = r2.
Proof.
  intros A E CA CE r1 r2.
  match &r1 with | a1 | e1 end; match &r2 with | a2 | e2 end; simpl.
  - let proof h
      : (&a1 == &a2) = true \Biconditional &a1 = &a2
      := Setoid.Decidable.reflection &a1 &a2.
    divide et impera.
    + intro t.
      leibniz (modus aequans &h, &t) in |- *.
      quod idem est.
    + intro t.
      ipso (modus aequans &h, (ok.injectivity &t)).
  - divide et impera; intro t; ex &t quodlibet.
  - divide et impera; intro t; ex &t quodlibet.
  - let proof h
      : (&e1 == &e2) = true \Biconditional &e1 = &e2
      := Setoid.Decidable.reflection &e1 &e2.
    divide et impera.
    + intro t.
      leibniz (modus aequans &h, &t) in |- *.
      quod idem est.
    + intro t.
      ipso (modus aequans &h, (error.injectivity &t)).
Qed.

End equality. (* Result.Law.equality *)

End Law. (* Result.Law *)

(* A result tells its values apart when its values and its errors do. *)
#[export]
Instance Result_comparable
  : \forall {E : \Universe} {A : \Universe} {CA : Comparable A} {CE : Comparable E},
      Comparable (Result E A) :=
  \fun (E : \Universe) (A : \Universe) (CA : Comparable A) (CE : Comparable E) .
    ({| Setoid.Decidable.equal_to := equal_to ((==) \product (==))
      ; Setoid.Decidable.reflection := Result.Law.equality.reflection |}).

#[export]
Instance Result_hash
  : \forall {E : \Universe} {A : \Universe} {XA : Hash A} {XE : Hash E}, Hash (Result E A) :=
  \fun (E : \Universe) (A : \Universe) (XA : Hash A) (XE : Hash E) .
    ({| Hash.absorb := \fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) .
          hash.absorb (Hash.absorb \product Hash.absorb) |}).

End Result. (* Result *)

#[export]
Abbreviation Result := Result.T.

#[export]
Existing Instance Result.Result_into_option.
#[export]
Existing Instance Result.Result_comparable.
#[export]
Existing Instance Result.Result_hash.

(* [Ok] and [Error] stay reachable unprefixed, as patterns too. A later file
 * declaring its own [Ok] or [Error] rebinds this one with no warning.
 *)
#[export]
Abbreviation Ok    := Result.Ok.
#[export]
Abbreviation Error := Result.Error.

#[export]
Instance Result_functor
  : \forall (E : \Universe), Functor (Result E) :=
  \fun (E : \Universe) .
    ({| Functor.map            := \fun (A : \Universe) (B : \Universe) . @Result.map E A B
      ; Functor.identity       := \fun (A : \Universe) . @Result.Law.mapping.identity E A
      ; Functor.composition    :=
          \fun (A : \Universe) (B : \Universe) (C : \Universe) .
            @Result.Law.mapping.composition E A B C
      ; Functor.extensionality :=
          \fun (A : \Universe) (B : \Universe) . @Result.Law.mapping.extensionality E A B |}).

#[export]
Instance Result_applicative
  : \forall (E : \Universe), Applicative (Result E) :=
  \fun (E : \Universe) .
    ({| Applicative.functor      := Result_functor E
      ; Applicative.pure         := \fun (A : \Universe) (a : A) . @Ok E A a
      ; Applicative.ap           := \fun (A : \Universe) (B : \Universe) . @Result.ap E A B
      ; Applicative.identity     := \fun (A : \Universe) . @Result.Law.application.identity E A
      ; Applicative.composition  :=
          \fun (A : \Universe) (B : \Universe) (C : \Universe) .
            @Result.Law.application.composition E A B C
      ; Applicative.homomorphism :=
          \fun (A : \Universe) (B : \Universe) . @Result.Law.application.homomorphism E A B
      ; Applicative.interchange  :=
          \fun (A : \Universe) (B : \Universe) . @Result.Law.application.interchange E A B
      ; Applicative.mapping      :=
          \fun (A : \Universe) (B : \Universe) . @Result.Law.application.mapping E A B |}).

#[export]
Instance Result_monad
  : \forall (E : \Universe), Monad (Result E) :=
  \fun (E : \Universe) .
    ({| Monad.applicative   := Result_applicative E
      ; Monad.bind          := \fun (A : \Universe) (B : \Universe) . @Result.bind E A B
      ; Monad.identity      :=
          \fun (A : \Universe) (B : \Universe) (a : A) (f : A -> Result E B) (r : Result E A) .
            (Result.Law.binding.left.identity a f) \conj (Result.Law.binding.right.identity r)
      ; Monad.associativity :=
          \fun (A : \Universe) (B : \Universe) (C : \Universe) .
            @Result.Law.binding.associativity E A B C
      ; Monad.application   :=
          \fun (A : \Universe) (B : \Universe) . @Result.Law.binding.application E A B |}).
