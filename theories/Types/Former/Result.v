(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Former.Option.
From Principia Require Import Types.Former.Product.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Functor.
From Principia Require Import Types.Typeclass.Hash.
From Principia Require Import Types.Typeclass.Hasher.
From Principia Require Import Types.Typeclass.Monad.

Local Unset Elimination Schemes.

Module Result. (* Result *)

(* The outcome of a computation that may fail: a value of [A], or an error of
 * [E] that says why there is none. [Ok] comes first, as in OCaml's
 * [('a, 'e) result].
 *)
(* Result.T *)
Inductive T (A : \Universe) (E : \Universe) : \Universe :=
  | Ok    : A -> T A E
  | Error : E -> T A E.

Arguments Ok    {A} {E} a.
Arguments Error {A} {E} e.

Abbreviation Result := T.

(* Result.map *)
(* [\forall {A : \Universe} {B : \Universe} {E : \Universe}, (A -> B) -> Result A E -> Result B E] *)
Definition map := fun {A : \Universe} {B : \Universe} {E : \Universe} (f : A -> B) (r : Result A E) .
  match r return Result B E with
  | Ok a    => Ok (f a)
  | Error e => Error e
  end.

Module map. (* Result.map *)

(* Result.map.error *)
(* [\forall {A : \Universe} {E : \Universe} {F : \Universe}, (E -> F) -> Result A E -> Result A F] *)
Definition error := fun {A : \Universe} {E : \Universe} {F : \Universe} (g : E -> F) (r : Result A E) .
  match r return Result A F with
  | Ok a    => Ok a
  | Error e => Error (g e)
  end.

End map. (* Result.map *)

(* The value handed on to [f], which may fail in turn; an error stays as it
 * is.
 *)
(* Result.bind *)
(* [\forall {A : \Universe} {B : \Universe} {E : \Universe}, Result A E -> (A -> Result B E) -> Result B E] *)
Definition bind := fun {A : \Universe} {B : \Universe} {E : \Universe} (r : Result A E) (f : A -> Result B E) .
  match r with
  | Ok a    => f a
  | Error e => Error e
  end.

Module unwrap. (* Result.unwrap *)

(* The value held, or [d] when there is an error. *)
(* Result.unwrap.or *)
(* [\forall {A : \Universe} {E : \Universe}, A -> Result A E -> A] *)
Definition or := fun {A : \Universe} {E : \Universe} (d : A) (r : Result A E) .
  match r with
  | Ok a    => a
  | Error _ => d
  end.

End unwrap. (* Result.unwrap *)

Module test. (* Result.test *)

(* Result.test.ok *)
(* [\forall {A : \Universe} {E : \Universe}, Result A E -> Bool] *)
Definition ok := fun {A : \Universe} {E : \Universe} (r : Result A E) .
  match r with
  | Ok _    => true
  | Error _ => false
  end.

(* Result.test.error *)
(* [\forall {A : \Universe} {E : \Universe}, Result A E -> Bool] *)
Definition error := fun {A : \Universe} {E : \Universe} (r : Result A E) .
  match r with
  | Ok _    => false
  | Error _ => true
  end.

End test. (* Result.test *)

Module convert. (* Result.convert *)

Module into. (* Result.convert.into *)

(* The value held, or [None] for an error, which is dropped. *)
(* Result.convert.into.option *)
(* [\forall {A : \Universe} {E : \Universe}, Result A E -> Option A] *)
Definition option := fun {A : \Universe} {E : \Universe} (r : Result A E) .
  match r with
  | Ok a    => Some a
  | Error _ => None
  end.

End into. (* Result.convert.into *)

Module from. (* Result.convert.from *)

(* The value held, or the error [e] when there is none. *)
(* Result.convert.from.option *)
(* [\forall {A : \Universe} {E : \Universe}, E -> Option A -> Result A E] *)
Definition option := fun {A : \Universe} {E : \Universe} (e : E) (o : Option A) .
  match o with
  | Some a => Ok a
  | None   => Error e
  end.

End from. (* Result.convert.from *)

End convert. (* Result.convert *)

(* Both hold values that the first of [tester] passes, or both hold errors
 * that the second passes.
 *)
(* Result.equal_to *)
(* [\forall {A : \Universe} {E : \Universe},
 *    (A -> A -> Bool) \Product (E -> E -> Bool) -> Result A E -> Result A E -> Bool]
 *)
Definition equal_to := fun {A : \Universe} {E : \Universe}
                    (tester : (A -> A -> Bool) \Product (E -> E -> Bool))
                    (r1 : Result A E) (r2 : Result A E) .
  match r1, r2 with
  | Ok a1,    Ok a2    => \pi_1 tester a1 a2
  | Error e1, Error e2 => \pi_2 tester e1 e2
  | _,               _               => false
  end.

Module hash. (* Result.hash *)

(* A bit for the constructor, then the value or the error by its absorber. *)
(* Result.hash.absorb *)
(* [\forall {A : \Universe} {E : \Universe} {S : \Universe} {Code : \Universe},
 *    Hasher S Code -> (A -> S -> S) \Product (E -> S -> S) -> Result A E -> S -> S]
 *)
Definition absorb := fun {A : \Universe} {E : \Universe} {S : \Universe} {Code : \Universe} {H : Hasher S Code}
                    (absorber : (A -> S -> S) \Product (E -> S -> S))
                    (r : Result A E) (s : S) .
  match r with
  | Ok a    => \pi_1 absorber a (Hasher.absorb false s)
  | Error e => \pi_2 absorber e (Hasher.absorb true s)
  end.

End hash. (* Result.hash *)

Module Law. (* Result.Law *)

(* Result.Law.distinctness *)
Theorem distinctness
  : \forall {A : \Universe} {E : \Universe} (a : A) (e : E), \neg (Ok a = Error e).
Proof.
  quod est absurdum.
Qed.

Module ok. (* Result.Law.ok *)

(* Result.Law.ok.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {E : \Universe} {a : A} {b : A},
      @Ok A E a = Ok b -> a = b.
Proof.
  intros A E a b h.
  exue &h |- facto.
  ipso facto.
Qed.

End ok. (* Result.Law.ok *)

Module error. (* Result.Law.error *)

(* Result.Law.error.injectivity *)
Theorem injectivity
  : \forall {A : \Universe} {E : \Universe} {e : E} {f : E},
      @Error A E e = Error f -> e = f.
Proof.
  intros A E e f h.
  exue &h |- facto.
  ipso facto.
Qed.

End error. (* Result.Law.error *)

Module mapping. (* Result.Law.mapping *)

(* Result.Law.mapping.identity *)
Theorem identity
  : \forall {A : \Universe} {E : \Universe} (r : Result A E), map (fun (a : A) . a) r = r.
Proof.
  intros A E r.
  match &r with | a | e end; quod idem est.
Qed.

(* Result.Law.mapping.composition *)
Theorem composition
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {E : \Universe} (f : A -> B) (g : B -> C)
      (r : Result A E),
      map g (map f r) = map (fun (a : A) . g (f a)) r.
Proof.
  intros A B C E f g r.
  match &r with | a | e end; quod idem est.
Qed.

Module error. (* Result.Law.mapping.error *)

(* Result.Law.mapping.error.identity *)
Theorem identity
  : \forall {A : \Universe} {E : \Universe} (r : Result A E), map.error (fun (e : E) . e) r = r.
Proof.
  intros A E r.
  match &r with | a | e end; quod idem est.
Qed.

(* Result.Law.mapping.error.composition *)
Theorem composition
  : \forall {A : \Universe} {E : \Universe} {F : \Universe} {G : \Universe} (f : E -> F) (g : F -> G)
      (r : Result A E),
      map.error g (map.error f r) = map.error (fun (e : E) . g (f e)) r.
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
  : \forall {A : \Universe} {B : \Universe} {E : \Universe} (a : A) (f : A -> Result B E),
      bind (Ok a) f = f a.
Proof.
  intros A B E a f.
  quod idem est.
Qed.

End left. (* Result.Law.binding.left *)

Module right. (* Result.Law.binding.right *)

(* Result.Law.binding.right.identity *)
Theorem identity
  : \forall {A : \Universe} {E : \Universe} (r : Result A E), bind r (fun (a : A) . Ok a) = r.
Proof.
  intros A E r.
  match &r with | a | e end; quod idem est.
Qed.

End right. (* Result.Law.binding.right *)

(* Result.Law.binding.associativity *)
Theorem associativity
  : \forall {A : \Universe} {B : \Universe} {C : \Universe} {E : \Universe} (r : Result A E)
      (f : A -> Result B E) (g : B -> Result C E),
      bind (bind r f) g = bind r (fun (a : A) . bind (f a) g).
Proof.
  intros A B C E r f g.
  match &r with | a | e end; quod idem est.
Qed.

End binding. (* Result.Law.binding *)

Module unwrapping. (* Result.Law.unwrapping *)

Module or. (* Result.Law.unwrapping.or *)

(* Result.Law.unwrapping.or.retraction *)
Theorem retraction
  : \forall {A : \Universe} {E : \Universe} (d : A) (a : A), unwrap.or d (@Ok A E a) = a.
Proof.
  intros A E d a.
  quod idem est.
Qed.

(* Result.Law.unwrapping.or.fallback *)
Theorem fallback
  : \forall {A : \Universe} {E : \Universe} (d : A) (e : E), unwrap.or d (@Error A E e) = d.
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
  : \forall {A : \Universe} {E : \Universe} (r : Result A E),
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
  : \forall {A : \Universe} {E : \Universe} (r : Result A E),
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

Module conversion. (* Result.Law.conversion *)

Module option. (* Result.Law.conversion.option *)

(* Result.Law.conversion.option.retraction *)
Theorem retraction
  : \forall {A : \Universe} {E : \Universe} (e : E) (o : Option A), convert.into.option (convert.from.option e o) = o.
Proof.
  intros A E e o.
  match &o with | | a end; quod idem est.
Qed.

(* Result.Law.conversion.option.specification *)
Theorem specification
  : \forall {A : \Universe} {E : \Universe} (r : Result A E) (a : A),
      convert.into.option r = Some a \Biconditional r = Ok a.
Proof.
  intros A E r a.
  divide et impera.
  - intro h.
    match &r with | b | e end.
    + simpl in &h.
      leibniz (Option.Law.some.injectivity &h) in |- *.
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
  : \forall {A : \Universe} {E : \Universe} {CA : Comparable A} {CE : Comparable E}
      (r1 : Result A E) (r2 : Result A E),
      equal_to ((==) \product (==)) r1 r2 = true \Biconditional r1 = r2.
Proof.
  intros A E CA CE r1 r2.
  match &r1 with | a1 | e1 end; match &r2 with | a2 | e2 end; simpl in |- *.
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
Instance Result_comparable
  : \forall {A : \Universe} {E : \Universe} {CA : Comparable A} {CE : Comparable E},
      Comparable (Result A E) :=
  fun (A : \Universe) (E : \Universe) (CA : Comparable A) (CE : Comparable E) .
    ({| Setoid.Decidable.equal_to := equal_to ((==) \product (==))
      ; Setoid.Decidable.reflection := Result.Law.equality.reflection |}).

Instance Result_hash
  : \forall {A : \Universe} {E : \Universe} {XA : Hash A} {XE : Hash E}, Hash (Result A E) :=
  fun (A : \Universe) (E : \Universe) (XA : Hash A) (XE : Hash E) .
    ({| Hash.absorb := fun (S : \Universe) (Code : \Universe) (H : Hasher S Code) .
          hash.absorb (Hash.absorb \product Hash.absorb) |}).

End Result. (* Result *)

Abbreviation Result := Result.T.

Existing Instance Result.Result_comparable.
Existing Instance Result.Result_hash.

(* [Ok] and [Error] stay reachable unprefixed, as patterns too. A later file
 * declaring its own [Ok] or [Error] rebinds this one with no warning.
 *)
Abbreviation Ok    := Result.Ok.
Abbreviation Error := Result.Error.

Instance Result_functor
  : \forall (E : \Universe), Functor (fun (A : \Universe) . Result A E) :=
  fun (E : \Universe) .
    ({| Functor.map         := fun (A : \Universe) (B : \Universe) . @Result.map A B E
      ; Functor.identity    := fun (A : \Universe) . @Result.Law.mapping.identity A E
      ; Functor.composition :=
          fun (A : \Universe) (B : \Universe) (C : \Universe) . @Result.Law.mapping.composition A B C E |}).

Instance Result_monad
  : \forall (E : \Universe), Monad (fun (A : \Universe) . Result A E) :=
  fun (E : \Universe) .
    ({| Monad.unit          := fun (A : \Universe) (a : A) . @Ok A E a
      ; Monad.bind          := fun (A : \Universe) (B : \Universe) . @Result.bind A B E
      ; Monad.identity      :=
          fun (A : \Universe) (B : \Universe) (a : A) (f : A -> Result B E) (r : Result A E) .
            (Result.Law.binding.left.identity a f) \conj (Result.Law.binding.right.identity r)
      ; Monad.associativity :=
          fun (A : \Universe) (B : \Universe) (C : \Universe) . @Result.Law.binding.associativity A B C E |}).
