(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Tactic.LEIBNIZ.
From Principia Require Import Core.Deduction.Biconditional.
From Principia Require Import Core.Deduction.Negation.
From Principia Require Import Core.Identity.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Array Constr Control Ident Int List Message Ref Std Unification.

(* Mutatis mutandis: a statement about a type with a conversion [into] is
 * moved into the type [into] lands in. Below, <conversions> is a
 * comma-separated list of [(<source> -> <target>)], one or more, each the
 * type of one registered conversion or of one a class gives with its
 * injectivity, and <hypotheses> a comma-separated list of names, one or
 * more.
 *
 *   mutatis mutandis <conversions> in <hypotheses>
 *   mutatis mutandis <conversions> in <hypotheses> |- *
 *   mutatis mutandis <conversions> in |- *
 *   mutatis mutandis <conversions> in *
 *
 * Only the conversions listed move anything, by their laws: the laws whose
 * statement holds one of them.
 *
 * An equation [x = y] of the type becomes [into x = into y], on the goal by
 * the injectivity law of [into] and on a hypothesis by [Identity.congruence];
 * a relation with a law, such as [x < y], becomes what its law says; either
 * may stand beneath any number of [\neg]. Then [into] is pushed through every
 * operation with a law, and through a constructor by computing [into] on it,
 * until it stands on variables and on terms with no law, which it keeps.
 * A law is tried only at a term that has the head of its left side.
 *
 * A place with nothing to move is refused, and [in *] when nothing moves
 * anywhere; so is a type that no registered conversion has, or more than one
 * has, and a conversion listed along which nothing moves. Nothing anywhere
 * may be named [mutatis] or [mutandis].
 *)

(* Each conversion [into : A -> B] with its injectivity law
 * [\forall {x : A} {y : A}, into x = into y -> x = y]. The file proving them
 * adds them with [#[global] Ltac2 Set MUTATIS_MUTANDIS.conversions as known],
 * so that they hold wherever that file is loaded.
 *)
Ltac2 mutable conversions : unit -> (constr * constr) list := fun () => [].

(* For types [A] and [B], the conversion from [A] to [B] that a class gives,
 * with its injectivity law; an error when there is none. The file of the class
 * sets it with [#[global] Ltac2 Set MUTATIS_MUTANDIS.injection].
 *)
Ltac2 mutable injection : constr -> constr -> constr * constr :=
  fun _ _ => Control.throw Not_found.

(* The laws, added the same way: equations [into (f x) = g (into x)] and
 * biconditionals [R x y \Biconditional R' (into x) (into y)]. A law stated in another
 * shape may be added cast to the statement the tactic is to read.
 *)
Ltac2 mutable laws : unit -> constr list := fun () => [].

Ltac2 says (s : string) : message := Message.of_string s.

Ltac2 is_proposition (t : constr) : bool :=
  Constr.equal (Constr.type t) 'Prop.

(* The number of binders in front of <t>, and the statement below them. *)
Ltac2 rec peel (n : int) (t : constr) : int * constr :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Prod _ body => peel (Int.add n 1) body
  | _ => (n, t)
  end.

(* A law with the number of its binders and the left side of its statement,
 * when that statement is an equation, or a biconditional when [equation] is
 * [false].
 *)
Ltac2 left_side (equation : bool) (law : constr) : (constr * int * constr) option :=
  match peel 0 (Constr.type law) with
  | (n, body) =>
      match Constr.Unsafe.kind body with
      | Constr.Unsafe.App head args =>
          if equation
          then
            if Constr.equal head constr:(@Identity)
            then Some (law, n, Array.get args 1)
            else None
          else
            if Constr.equal head constr:(@Biconditional)
            then Some (law, n, Array.get args 0)
            else None
      | _ => None
      end
  end.

Ltac2 rec somes (xs : 'a option list) : 'a list :=
  match xs with
  | [] => []
  | x :: rest =>
      match x with
      | Some y => y :: somes rest
      | None => somes rest
      end
  end.

(* The value [x] when <t> is the conversion <into> put to it: [into x], where
 * <into> may itself be an application, such as [@Into.into A B I].
 *)
Ltac2 applied (into : constr) (t : constr) : constr option :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App g args =>
      let n := Array.length args in
      match Constr.Unsafe.kind into with
      | Constr.Unsafe.App h front =>
          if Int.equal n (Int.add (Array.length front) 1)
          then
            if Constr.equal g h
            then
              if List.for_all2 Constr.equal
                   (Array.to_list front) (List.firstn (Int.sub n 1) (Array.to_list args))
              then Some (Array.get args (Int.sub n 1))
              else None
            else None
          else None
      | _ =>
          if Int.equal n 1
          then if Constr.equal g into then Some (Array.get args 0) else None
          else None
      end
  | _ => None
  end.

(* Whether <c> occurs in <t>, by itself or put to a value. *)
Ltac2 rec mentions (c : constr) (t : constr) : bool :=
  if Constr.equal c t
  then true
  else
    match applied c t with
    | Some _ => true
    | None =>
        let found := Ref.ref false in
        Constr.Unsafe.iter
          (fun u => if Ref.get found then () else Ref.set found (mentions c u))
          t;
        Ref.get found
    end.

(* The conversions a line names, each with its injectivity law. *)
Ltac2 Type selection := (constr * constr) list.

Ltac2 mentions_one (sel : selection) (t : constr) : bool :=
  List.exist (fun pair => match pair with (into, _) => mentions into t end) sel.

(* The left side of an equation <t>. *)
Ltac2 left_of (t : constr) : constr option :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App _ args =>
      if Int.equal (Array.length args) 3 then Some (Array.get args 1) else None
  | _ => None
  end.

(* Whether <law> holds a conversion of <sel>. *)
Ltac2 belongs (sel : selection) (law : constr) : bool :=
  match peel 0 (Constr.type law) with
  | (_, body) => mentions_one sel body
  end.

(* The laws of the conversions of <sel>, as [left_side] reads them. *)
Ltac2 of_kind (sel : selection) (known : constr list) (equation : bool)
  : (constr * int * constr) list :=
  somes (List.map (left_side equation) (List.filter (belongs sel) known)).

(* <used> gains every conversion of <sel> that occurs in <t>. *)
Ltac2 note (sel : selection) (used : constr list Ref.ref) (t : constr) :=
  List.iter
    (fun pair =>
      match pair with
      | (into, _) =>
          if mentions into t
          then
            if List.exist (Constr.equal into) (Ref.get used)
            then ()
            else Ref.set used (into :: Ref.get used)
          else ()
      end)
    sel.

(* <used> gains the conversions of <sel> that the equation <t> moves along:
 * those its left side holds, or else those its right side holds.
 *)
Ltac2 note_equation (sel : selection) (used : constr list Ref.ref) (t : constr) :=
  match left_of t with
  | Some left => if mentions_one sel left then note sel used left else note sel used t
  | None => note sel used t
  end.

(* Whether <p>, whose [Rel]s stand for the <n> binders of a law, is <t> as
 * written once each binder takes a value; the values are kept in <slots>.
 *)
Ltac2 rec matches (n : int) (slots : constr option array) (p : constr) (t : constr) : bool :=
  match Constr.Unsafe.kind p with
  | Constr.Unsafe.Rel i =>
      let k := Int.sub n i in
      if Int.lt k 0
      then false
      else
        match Array.get slots k with
        | Some u => Constr.equal u t
        | None => (Array.set slots k (Some t); true)
        end
  | Constr.Unsafe.App f args =>
      match Constr.Unsafe.kind t with
      | Constr.Unsafe.App g brgs =>
          if Int.equal (Array.length args) (Array.length brgs)
          then
            if matches n slots f g
            then List.for_all2 (matches n slots) (Array.to_list args) (Array.to_list brgs)
            else false
          else false
      | _ => false
      end
  | _ => Constr.equal p t
  end.

(* <law> put to the values of its binders; [None] when one of them took none. *)
Ltac2 instance (law : constr) (n : int) (slots : constr option array) : constr option :=
  let values := Array.to_list slots in
  if List.for_all (fun s => match s with Some _ => true | None => false end) values
  then
    if Int.equal n 0
    then Some law
    else
      Some (Constr.Unsafe.make
              (Constr.Unsafe.App law
                (Array.of_list (List.map (fun s => match s with Some x => x | None => law end)
                                  values))))
  else None.

(* The first law whose left side is <t>, put to the values that make it so. *)
Ltac2 rec first_instance (laws : (constr * int * constr) list) (t : constr) : constr option :=
  match laws with
  | [] => None
  | entry :: rest =>
      match entry with
      | (law, n, side) =>
          let slots := Array.make n None in
          let found := if matches n slots side t then instance law n slots else None in
          match found with
          | Some e => Some e
          | None => first_instance rest t
          end
      end
  end.

(* The head of an application, unless it is a binder of a law. *)
Ltac2 head (t : constr) : constr option :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App f _ =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Rel _ => None
      | _ => Some f
      end
  | _ => None
  end.

Ltac2 rec distinct (seen : constr list) (xs : constr option list) : constr list :=
  match xs with
  | [] => seen
  | x :: rest =>
      match x with
      | Some f =>
          if List.exist (Constr.equal f) seen then distinct seen rest else distinct (f :: seen) rest
      | None => distinct seen rest
      end
  end.

(* The laws, each with the head of its left side; the distinct heads; and
 * whether some left side has no head, so that its law is tried at every
 * term. A term whose head is none of the heads is the left side of no law:
 * a long literal then costs one comparison of heads at each of its terms,
 * not one trial of each law.
 *)
Ltac2 Type index :=
  { entries : (constr option * (constr * int * constr)) list;
    heads : constr list;
    headless : bool }.

Ltac2 indexed (laws : (constr * int * constr) list) : index :=
  let entries :=
    List.map (fun entry => match entry with (_, _, side) => (head side, entry) end) laws in
  let sides := List.map (fun pair => match pair with (h, _) => h end) entries in
  { entries := entries;
    heads := distinct [] sides;
    headless := List.exist (fun h => match h with None => true | Some _ => false end) sides }.

(* [first_instance] among the laws whose head is <h>, the head of <t>. *)
Ltac2 rec first_among
  (entries : (constr option * (constr * int * constr)) list) (h : constr option) (t : constr)
  : constr option :=
  match entries with
  | [] => None
  | pair :: rest =>
      match pair with
      | (lh, entry) =>
          let candidate :=
            match lh with
            | None => true
            | Some f =>
                match h with
                | Some g => Constr.equal f g
                | None => false
                end
            end in
          let found := if candidate then first_instance [entry] t else None in
          match found with
          | Some e => Some e
          | None => first_among rest h t
          end
      end
  end.

Ltac2 first_indexed (i : index) (t : constr) : constr option :=
  let h := head t in
  let worth :=
    if i.(headless)
    then true
    else
      match h with
      | Some g => List.exist (Constr.equal g) (i.(heads))
      | None => false
      end in
  if worth then first_among (i.(entries)) h t else None.

(* The first closed subterm of <t>, outermost first, that <found> takes, with
 * what it gives there.
 *)
Ltac2 rec search (found : constr -> 'a option) (t : constr) : 'a option :=
  let here := if Constr.Unsafe.is_closed t then found t else None in
  match here with
  | Some x => Some x
  | None =>
      let result := Ref.ref None in
      Constr.Unsafe.iter
        (fun c =>
          match Ref.get result with
          | None => Ref.set result (search found c)
          | Some _ => ()
          end)
        t;
      Ref.get result
  end.

(* The domain [A] of a conversion [into : A -> B]. *)
Ltac2 domain (into : constr) : constr option :=
  match Constr.Unsafe.kind (Constr.type into) with
  | Constr.Unsafe.Prod b _ => Some (Constr.Binder.type b)
  | _ => None
  end.

(* The conversion of <sel> that <t> puts to a value, with that value. *)
Ltac2 converted (sel : selection) (t : constr) : (constr * constr) option :=
  List.fold_left
    (fun found c =>
      match found with
      | Some x => Some x
      | None =>
          match c with
          | (into, _) =>
              match applied into t with
              | Some x => Some (into, x)
              | None => None
              end
          end
      end)
    None sel.

(* The reduction that unfolds the conversion <c> and no other definition. *)
Ltac2 unfolding (c : constant) : Std.red_flags :=
  { Std.rStrength := Std.Norm; Std.rBeta := true; Std.rMatch := true; Std.rFix := true;
    Std.rCofix := true; Std.rZeta := true; Std.rDelta := false; Std.rConst := [Std.ConstRef c] }.

(* The reduction that computes a function put to a constructor, opening no definition. *)
Ltac2 computing : Std.red_flags :=
  { Std.rStrength := Std.Norm; Std.rBeta := true; Std.rMatch := true; Std.rFix := true;
    Std.rCofix := true; Std.rZeta := true; Std.rDelta := false; Std.rConst := [] }.

(* The function a conversion that a class gives holds: for [@Into.into A B I], the field of
 * the instance [I]; [None] for a conversion that is a definition.
 *)
Ltac2 held (into : constr) : constr option :=
  match Constr.Unsafe.kind into with
  | Constr.Unsafe.App _ front =>
      match Constr.Unsafe.kind (Std.eval_hnf (Array.get front (Int.sub (Array.length front) 1)))
      with
      | Constr.Unsafe.App c fields =>
          match Constr.Unsafe.kind c with
          | Constr.Unsafe.Constructor _ _ =>
              Some (Array.get fields (Int.sub (Array.length fields) 1))
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

(* <t> with the function <f> written back as the conversion <into> wherever it stands, as
 * [cbn] writes a recursive call back as the name of its function.
 *)
Ltac2 rec refold (f : constr) (into : constr) (t : constr) : constr :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App g args =>
      let args' := Array.map (refold f into) args in
      if Constr.equal g f
      then
        match Constr.Unsafe.kind into with
        | Constr.Unsafe.App h front =>
            Constr.Unsafe.make (Constr.Unsafe.App h (Array.append front args'))
        | _ => Constr.Unsafe.make (Constr.Unsafe.App into args')
        end
      else Constr.Unsafe.make (Constr.Unsafe.App (refold f into g) args')
  | _ => if Constr.equal t f then into else Constr.Unsafe.map (refold f into) t
  end.

(* <t> when it is a conversion put to a constructor, with the term the conversion computes it
 * to: a conversion that is a definition is unfolded once; the function a class's conversion
 * holds is put to the constructor, every other conversion left folded, and a recursive call
 * written back as the conversion.
 *)
Ltac2 computed (sel : selection) (t : constr) : (constr * constr) option :=
  match converted sel t with
  | Some (into, argument) =>
      let head :=
        match Constr.Unsafe.kind argument with
        | Constr.Unsafe.App g _ => g
        | _ => argument
        end in
      match Constr.Unsafe.kind head with
      | Constr.Unsafe.Constructor _ _ =>
          let value :=
            match held into with
            | Some f =>
                refold f into
                  (Std.eval_cbn computing
                     (Constr.Unsafe.make (Constr.Unsafe.App f (Array.make 1 argument))))
            | None =>
                match Constr.Unsafe.kind into with
                | Constr.Unsafe.Constant c _ => Std.eval_cbn (unfolding c) t
                | _ => t
                end
            end in
          if Constr.equal value t then None else Some (t, value)
      | _ => None
      end
  | None => None
  end.

Ltac2 rec replace (u : constr) (v : constr) (t : constr) : constr :=
  if Constr.equal t u then v else Constr.Unsafe.map (replace u v) t.

Ltac2 Type place := [ Goal | Premise (ident) ].

Ltac2 statement (p : place) : constr :=
  match p with
  | Goal => Control.goal ()
  | Premise h => Constr.type (Control.hyp h)
  end.

(* <p> rewritten with the equation <e> by the [leibniz] tactic. *)
Ltac2 rewrite (p : place) (e : constr) :=
  match p with
  | Goal => LEIBNIZ.leibniz_named None preterm:($e) [] true
  | Premise h => LEIBNIZ.leibniz_named None preterm:($e) [h] false
  end.

Ltac2 change (p : place) (s : constr) :=
  match p with
  | Goal => Std.change None (fun _ => s) Auxiliary.goal
  | Premise h => Std.change None (fun _ => s) (Auxiliary.type_of h)
  end.

(* [into] pushed in <p> a step at a time, by a law first and through a
 * constructor next; [true] once a step was taken. A law whose right side
 * holds its own left side would never stop, so the steps are counted.
 *)
Ltac2 rec push
  (sel : selection) (used : constr list Ref.ref) (p : place) (i : index) (steps : int)
  (moved : bool) : bool :=
  if Int.equal steps 0
  then Local.refuse [says "mutatis mutandis: the laws keep applying without end"]
  else
    let s := statement p in
    match search (first_indexed i) s with
    | Some e =>
        (note_equation sel used (Constr.type e);
         rewrite p e; push sel used p i (Int.sub steps 1) true)
    | None =>
        match search (computed sel) s with
        | Some (u, v) =>
            (note sel used u; change p (replace u v s); push sel used p i (Int.sub steps 1) true)
        | None => moved
        end
    end.

(* <s> moved, with a proof of the moved statement from <s> and one back. *)
Ltac2 rec moved (sel : selection) (known : constr list) (used : constr list Ref.ref) (s : constr)
  : (constr * constr * constr) option :=
  match Constr.Unsafe.kind s with
  | Constr.Unsafe.App head args =>
      if Constr.equal head constr:(Negation)
      then
        match moved sel known used (Array.get args 0) with
        | Some (s', forth, back) =>
            Some (constr:(Negation $s'),
                  constr:(Negation.Law.contraposition $back),
                  constr:(Negation.Law.contraposition $forth))
        | None => None
        end
      else if Constr.equal head constr:(@Identity)
      then
        let a := Array.get args 0 in
        let x := Array.get args 1 in
        let y := Array.get args 2 in
        match List.find_opt
                (fun c =>
                  match c with
                  | (into, _) =>
                      match domain into with
                      | Some d => Constr.equal d a
                      | None => false
                      end
                  end)
                sel with
        | Some (into, injectivity) =>
            note sel used into;
            let s' := constr:(Identity ($into $x) ($into $y)) in
            Some (s',
                  constr:(fun (e : $s) => Identity.congruence $into e),
                  constr:(fun (e : $s') => $injectivity $x $y e))
        | None => None
        end
      else
        match first_instance (of_kind sel known false) s with
        | Some law =>
            (match Constr.Unsafe.kind (Constr.type law) with
             | Constr.Unsafe.App _ sides => note sel used (Array.get sides 1)
             | _ => ()
             end);
            match Constr.Unsafe.kind (Constr.type law) with
            | Constr.Unsafe.App _ sides =>
                Some (Array.get sides 1,
                      constr:(Biconditional.Law.forward.elimination $law),
                      constr:(Biconditional.Law.backward.elimination $law))
            | _ => None
            end
        | None => None
        end
  | _ => None
  end.

(* The statement of <p> moved, when it is an equation or a relation with a
 * law; [true] when it was.
 *)
Ltac2 move_statement (sel : selection) (known : constr list) (used : constr list Ref.ref) (p : place)
  : bool :=
  match moved sel known used (statement p) with
  | Some (s', forth, back) =>
      match p with
      | Goal => (Control.refine (fun () => open_constr:($back (_ : $s'))); true)
      | Premise h =>
          let proof := Control.hyp h in
          (Auxiliary.replace_hypothesis h constr:($forth $proof); true)
      end
  | None => false
  end.

Ltac2 move (sel : selection) (known : constr list) (used : constr list Ref.ref) (p : place) : bool :=
  let relation := move_statement sel known used p in
  let pushed := push sel used p (indexed (of_kind sel known true)) 1000 false in
  if relation then true else pushed.

Ltac2 check_hypothesis (h : ident) :=
  match List.find_opt (fun x => match x with (y, _, _) => Ident.equal h y end)
          (Control.hyps ()) with
  | None =>
      Local.refuse [says "mutatis mutandis: "; Message.of_ident h; says " is not in the context"]
  | Some (_, Some _, _) =>
      Local.refuse [says "mutatis mutandis: "; Message.of_ident h;
                    says " is a local definition, which mutatis mutandis does not move"]
  | Some (_, None, t) =>
      if is_proposition t
      then ()
      else
        Local.refuse [says "mutatis mutandis: "; Message.of_ident h; says " is not a proposition"]
  end.

(* The conversion of type <pair>, [<source> -> <target>], that [injection] gives. *)
Ltac2 given (pair : constr) : (constr * constr) option :=
  match Constr.Unsafe.kind pair with
  | Constr.Unsafe.Prod b target =>
      if Constr.Unsafe.is_closed target
      then
        match Control.case (fun () => injection (Constr.Binder.type b) target) with
        | Val (c, _) => Some c
        | Err _ => None
        end
      else None
  | _ => None
  end.

(* The registered conversion whose type is <pair>, [<source> -> <target>], or
 * else the one a class gives.
 *)
Ltac2 selected (registered : (constr * constr) list) (written : preterm) : constr * constr :=
  let pair := Constr.pretype written in
  let fits :=
    List.filter
      (fun c => match c with (into, _) => Unification.conv_full (Constr.type into) pair end)
      registered in
  match fits with
  | [] =>
      match given pair with
      | Some c => c
      | None =>
          Local.refuse
            [says "mutatis mutandis: no registered conversion has the type ";
             Message.of_constr pair]
      end
  | c :: rest =>
      let same d :=
        match c with
        | (into, _) => match d with (into', _) => Constr.equal into into' end
        end in
      if List.for_all same rest
      then c
      else
        Local.refuse
          [says "mutatis mutandis: more than one registered conversion has the type ";
           Message.of_constr pair]
  end.

(* Refused when a conversion of <sel> moved nothing. *)
Ltac2 all_used (sel : selection) (used : constr list Ref.ref) :=
  List.iter
    (fun pair =>
      match pair with
      | (into, _) =>
          if List.exist (Constr.equal into) (Ref.get used)
          then ()
          else
            Local.refuse
              [says "mutatis mutandis: nothing moves along "; Message.of_constr (Constr.type into)]
      end)
    sel.

Ltac2 mutatis_mutandis (pairs : preterm list) (hypotheses : ident list) (goal : bool) :=
  Control.enter (fun () =>
    let sel := List.map (selected (conversions ())) pairs in
    let known := laws () in
    let used := Ref.ref [] in
    List.iter
      (fun h =>
        check_hypothesis h;
        if move sel known used (Premise h)
        then ()
        else
          Local.refuse [says "mutatis mutandis: "; Message.of_ident h; says " has nothing to move"])
      hypotheses;
    if goal
    then
      if move sel known used Goal
      then ()
      else Local.refuse [says "mutatis mutandis: the goal has nothing to move"]
    else ();
    all_used sel used).

(* Every hypothesis that is a proposition and the goal; at least one must move. *)
Ltac2 mutatis_mutandis_everywhere (pairs : preterm list) :=
  Control.enter (fun () =>
    let sel := List.map (selected (conversions ())) pairs in
    let known := laws () in
    let used := Ref.ref [] in
    let changed :=
      List.fold_left
        (fun acc x =>
          match x with
          | (h, None, t) =>
              if is_proposition t then (if move sel known used (Premise h) then true else acc) else acc
          | (_, Some _, _) => acc
          end)
        false (Control.hyps ()) in
    let goal_changed := if is_proposition (Control.goal ()) then move sel known used Goal else false in
    if changed then ()
    else if goal_changed then ()
    else
      Local.refuse
        [says "mutatis mutandis: nothing moves, neither in the context nor in the goal"];
    all_used sel used).

#[global]
Ltac2 Notation "mutatis" "mutandis" pairs(list1(preterm, ","))
  "in" hypotheses(list1(context_name, ",")) :=
  mutatis_mutandis pairs (Local.context_idents "mutatis mutandis" hypotheses) false.

#[global]
Ltac2 Notation "mutatis" "mutandis" pairs(list1(preterm, ",")) "in" "|-" "*" :=
  mutatis_mutandis pairs [] true.

#[global]
Ltac2 Notation "mutatis" "mutandis" pairs(list1(preterm, ","))
  "in" hypotheses(list1(context_name, ",")) "|-" "*" :=
  mutatis_mutandis pairs (Local.context_idents "mutatis mutandis" hypotheses) true.

#[global]
Ltac2 Notation "mutatis" "mutandis" pairs(list1(preterm, ",")) "in" "*" :=
  mutatis_mutandis_everywhere pairs.
