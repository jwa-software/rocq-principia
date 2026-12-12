(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Export Tactic.Ltac.
From Principia Require Import Tactic.Local.
From Ltac2 Require Array Constr Control Env Fresh Ident Int List Message Ref Std.

(* The Ltac2 functions that more than one tactic uses. *)

(* The four places a step of this layer acts on, as [in] spells them:
 *
 *   in <hypotheses>          hypotheses
 *   in <hypotheses> |- *     hypotheses_and_goal
 *   in |- *                  goal
 *   in *                     everywhere
 *
 * as the [Std.clause] a primitive tactic takes. The notations spell the
 * places out themselves rather than take Ltac2's own [clause]: that would
 * also accept [at <n>] with no [in].
 *)

Ltac2 hypotheses (names : ident list) : Std.clause :=
  { Std.on_hyps := Some (List.map (fun h => (h, Std.AllOccurrences, Std.InHyp)) names);
    Std.on_concl := Std.NoOccurrences }.

Ltac2 hypotheses_and_goal (names : ident list) : Std.clause :=
  { Std.on_hyps := Some (List.map (fun h => (h, Std.AllOccurrences, Std.InHyp)) names);
    Std.on_concl := Std.AllOccurrences }.

Ltac2 goal : Std.clause :=
  { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences }.

Ltac2 everywhere : Std.clause :=
  { Std.on_hyps := None; Std.on_concl := Std.AllOccurrences }.

(* The body and the type of a name of the context, the body being [None]
 * for a hypothesis; [None] for a name the context does not hold.
 *)
Ltac2 entry (x : ident) : (constr option * constr) option :=
  match List.find_opt (fun h => match h with (y, _, _) => Ident.equal x y end)
          (Control.hyps ()) with
  | Some h => match h with (_, body, type) => Some (body, type) end
  | None => None
  end.

Ltac2 same_body (a : constr option) (b : constr option) : bool :=
  match a with
  | Some a => match b with Some b => Constr.equal a b | None => false end
  | None => match b with Some _ => false | None => true end
  end.

Ltac2 same_entry (a : constr option * constr) (b : constr option * constr) : bool :=
  match a with
  | (body_a, type_a) =>
      match b with
      | (body_b, type_b) =>
          if same_body body_a body_b then Constr.equal type_a type_b else false
      end
  end.

Ltac2 same_context
  (a : (ident * constr option * constr) list) (b : (ident * constr option * constr) list) : bool :=
  List.for_all2
    (fun x y =>
      match x with
      | (_, body_x, type_x) =>
          match y with
          | (_, body_y, type_y) => same_entry (body_x, type_x) (body_y, type_y)
          end
      end)
    a b.


Ltac2 rec mark (x : ident) (found : bool Ref.ref) (c : constr) :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Var y => if Ident.equal x y then Ref.set found true else ()
  | _ => Constr.Unsafe.iter (mark x found) c
  end.

Ltac2 occurs (x : ident) (c : constr) : bool :=
  let found := Ref.ref false in
  (mark x found c; Ref.get found).

Ltac2 mentions (xs : ident list) (c : constr) : bool :=
  List.exist (fun x => occurs x c) xs.

(* The context lists a hypothesis after everything it depends on, so one
 * pass in that order gathers the dependents of the names given.
 *)
Ltac2 with_dependents (hypotheses : ident list) : ident list :=
  List.fold_left
    (fun gathered h =>
      match h with
      | (y, body, type) =>
          if List.exist (Ident.equal y) gathered
          then gathered
          else
            let depends :=
              if mentions gathered type
              then true
              else match body with Some b => mentions gathered b | None => false end in
            if depends then List.append gathered [y] else gathered
      end)
    hypotheses (Control.hyps ()).

Ltac2 names_message (xs : ident list) (prefix : string) : message :=
  List.fold_left
    (fun m x =>
      Message.concat m
        (Message.concat (Message.of_string " ")
            (Message.concat (Message.of_string prefix) (Message.of_ident x))))
    (Message.of_string "") xs.

Ltac2 depends_on (h : ident) (x : ident) : bool :=
  match List.find_opt
          (fun d => match d with (y, _, _) => Ident.equal h y end)
          (Control.hyps ()) with
  | Some (_, body, type) =>
      if occurs x type then true
      else match body with Some b => occurs x b | None => false end
  | None => false
  end.

Ltac2 rec check_order (who : string) (xs : ident list) :=
  match xs with
  | [] => ()
  | x :: rest =>
      match List.find_opt (fun y => depends_on x y) rest with
      | Some y =>
          Local.refuse [Message.of_string who; Message.of_string ": "; Message.of_ident x;
                        Message.of_string " depends on "; Message.of_ident y;
                        Message.of_string ", so "; Message.of_ident y;
                        Message.of_string " comes first"]
      | None => check_order who rest
      end
  end.

Ltac2 extro_names (who : string) (xs : ident list) :=
  Control.enter (fun () =>
    List.iter
      (fun x =>
        if Local.in_context x then ()
        else Local.refuse [Message.of_string who; Message.of_string ": "; Message.of_ident x;
                            Message.of_string " is not in the context"])
      xs;
    check_order who xs;
    let gathered := with_dependents xs in
    let left :=
      List.filter (fun y => if List.exist (Ident.equal y) xs then false else true) gathered in
    match left with
    | [] => Std.revert xs
    | _ =>
        Local.refuse [Message.of_string who; Message.of_string ":";
                      names_message left "";
                      Message.of_string " would be left depending on what goes back; write extros";
                      names_message gathered "&"]
    end).

Ltac2 rec next_after (h : ident) (hyps : (ident * constr option * constr) list) : ident option :=
  match hyps with
  | [] => None
  | x :: rest =>
      match x with
      | (y, _, _) =>
          if Ident.equal y h
          then match rest with (z, _, _) :: _ => Some z | [] => None end
          else next_after h rest
      end
  end.

(* <h> replaced by <proof>, for the tactics that rewrite a hypothesis in
 * place. The new [h] goes back where the old one stood, unless its
 * statement now names something that stands later. [Std.MoveAfter n] puts
 * it just above [n] as the context is printed: Ltac2 counts from the other
 * end.
 *)
Ltac2 replace_hypothesis (h : ident) (proof : constr) :=
  let next := next_after h (Control.hyps ()) in
  let y := Fresh.in_goal h in
  Std.specialize (proof, Std.NoBindings) (Some (Std.IntroNaming (Std.IntroIdentifier y)));
  Std.clear [h];
  Std.rename [(y, h)];
  match next with
  | Some n => Control.once_plus (fun () => Std.move h (Std.MoveAfter n)) (fun _ => ())
  | None => ()
  end.

Ltac2 type_of (x : ident) : Std.clause :=
  { Std.on_hyps := Some [(x, Std.AllOccurrences, Std.InHypTypeOnly)];
    Std.on_concl := Std.NoOccurrences }.

Ltac2 value_of (x : ident) : Std.clause :=
  { Std.on_hyps := Some [(x, Std.AllOccurrences, Std.InHypValueOnly)];
    Std.on_concl := Std.NoOccurrences }.

(* Rocq's own [Not convertible.] names neither the value nor the types, so
 * it is replaced. <e> is the value as the step wrote it; <x> holds it, under
 * a fresh name when the step shadows one.
 *)
Ltac2 retype (who : string) (e : constr) (x : ident) (t : constr) :=
  let before := Constr.type (Control.hyp x) in
  Control.once_plus
    (fun () => Std.change None (fun _ => t) (type_of x))
    (fun _ =>
      Local.refuse [Message.of_string who; Message.of_string ": "; Message.of_constr e;
                    Message.of_string " has type "; Message.of_constr before;
                    Message.of_string ", which is not convertible with "; Message.of_constr t]).

(* The new value <y> is bound first, so that <e> may still mention the old
 * <x>. If the old <x> is a definition, its body is written into <y> in its
 * place, which leaves <y> free of it; then the old <x> is cleared, and <y>
 * takes the name. The [clear] fails, with the whole step, when something
 * else still depends on the old <x>.
 *)
Ltac2 shadow_with (x : ident) (y : ident) :=
  Control.once_plus
    (fun () => Std.unfold [(Std.VarRef x, Std.AllOccurrences)] (value_of y))
    (fun _ => ());
  Std.clear [x];
  Std.rename [(y, x)].

(* <e> read with <T> as its expected type, so that what only <T> decides,
 * such as the side [a \disj _] leaves open, is inferred. An <e> that
 * reads on its own but not as <T> is refused in the words of [retype]; one
 * that does not read at all keeps Rocq's error, which says why.
 *)
Ltac2 read_as (who : string) (t : constr) (e : preterm) : unit -> constr :=
  fun () =>
    Control.once_plus
      (fun () =>
        Constr.Pretype.pretype
          Constr.Pretype.Flags.constr_flags (Constr.Pretype.expected_oftype t) e)
      (fun error =>
        let alone :=
          Control.once_plus
            (fun () =>
              Some (Constr.Pretype.pretype
                      Constr.Pretype.Flags.constr_flags
                      Constr.Pretype.expected_without_type_constraint e))
            (fun _ => None) in
        match alone with
        | Some c =>
            Local.refuse [Message.of_string who; Message.of_string ": "; Message.of_constr c;
                          Message.of_string " has type "; Message.of_constr (Constr.type c);
                          Message.of_string ", which is not convertible with ";
                          Message.of_constr t]
        | None => Control.zero error
        end).

(* A value is read at level 200, which takes Rocq's cast [<e> : <T>] in; a
 * value cast at its top is refused, the type having one place, before [:=].
 *)
Ltac2 value (who : string) (read : unit -> constr) : constr :=
  let c := Local.checked who read in
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Cast _ _ _ =>
      Local.refuse [Message.of_string who;
                    Message.of_string ": a type after the value is not taken; ";
                    Message.of_string "write it before :=, as "; Message.of_string who;
                    Message.of_string " <x> : <T> := <e>"]
  | _ => c
  end.

(* The type [=] stands for, set with [Ltac2 Set] by the file that defines
 * it; until then nothing is an equation.
 *)
Ltac2 mutable equality : unit -> constr option := fun () => None.

Ltac2 is_equality (head : constr) : bool :=
  match equality () with
  | Some e => Constr.equal head e
  | None => false
  end.

(* Whether a statement is an equation [<a> = <b>] as it is written. *)
Ltac2 is_equation (t : constr) : bool :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App head args =>
      if Int.lt (Array.length args) 2 then false else is_equality head
  | _ => false
  end.

(* The symmetry law of the equation [equality] names, set with
 * [Ltac2 Set] by the file that proves it; until then nothing is flipped.
 *)
Ltac2 mutable symmetry : unit -> constr option := fun () => None.

(* The negation and its contraposition law, set the same way. *)
Ltac2 mutable negation : unit -> (constr * constr) option := fun () => None.

(* The type with its equation flipped beneath any number of negations, and that number. *)
Ltac2 rec flipped (t : constr) : (constr * int) option :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App head args =>
      if is_equality head
      then
        if Int.equal (Array.length args) 3
        then
          Some (Constr.Unsafe.make (Constr.Unsafe.App head
                  (Array.of_list [Array.get args 0; Array.get args 2; Array.get args 1])), 0)
        else None
      else
        match negation () with
        | Some pair =>
            let (negated, _) := pair in
            if Constr.equal head negated
            then
              if Int.equal (Array.length args) 1
              then
                match flipped (Array.get args 0) with
                | Some inner =>
                    let (t', depth) := inner in
                    Some (Constr.Unsafe.make (Constr.Unsafe.App head (Array.of_list [t'])),
                          Int.add depth 1)
                | None => None
                end
              else None
            else None
        | None => None
        end
  | _ => None
  end.

(* A function from a proof of a type to a proof of its flip, [depth] negations deep. *)
Ltac2 rec flipper (depth : int) : constr :=
  if Int.equal depth 0
  then
    match symmetry () with
    | Some law => open_constr:($law _ _ _)
    | None => Control.zero (Tactic_failure None)
    end
  else
    match negation () with
    | Some pair =>
        let (_, law) := pair in
        let inner := flipper (Int.sub depth 1) in
        open_constr:($law _ _ $inner)
    | None => Control.zero (Tactic_failure None)
    end.

(* [c] with the equation of its type flipped; a type that is no such equation is refused. *)
Ltac2 flip (c : constr) : constr :=
  match flipped (Constr.type c) with
  | Some pair =>
      let (_, depth) := pair in
      let f := flipper depth in
      open_constr:($f $c)
  | None => Control.zero (Tactic_failure None)
  end.

Ltac2 not_an_equation (who : string) (c : constr) :=
  Local.refuse [Message.of_string who; Message.of_string ": "; Message.of_constr c;
                Message.of_string " proves "; Message.of_constr (Constr.type c);
                Message.of_string ", which is not an equation"].

Ltac2 must_be_equation (who : string) (c : constr) :=
  match Constr.Unsafe.kind (Constr.type c) with
  | Constr.Unsafe.App head _ => if is_equality head then () else not_an_equation who c
  | _ => not_an_equation who c
  end.

(* The name a [|-] gives must be new. *)
Ltac2 must_be_new (who : string) (p : Std.intro_pattern) :=
  match p with
  | Std.IntroNaming (Std.IntroIdentifier x) =>
      if Local.in_context x
      then Local.refuse [Message.of_string who; Message.of_string ": "; Message.of_ident x;
                        Message.of_string " is already in the context"]
      else ()
  | _ => ()
  end.

(* The two sides of the goal, a junction [<head> A B] once the head of the goal
 * is computed, so that a definition standing for a junction is one; any other
 * goal is refused, naming <noun>.
 *)
Ltac2 junction_sides (who : string) (noun : string) (head : constr) : constr * constr :=
  let refuse () :=
    Local.refuse [Message.of_string who; Message.of_string ": the goal is not ";
                  Message.of_string noun] in
  match Constr.Unsafe.kind (Std.eval_hnf (Control.goal ())) with
  | Constr.Unsafe.App h args =>
      if Constr.equal h head
      then
        if Int.equal (Array.length args) 2
        then (Array.get args 0, Array.get args 1)
        else refuse ()
      else refuse ()
  | _ => refuse ()
  end.

(* The goal refined by <built>, whose holes become goals in their order, each
 * closed by <close> with the proof that <proofs> gives for it.
 *)
Ltac2 close_holes (built : unit -> constr) (close : preterm -> unit) (proofs : preterm list) :=
  Control.refine built;
  Control.dispatch (List.map (fun p => fun () => close p) proofs).

(* Tries each branch in turn and keeps the first that succeeds; a later
 * failure does not come back to try the next, as [Control.plus] alone
 * would. When none succeeds, [refusal] says why.
 *)
Ltac2 rec first_branch (refusal : unit -> unit) (branches : (unit -> unit) list) :=
  match branches with
  | [] => refusal ()
  | branch :: rest => Control.once_plus branch (fun _ => first_branch refusal rest)
  end.

(* The second premise with its equation flipped. *)
Ltac2 flipped_premise (h : preterm) : preterm :=
  let c := flip (Local.elaborate h) in
  preterm:($c).

(* Every branch on the second premise as written, then every branch on it flipped. *)
Ltac2 with_flipped (h : preterm) (branches : (preterm -> unit) list) : (unit -> unit) list :=
  List.append
    (List.map (fun branch => fun () => branch h) branches)
    (List.map (fun branch => fun () => branch (flipped_premise h)) branches).

(* The one branch on the second premise as written, else on it flipped; when both fail, the
 * error is the first one.
 *)
Ltac2 as_written_or_flipped (h : preterm) (branch : preterm -> unit) :=
  match Control.case (fun () => branch h) with
  | Val _ => ()
  | Err first =>
      Control.once_plus (fun () => branch (flipped_premise h)) (fun _ => Control.zero first)
  end.

(* A premise and its type, printed from the elaborated term, where [&h] reads [h]. *)
Ltac2 premise (h : preterm) : message :=
  Control.once_plus
    (fun () =>
      let t := Local.elaborate h in
      Message.concat (Message.of_constr t)
        (Message.concat (Message.of_string " proves ")
            (Message.of_constr (Constr.type t))))
    (fun _ => Message.of_string "a premise that does not type on its own").

(* The refusal of a modus whose two premises fit none of its forms. *)
Ltac2 refuse_premises (who : string) (forms : string) (h1 : preterm) (h2 : preterm) :=
  Control.zero
    (Tactic_failure
      (Some (Message.concat (Message.of_string who)
            (Message.concat (Message.of_string ": ")
            (Message.concat (premise h1)
            (Message.concat (Message.of_string " and ")
            (Message.concat (premise h2)
            (Message.concat (Message.of_string "; the rule takes ")
                (Message.of_string forms))))))))).

(* The goal closed by the first item of <items>, taken from the front, that
 * <close> takes. <line> words what [sed fusius] prints for the item that
 * closes, from its name and its statement, and <none> says that no item
 * did: an error when <strict>, a printed line when not <strict> and
 * <verbose>, and nothing otherwise.
 *
 * The line is worded before the goal is closed: once it is closed there is
 * no context to read the statement in.
 *)
Ltac2 rec close_by_first
  (close : constr -> unit) (line : ident -> constr -> message) (none : message)
  (strict : bool) (verbose : bool) (items : (ident * constr option * constr) list) : unit :=
  match items with
  | [] =>
      if strict
      then Control.zero (Tactic_failure (Some none))
      else if verbose
      then Message.print none
      else ()
  | item :: rest =>
      match item with
      | (x, _, t) =>
          let p := Control.hyp x in
          let said := line x t in
          Control.once_plus
            (fun () => close p; if verbose then Message.print said else ())
            (fun _ => close_by_first close line none strict verbose rest)
      end
  end.

(* The goal closed as [close_by_first] closes it; failing that, the next premise of the goal
 * moved into the context, as [intro] moves it, and the items tried again, until no premise is
 * left. A premise at a time, since a premise moved in may be what a later item proves.
 *)
Ltac2 rec close_by_first_after_premises
  (close : constr -> unit) (line : ident -> constr -> message) (none : message)
  (verbose : bool) : unit :=
  Control.once_plus
    (fun () => close_by_first close line none true verbose (Control.hyps ()))
    (fun e =>
      if Control.once_plus (fun () => Std.intro None None; true) (fun _ => false)
      then close_by_first_after_premises close line none verbose
      else Control.zero e).

(* The goal closed from the context as [close_by_first_after_premises] closes it, <premise>
 * wording the line of [sed fusius] for a premise moved in. When it is not closed, the premises
 * are taken back out.
 *)
Ltac2 close_by_first_or_premises
  (close : constr -> unit) (line : ident -> constr -> message)
  (premise : ident -> constr -> message) (none : message) (strict : bool) (verbose : bool)
  : unit :=
  let before := List.map (fun item => match item with | (x, _, _) => x end) (Control.hyps ()) in
  let worded :=
    fun (x : ident) (t : constr) =>
      if List.mem Ident.equal x before then line x t else premise x t in
  Control.once_plus
    (fun () => close_by_first_after_premises close worded none verbose)
    (fun _ =>
      if strict
      then Control.zero (Tactic_failure (Some none))
      else if verbose
      then Message.print none
      else ()).

(* The definitions a step names, as [unfold] and [apply \delta-reduction]
 * read them: a global definition as in a term, [Negation] or [Nat.add], and a
 * local definition of the context by [&P]; a local one never hides a global
 * one of the same name. The name is read as a term, which may add holes for
 * implicit arguments: the head is taken, and the answer leaves by an
 * exception, which undoes the holes. <who> names the tactic in each message.
 *)
Ltac2 rec head (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App f _ => head f
  | _ => c
  end.

Ltac2 Type exn ::= [ Definition_read (Std.reference * message) ].

Ltac2 ampersand (x : ident) : message :=
  Message.concat (Message.of_string "&") (Message.of_ident x).

Ltac2 hypothesis_named (who : string) (shown : message) :=
  Local.refuse [Message.of_string who; Message.of_string ": "; shown;
                Message.of_string " is a hypothesis, not a definition; it has nothing to unfold"].

Ltac2 not_a_definition (who : string) (c : constr) :=
  Local.refuse [Message.of_string who; Message.of_string ": "; Message.of_constr c;
                Message.of_string " is not a definition; it has nothing to unfold"].

(* [&x]: the local definition [x] of the context. *)
Ltac2 local_definition (who : string) (x : ident) (global_name : message)
  : Std.reference * message :=
  match entry x with
  | Some (Some _, _) => (Std.VarRef x, ampersand x)
  | Some (None, _) => hypothesis_named who (ampersand x)
  | None =>
      Local.refuse [Message.of_string who; Message.of_string ": "; global_name;
                    Message.of_string " is a global definition; write it without &"]
  end.

(* A bare name: a global definition only. *)
Ltac2 global_definition (who : string) (c : constr) : Std.reference * message :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constant k _ => (Std.ConstRef k, Message.of_constr c)
  | Constr.Unsafe.Var x =>
      match entry x with
      | Some (Some _, _) =>
          Local.refuse [Message.of_string who; Message.of_string ": "; Message.of_ident x;
                        Message.of_string " is a local definition; write "; ampersand x;
                        Message.of_string " to unfold it"]
      | _ => hypothesis_named who (Message.of_ident x)
      end
  | _ => not_a_definition who c
  end.

(* After [&] the name is read without it, so a global of the same name is
 * what the term finds; the local one is then looked up by that name.
 *)
Ltac2 definition (who : string) (d : unit option * (unit -> constr)) : Std.reference * message :=
  match d with
  | (ampersand_written, read) =>
      Control.once_plus
        (fun () =>
          let c := head (read ()) in
          let found :=
            match ampersand_written with
            | Some _ =>
                match Constr.Unsafe.kind c with
                | Constr.Unsafe.Var x => local_definition who x (Message.of_ident x)
                | Constr.Unsafe.Constant k _ =>
                    local_definition who (List.last (Env.path (Std.ConstRef k)))
                      (Message.of_constr c)
                | _ => not_a_definition who c
                end
            | None => global_definition who c
            end in
          Control.zero (Definition_read found))
        (fun e =>
          match e with
          | Definition_read found => found
          | _ => Control.zero e
          end)
  end.

(* The places a step of a conversion rule names after [to], each hypothesis
 * and the goal with the occurrence it may carry:
 *
 *   to <hypotheses>          to &h at <n>, ..., &k at <n>
 *   to <hypotheses> |- *     to &h at <n>, ... |- * at <n>
 *   to |- *                  to |- * at <n>
 *   to *
 *)
Ltac2 Type place :=
  [ Place_hypothesis (ident * int option) | Place_goal (int option) | Place_everywhere ].

Ltac2 places
  (who : string) (hypotheses : ((bool * ident) * int option) list option)
  (goal : int option option) (everywhere : unit option) : place list :=
  let alone () :=
    Local.refuse [Message.of_string who;
                  Message.of_string ": to * stands alone, with no hypothesis and no |- *"] in
  match everywhere with
  | Some _ =>
      match hypotheses with
      | None => match goal with None => [Place_everywhere] | Some _ => alone () end
      | Some _ => alone ()
      end
  | None =>
      let named :=
        match hypotheses with
        | Some hs =>
            List.map
              (fun p =>
                match p with
                | (h, n) => Place_hypothesis (Local.context_ident who h, n)
                end)
              hs
        | None => []
        end in
      match goal with
      | Some n => List.append named [Place_goal n]
      | None =>
          match named with
          | [] =>
              Local.refuse
                [Message.of_string who;
                 Message.of_string ": a place must follow to, such as to |- * for the goal"]
          | _ => named
          end
      end
  end.

(* The places without occurrences, as the rules that take no name read them. *)
Ltac2 places_without_occurrences
  (who : string) (hypotheses : (bool * ident) list option) (goal : unit option)
  (everywhere : unit option) : place list :=
  places who
    (match hypotheses with
     | Some hs => Some (List.map (fun h => (h, None)) hs)
     | None => None
     end)
    (match goal with Some _ => Some None | None => None end)
    everywhere.

(* [convert act strict nothing places] runs [act] on each place, every
 * hypothesis and the goal for [to *], and compares the place before and
 * after: when [strict], a hypothesis or the goal named that [act] leaves
 * unchanged is refused by [nothing], which is told where ("in h", "in the
 * goal"), and [to *] is refused when nothing changes anywhere.
 *)
Ltac2 convert
  (who : string) (act : place -> unit) (strict : bool) (nothing : message -> unit)
  (ps : place list) :=
  let in_place (p : place) :=
    match p with
    | Place_hypothesis (h, _) =>
        match entry h with
        | None =>
            Local.refuse [Message.of_string who; Message.of_string ": "; Message.of_ident h;
                          Message.of_string " is not in the context"]
        | Some before =>
            act p;
            if strict
            then
              match entry h with
              | Some after =>
                  if same_entry before after
                  then nothing (Message.concat (Message.of_string "in ") (Message.of_ident h))
                  else ()
              | None => ()
              end
            else ()
        end
    | Place_goal _ =>
        let before := Control.goal () in
        act p;
        if strict
        then
          if Constr.equal before (Control.goal ())
          then nothing (Message.of_string "in the goal")
          else ()
        else ()
    | Place_everywhere =>
        let hypotheses_before := Control.hyps () in
        let goal_before := Control.goal () in
        List.iter
          (fun h => match h with (x, _, _) => act (Place_hypothesis (x, None)) end)
          hypotheses_before;
        act (Place_goal None);
        if strict
        then
          if same_context hypotheses_before (Control.hyps ())
          then
            if Constr.equal goal_before (Control.goal ())
            then nothing (Message.of_string "anywhere")
            else ()
          else ()
        else ()
    end in
  Control.enter (fun () => List.iter in_place ps).

(* The clause of one hypothesis or of the goal. *)
Ltac2 clause_of (p : place) : Std.clause :=
  match p with
  | Place_hypothesis (h, _) => hypotheses [h]
  | Place_goal _ => goal
  | Place_everywhere => everywhere
  end.

(* What a place states: the type of the hypothesis, or the goal. *)
Ltac2 statement_of (p : place) : constr :=
  match p with
  | Place_hypothesis (h, _) => Constr.type (Control.hyp h)
  | _ => Control.goal ()
  end.

(* The occurrence a place carries. *)
Ltac2 occurrence_of (p : place) : int option :=
  match p with
  | Place_hypothesis (_, n) => n
  | Place_goal n => n
  | Place_everywhere => None
  end.

(* The body of [(fun x . b) c], as [pattern] leaves a statement. *)
Ltac2 abstracted (t : constr) : constr option :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App f _ =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Lambda _ body => Some body
      | _ => None
      end
  | _ => None
  end.

(* How often the variable bound <k> binders up occurs in <c>. *)
Ltac2 rec count_bound (k : int) (found : int Ref.ref) (c : constr) :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Rel i => if Int.equal i k then Ref.set found (Int.add (Ref.get found) 1) else ()
  | _ =>
      Constr.Unsafe.iter_with_binders
        (fun j _ => Int.add j 1) (fun j d => count_bound j found d) k c
  end.

(* Writes <c> for its occurrences in a place, the <n>th only when the place
 * carries <n>, each as [replacement]: Rocq's [pattern] counts the
 * occurrences, as [unfold ... at <n>] does, and [change] puts the new
 * statement, which conversion checks. An <n> past the last occurrence is
 * refused by [missing] before [pattern] meets it, since the error of
 * [pattern] cannot be caught.
 *)
Ltac2 replace_occurrences
  (c : constr) (replacement : constr) (p : place) (missing : int -> unit) :=
  let statement := statement_of p in
  let all := Std.eval_pattern [(c, Std.AllOccurrences)] statement in
  let chosen :=
    match occurrence_of p with
    | None => abstracted all
    | Some k =>
        let total := Ref.ref 0 in
        (match abstracted all with
         | Some body => count_bound 1 total body
         | None => ()
         end;
         if Int.lt k 1
         then (missing k; None)
         else if Int.lt (Ref.get total) k
         then (missing k; None)
         else abstracted (Std.eval_pattern [(c, Std.OnlyOccurrences [k])] statement))
    end in
  match chosen with
  | Some body =>
      let fresh := Constr.Unsafe.substnl [replacement] 0 body in
      Std.change None (fun _ => fresh) (clause_of p)
  | None => ()
  end.
