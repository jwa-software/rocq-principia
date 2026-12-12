(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.
From Principia Require Import Language.Imp.
From Principia Require Import Language.Imp.Pointer.
From Principia Require Import Language.Memory.
From Principia Require Import Types.Base.Bool.
From Principia Require Import Types.Collection.List.
From Principia Require Import Types.Collection.List.Plus.
From Principia Require Import Types.Collection.Map.Avl.
From Principia Require Import Types.Former.Assignment.
From Principia Require Import Types.Number.Integer.
From Principia Require Import Types.Number.Nat0.
From Principia Require Import Types.Typeclass.Add.
From Principia Require Import Types.Typeclass.Comparable.
From Principia Require Import Types.Typeclass.Not.
From Principia Require Import Types.Typeclass.Ordered.

#[local]
Open Scope principia_imp_pointer_scope.

Module Imp. (* Imp *)

Module Pointer. (* Imp.Pointer *)

Module Assertion. (* Imp.Pointer.Assertion *)

(* The heap holds exactly the linked list of [vs] that starts at the address
 * [e]: a node is the cell of its value and the cell after it, which holds the
 * address of the next node, and the address 0 ends the list.
 *)
(* Imp.Pointer.Assertion.LinkedList *)
(* [\List[\Integer] -> Imp.Arithmetic -> Imp.Pointer.Assertion] *)
Fixpoint LinkedList (vs : \List[\Integer]) (e : Imp.Arithmetic) : Imp.Pointer.Assertion :=
  match vs with
  | List.Nil        =>
      \fun (s : Imp.State) (h : Memory.Heap) .
        Imp.Arithmetic.evaluate e s = 0%z \Conjunction Imp.Pointer.Assertion.Empty s h
  | List.Cons v vs' =>
      \fun (s : Imp.State) (h : Memory.Heap) .
        \neg (Imp.Arithmetic.evaluate e s = 0%z)
        \Conjunction \forsome (j : \Integer),
                      (e |-> [Imp.Arithmetic.Number v]%list_plus
                        ** (Imp.Arithmetic.Addition e (Imp.Arithmetic.Number 1%z)
                              |-> [Imp.Arithmetic.Number j]%list_plus
                            ** LinkedList vs' (Imp.Arithmetic.Number j)))
                        s h
  end.

Module Law. (* Imp.Pointer.Assertion.Law *)

Module linkage. (* Imp.Pointer.Assertion.Law.linkage *)

(* Imp.Pointer.Assertion.Law.linkage.termination *)
Theorem termination
  : \forall (vs : \List[\Integer]) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
      Imp.Arithmetic.evaluate e s = 0%z
      -> Imp.Pointer.Assertion.LinkedList vs e s h
      -> vs = []%list \Conjunction Imp.Pointer.Assertion.Empty s h.
Proof.
  intros vs e s h z l.
  match &vs with | Nil | Cons v vs' end;
    unfold Imp.Pointer.Assertion.LinkedList in &l.
  - match &l with | z' m end.
    ipso ((Identity.reflexivity _) \conj &m).
  - match &l with | n _ end.
    ex (&n &z) quodlibet.
Qed.

(* Imp.Pointer.Assertion.Law.linkage.continuation *)
Theorem continuation
  : \forall (vs : \List[\Integer]) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap),
      \neg (Imp.Arithmetic.evaluate e s = 0%z)
      -> Imp.Pointer.Assertion.LinkedList vs e s h
      -> \forsome (v : \Integer), \forsome (vs' : \List[\Integer]), \forsome (j : \Integer),
          vs = (v :: vs')%list
          \Conjunction (e |-> [Imp.Arithmetic.Number v]%list_plus
                        ** (Imp.Arithmetic.Addition e (Imp.Arithmetic.Number 1%z)
                              |-> [Imp.Arithmetic.Number j]%list_plus
                            ** Imp.Pointer.Assertion.LinkedList vs' (Imp.Arithmetic.Number j)))
                        s h.
Proof.
  intros vs e s h n l.
  match &vs with | Nil | Cons v vs' end;
    unfold Imp.Pointer.Assertion.LinkedList in &l.
  - match &l with | z _ end.
    ex (&n &z) quodlibet.
  - match &l with | _ k end.
    match &k with | j b end.
    exists &v.
    exists &vs'.
    exists &j.
    ipso ((Identity.reflexivity _) \conj &b).
Qed.

(* Imp.Pointer.Assertion.Law.linkage.invariance *)
Theorem invariance
  : \forall (vs : \List[\Integer]) (e : Imp.Arithmetic) (s : Imp.State) (t : Imp.State)
      (h : Memory.Heap),
      Imp.Pointer.Assertion.LinkedList vs e s h
      -> Imp.Pointer.Assertion.LinkedList vs
          (Imp.Arithmetic.Number (Imp.Arithmetic.evaluate e s)) t h.
Proof.
  intros vs.
  match &vs with | Nil | Cons v (vs' by IH) end per List.induction;
    intros e s t h l;
    unfold Imp.Pointer.Assertion.LinkedList in &l |- *.
  - ipso &l.
  - match &l with | n k end.
    match &k with | j b end.
    apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to &b |- *.
    apply \beta-reduction to &b |- *.
    match &b with | h1 b1 end.
    match &b1 with | h2 b2 end.
    match &b2 with | d b3 end.
    match &b3 with | f b4 end.
    match &b4 with | a c end.
    match &c with | h3 c1 end.
    match &c1 with | h4 c2 end.
    match &c2 with | d' c3 end.
    match &c3 with | f' c4 end.
    match &c4 with | a' r end.
    let proof r' := &IH (Imp.Arithmetic.Number &j) &s &t &h4 &r.
    divide et impera.
    + ipso &n.
    + exists &j.
      exists &h1.
      exists &h2.
      divide et impera; try? [ipso &d].
      divide et impera; try? [ipso &f].
      divide et impera; try? [ipso &a].
      exists &h3.
      exists &h4.
      let proof facto := &d' \conj (&f' \conj (&a' \conj &r')).
      ipso facto.
Qed.

(* Imp.Pointer.Assertion.Law.linkage.congruence *)
Theorem congruence
  : \forall (vs : \List[\Integer]) (e : Imp.Arithmetic) (s : Imp.State) (h : Memory.Heap)
      (h' : Memory.Heap),
      Map.Avl.Equivalent h h'
      -> Imp.Pointer.Assertion.LinkedList vs e s h
      -> Imp.Pointer.Assertion.LinkedList vs e s h'.
Proof.
  intros vs e s h h' q l.
  let proof q' := Map.Avl.Law.equivalence.symmetry &h &h' &q.
  match &vs with | Nil | Cons v vs' end;
    unfold Imp.Pointer.Assertion.LinkedList in &l |- *.
  - match &l with | z m end.
    apply \delta-reduction Imp.Pointer.Assertion.Empty to &m |- *.
    apply \beta-reduction to &m |- *.
    let proof facto := &z \conj (Map.Avl.Law.equivalence.transitivity _ _ _ &q' &m).
    ipso facto.
  - match &l with | n k end.
    match &k with | j b end.
    apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to &b |- *.
    apply \beta-reduction to &b |- *.
    match &b with | h1 b1 end.
    match &b1 with | h2 b2 end.
    match &b2 with | d b3 end.
    match &b3 with | f b4 end.
    let proof f' := Map.Avl.Law.equivalence.transitivity _ _ _ &q' &f.
    divide et impera.
    + ipso &n.
    + exists &j.
      exists &h1.
      exists &h2.
      let proof facto := &d \conj (&f' \conj &b4).
      ipso facto.
Qed.

(* Imp.Pointer.Assertion.Law.linkage.transfer *)
Theorem transfer
  : \forall (vs : \List[\Integer]) (e : Imp.Arithmetic) (e' : Imp.Arithmetic) (s : Imp.State)
      (t : Imp.State) (h : Memory.Heap),
      Imp.Arithmetic.evaluate e s = Imp.Arithmetic.evaluate e' t
      -> Imp.Pointer.Assertion.LinkedList vs e s h
      -> Imp.Pointer.Assertion.LinkedList vs e' t h.
Proof.
  intros vs.
  match &vs with | Nil | Cons v (vs' by IH) end per List.induction;
    intros e e' s t h q l;
    unfold Imp.Pointer.Assertion.LinkedList in &l |- *.
  - match &l with | z m end.
    leibniz (symm &q) in |- *.
    conj &z, &m.
  - match &l with | n k end.
    match &k with | j b end.
    apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to &b |- *.
    apply \beta-reduction to &b |- *.
    match &b with | h1 b1 end.
    match &b1 with | h2 b2 end.
    match &b2 with | d b3 end.
    match &b3 with | f b4 end.
    match &b4 with | a c end.
    match &c with | h3 c1 end.
    match &c1 with | h4 c2 end.
    match &c2 with | d' c3 end.
    match &c3 with | f' c4 end.
    match &c4 with | a' r end.
    let proof r' := &IH (Imp.Arithmetic.Number &j) (Imp.Arithmetic.Number &j) &s &t &h4
        (Identity.reflexivity &j) &r.
    apply \delta-reduction Imp.Pointer.Assertion.PointsTo to &a, &a' |- *.
    apply \beta-reduction to &a, &a' |- *.
    let proof q1
      : Imp.Arithmetic.evaluate (Imp.Arithmetic.Addition &e (Imp.Arithmetic.Number 1%z)) &s
        = Imp.Arithmetic.evaluate (Imp.Arithmetic.Addition &e' (Imp.Arithmetic.Number 1%z)) &t
      := congru (\fun (x : \Integer) . (x \add 1)%z), &q.
    leibniz
      <- &q1,
      <- &q
      in |- *.
    divide et impera.
    + ipso &n.
    + exists &j.
      exists &h1.
      exists &h2.
      divide et impera; try? [ipso &d].
      divide et impera; try? [ipso &f].
      divide et impera; try? [ipso &a].
      exists &h3.
      exists &h4.
      let proof facto := &d' \conj (&f' \conj (&a' \conj &r')).
      ipso facto.
Qed.

End linkage. (* Imp.Pointer.Assertion.Law.linkage *)

End Law. (* Imp.Pointer.Assertion.Law *)

End Assertion. (* Imp.Pointer.Assertion *)

(* Reverses in place the linked list that starts at the location [i]: [j] holds
 * the part reversed so far and [k] the next node.
 *)
(* Imp.Pointer.reverse *)
(* [\Nat0 -> \Nat0 -> \Nat0 -> Imp.Pointer] *)
Definition reverse := \fun (i : \Nat0) (j : \Nat0) (k : \Nat0) .
  Imp.Pointer.Sequence
    (Imp.Pointer.Assignment j (Imp.Arithmetic.Number 0%z))
    (Imp.Pointer.While
      (Imp.Boolean.Negation
        (Imp.Boolean.Equal (Imp.Arithmetic.Location i) (Imp.Arithmetic.Number 0%z)))
      (Imp.Pointer.Sequence
        (Imp.Pointer.Lookup k
          (Imp.Arithmetic.Addition (Imp.Arithmetic.Location i) (Imp.Arithmetic.Number 1%z)))
        (Imp.Pointer.Sequence
          (Imp.Pointer.Mutation
            (Imp.Arithmetic.Addition (Imp.Arithmetic.Location i) (Imp.Arithmetic.Number 1%z))
            (Imp.Arithmetic.Location j))
          (Imp.Pointer.Sequence
            (Imp.Pointer.Assignment j (Imp.Arithmetic.Location i))
            (Imp.Pointer.Assignment i (Imp.Arithmetic.Location k)))))).

Module Separation. (* Imp.Pointer.Separation *)

Module reversal. (* Imp.Pointer.Separation.reversal *)

(* The invariant of the loop of [reverse]: the list at [i], not yet reversed, and
 * the list at [j], reversed so far, together give the reverse of [vs].
 *)
(* Imp.Pointer.Separation.reversal.invariant *)
(* [\Nat0 -> \Nat0 -> \List[\Integer] -> Imp.State -> Memory.Heap -> \Prop] *)
#[local]
Definition invariant
  := \fun (i : \Nat0) (j : \Nat0) (vs : \List[\Integer]) (s : Imp.State) (h : Memory.Heap) .
    \forsome (us : \List[\Integer]), \forsome (ws : \List[\Integer]),
      List.reverse vs = (List.reverse us ++ ws)%list
      \Conjunction (Imp.Pointer.Assertion.LinkedList us (Imp.Arithmetic.Location i)
                    ** Imp.Pointer.Assertion.LinkedList ws (Imp.Arithmetic.Location j)) s h.

End reversal. (* Imp.Pointer.Separation.reversal *)

Module Law. (* Imp.Pointer.Separation.Law *)

Module reversal. (* Imp.Pointer.Separation.Law.reversal *)

(* Two parts of a separating conjunction trade places past a third. *)
(* Imp.Pointer.Separation.Law.reversal.exchange *)
#[local]
Lemma exchange
  : \forall (p : Imp.Pointer.Assertion) (q : Imp.Pointer.Assertion) (r : Imp.Pointer.Assertion)
      (s : Imp.State) (h : Memory.Heap),
      (p ** (q ** r)) s h -> (q ** (p ** r)) s h.
Proof.
  intros p q r s h g.
  let proof a := Imp.Pointer.Assertion.Law.conjunction.separating.associativity &p &q &r &s &h.
  let proof b := Imp.Pointer.Assertion.Law.conjunction.separating.associativity &q &p &r &s &h.
  modus aequans &a, &g |- g'.
  let proof g''
    := Imp.Pointer.Assertion.Law.conjunction.separating.monotonicity _ _ _ _ _
        (Imp.Pointer.Assertion.Law.conjunction.separating.commutativity &p &q &s) &g'.
  ipso (modus aequans &b, &g'').
Qed.

(* The right part of a separating conjunction may be weakened, as the left one. *)
(* Imp.Pointer.Separation.Law.reversal.right_monotonicity *)
#[local]
Lemma right_monotonicity
  : \forall (p : Imp.Pointer.Assertion) (q : Imp.Pointer.Assertion) (q' : Imp.Pointer.Assertion)
      (s : Imp.State) (h : Memory.Heap),
      (\forall (k : Memory.Heap), q s k -> q' s k) -> (p ** q) s h -> (p ** q') s h.
Proof.
  intros p q q' s h f g.
  let proof g1 := Imp.Pointer.Assertion.Law.conjunction.separating.commutativity &p &q &s &h &g.
  let proof g2
    := Imp.Pointer.Assertion.Law.conjunction.separating.monotonicity &q &q' &p &s &h &f &g1.
  ipso (Imp.Pointer.Assertion.Law.conjunction.separating.commutativity &q' &p &s &h &g2).
Qed.

(* A separating conjunction moves to another state and to other parts when each of
 * its parts does.
 *)
(* Imp.Pointer.Separation.Law.reversal.transformation *)
#[local]
Lemma transformation
  : \forall (p : Imp.Pointer.Assertion) (q : Imp.Pointer.Assertion) (p' : Imp.Pointer.Assertion)
      (q' : Imp.Pointer.Assertion) (s : Imp.State) (t : Imp.State) (h : Memory.Heap),
      (\forall (k : Memory.Heap), p s k -> p' t k) -> (\forall (k : Memory.Heap), q s k -> q' t k)
      -> (p ** q) s h -> (p' ** q') t h.
Proof.
  intros p q p' q' s t h f f' g.
  apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to &g |- *.
  apply \beta-reduction to &g |- *.
  match &g with | h1 g1 end.
  match &g1 with | h2 g2 end.
  match &g2 with | d g3 end.
  match &g3 with | e g4 end.
  match &g4 with | a b end.
  exists &h1.
  exists &h2.
  let proof facto := &d \conj (&e \conj ((&f &h1 &a) \conj (&f' &h2 &b))).
  ipso facto.
Qed.

(* Before the loop, the list at [i] is the part not yet reversed and an empty list
 * at [j] the part reversed.
 *)
(* Imp.Pointer.Separation.Law.reversal.entry *)
#[local]
Lemma entry
  : \forall (i : \Nat0) (j : \Nat0) (vs : \List[\Integer]),
      \neg (i = j)
      -> \forall (s : Imp.State) (h : Memory.Heap),
        Imp.Pointer.Assertion.LinkedList vs (Imp.Arithmetic.Location i) s h
      -> Imp.Pointer.Separation.reversal.invariant i j vs
          (Assignment.McCarthy.store s (j \assignment 0%z)) h.
Proof.
  intros i j vs ij s h l.
  apply \delta-reduction Imp.Pointer.Separation.reversal.invariant to |- *.
  apply \beta-reduction to |- *.
  exists &vs.
  exists []%list.
  divide et impera.
  - ipso (symm (List.Law.concatenation.right.identity (List.reverse &vs))).
  - apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to |- *.
    apply \beta-reduction to |- *.
    exists &h.
    exists Memory.Heap.empty.
    lemma d : Memory.Heap.Disjoint &h Memory.Heap.empty.
    {
      apply \delta-reduction Memory.Heap.Disjoint to |- *.
      apply \beta-reduction to |- *.
      intro a.
      ipso (_ \disj (Identity.reflexivity _)).
    }
    let proof e
      := Map.Avl.Law.equivalence.symmetry _ _
          (Map.Avl.Law.equivalence.transitivity _ _ _
            (Memory.Heap.Law.union.commutativity &h Memory.Heap.empty &d)
            (Memory.Heap.Law.union.left.identity Memory.Heap.empty &h
              (Map.Avl.Law.equivalence.reflexivity _))).
    let proof si
      : Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &i) &s
        = Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &i)
            (Assignment.McCarthy.store &s (&j \assignment 0%z))
      := symm (Assignment.McCarthy.Law.preservation &s &j 0%z &i &ij).
    let proof l'
      := Imp.Pointer.Assertion.Law.linkage.transfer &vs _ _ &s _ &h &si &l.
    let proof sj
      : Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &j)
          (Assignment.McCarthy.store &s (&j \assignment 0%z))
        = 0%z
      := Assignment.McCarthy.Law.inverse &s &j 0%z.
    let proof facto
      := &d \conj
          (&e \conj
            (&l' \conj
              (&sj \conj (Map.Avl.Law.equivalence.reflexivity Memory.Heap.empty)))).
    ipso facto.
Qed.

(* When the loop stops, the list at [j] is the reverse of [vs]. *)
(* Imp.Pointer.Separation.Law.reversal.exit *)
#[local]
Lemma exit
  : \forall (i : \Nat0) (j : \Nat0) (vs : \List[\Integer]) (s : Imp.State) (h : Memory.Heap),
      Imp.Pointer.Separation.reversal.invariant i j vs s h
      \Conjunction Imp.Boolean.evaluate
                    (Imp.Boolean.Negation
                      (Imp.Boolean.Equal (Imp.Arithmetic.Location i) (Imp.Arithmetic.Number 0%z)))
                    s
                    = false
      -> Imp.Pointer.Assertion.LinkedList (List.reverse vs) (Imp.Arithmetic.Location j) s h.
Proof.
  intros i j vs s h g.
  match &g with | v b end.
  apply \delta-reduction Imp.Pointer.Separation.reversal.invariant to &v.
  apply \beta-reduction to &v.
  match &v with | us v1 end.
  match &v1 with | ws v2 end.
  match &v2 with | r x end.
  lemma z : Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &i) &s = 0%z.
  {
    lemma b'
      : \not ((Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &i) &s) == 0%z)
        = false.
    {
      ipso &b.
    }
    match ((Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &i) &s) == 0%z)
      with | | end |- c.
    - ipso (modus aequans (Setoid.Decidable.reflection _ _), &c).
    - ex &b' quodlibet.
  }
  apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to &x.
  apply \beta-reduction to &x.
  match &x with | h1 x1 end.
  match &x1 with | h2 x2 end.
  match &x2 with | d x3 end.
  match &x3 with | e x4 end.
  match &x4 with | a c end.
  let proof t := Imp.Pointer.Assertion.Law.linkage.termination &us _ &s &h1 &z &a.
  match &t with | u m end.
  leibniz &u in &r.
  let proof q
    := Map.Avl.Law.equivalence.symmetry _ _
        (Map.Avl.Law.equivalence.transitivity _ _ _
          &e (Memory.Heap.Law.union.left.identity &h1 &h2 &m)).
  leibniz &r in |- *.
  ipso (Imp.Pointer.Assertion.Law.linkage.congruence &ws _ &s &h2 &h &q &c).
Qed.

(* While the loop runs, the list at [i] has a first node, at the address [p]. *)
(* Imp.Pointer.Separation.Law.reversal.opening *)
#[local]
Lemma opening
  : \forall (i : \Nat0) (j : \Nat0) (vs : \List[\Integer]) (s : Imp.State) (h : Memory.Heap),
      Imp.Pointer.Separation.reversal.invariant i j vs s h
      \Conjunction Imp.Boolean.evaluate
                    (Imp.Boolean.Negation
                      (Imp.Boolean.Equal (Imp.Arithmetic.Location i) (Imp.Arithmetic.Number 0%z)))
                    s
                    = true
      -> \forsome (a : \Integer), \forsome (us : \List[\Integer]), \forsome (ws : \List[\Integer]),
          \forsome (n : \Integer), \forsome (p : \Integer), \forsome (w : \Integer),
          \forsome (f : List.reverse vs = (List.reverse (a :: us) ++ ws)%list),
          \forsome (z : \neg (p = 0%z)),
            s i = p \Conjunction s j = w
            \Conjunction (Imp.Arithmetic.Number p |-> [Imp.Arithmetic.Number a]%list_plus
                          ** (Imp.Arithmetic.Number (p \add 1)%z
                              |-> [Imp.Arithmetic.Number n]%list_plus
                              ** (Imp.Pointer.Assertion.LinkedList us (Imp.Arithmetic.Number n)
                                  ** Imp.Pointer.Assertion.LinkedList ws
                                    (Imp.Arithmetic.Number w))))
                          s h.
Proof.
  intros i j vs s h g.
  match &g with | v b end.
  apply \delta-reduction Imp.Pointer.Separation.reversal.invariant to &v.
  apply \beta-reduction to &v.
  match &v with | us v1 end.
  match &v1 with | ws v2 end.
  match &v2 with | r x end.
  lemma nz : \neg (Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &i) &s = 0%z).
  {
    lemma b'
      : \not ((Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &i) &s) == 0%z)
        = true.
    {
      ipso &b.
    }
    match ((Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &i) &s) == 0%z)
      with | | end |- c.
    - ex &b' quodlibet.
    - ipso (modus aequans (Setoid.Decidable.Law.equality.refutation _ _), &c).
  }
  apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to &x.
  apply \beta-reduction to &x.
  match &x with | h1 x1 end.
  match &x1 with | h2 x2 end.
  match &x2 with | d x3 end.
  match &x3 with | e x4 end.
  match &x4 with | l1 l2 end.
  let proof k := Imp.Pointer.Assertion.Law.linkage.continuation &us _ &s &h1 &nz &l1.
  match &k with | a k1 end.
  match &k1 with | us' k2 end.
  match &k2 with | n k3 end.
  match &k3 with | u y end.
  leibniz &u in &r.
  let proof l2' := Imp.Pointer.Assertion.Law.linkage.invariance &ws _ &s &s &h2 &l2.
  lemma big
    : ((Imp.Arithmetic.Number (&s &i) |-> [Imp.Arithmetic.Number &a]%list_plus
        ** (Imp.Arithmetic.Number (&s &i \add 1)%z |-> [Imp.Arithmetic.Number &n]%list_plus
            ** Imp.Pointer.Assertion.LinkedList &us' (Imp.Arithmetic.Number &n)))
      ** Imp.Pointer.Assertion.LinkedList &ws (Imp.Arithmetic.Number (&s &j)))
      &s &h.
  {
    apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to |- *.
    apply \beta-reduction to |- *.
    exists &h1.
    exists &h2.
    let proof facto := &d \conj (&e \conj (&y \conj &l2')).
    ipso facto.
  }
  modus aequans (Imp.Pointer.Assertion.Law.conjunction.separating.associativity _ _ _ _ _), &big
    |- big1.
  let proof big2
    := reversal.right_monotonicity _ _ _ &s &h
        (\fun (k' : Memory.Heap) .
          Biconditional.Law.forward.elimination
            (Imp.Pointer.Assertion.Law.conjunction.separating.associativity _ _ _ &s k'))
        &big1.
  exists &a.
  exists &us'.
  exists &ws.
  exists &n.
  exists (&s &i).
  exists (&s &j).
  exists &r.
  exists &nz.
  let proof facto
    := (Identity.reflexivity (&s &i)) \conj ((Identity.reflexivity (&s &j)) \conj &big2).
  ipso facto.
Qed.

(* One turn of the loop moves the first node of the list at [i] to the front of the
 * list at [j].
 *)
(* Imp.Pointer.Separation.Law.reversal.step *)
#[local]
Lemma step
  : \forall (i : \Nat0) (j : \Nat0) (k : \Nat0) (vs : \List[\Integer]) (a : \Integer)
      (us : \List[\Integer]) (ws : \List[\Integer]) (n : \Integer) (p : \Integer) (w : \Integer),
      \neg (i = j) -> \neg (j = k) -> \neg (i = k)
      -> List.reverse vs = (List.reverse (a :: us) ++ ws)%list -> \neg (p = 0%z)
      -> Imp.Pointer.Separation.Derivable
          (\fun (s : Imp.State) (h : Memory.Heap) .
            s i = p \Conjunction s j = w
            \Conjunction (Imp.Arithmetic.Number p |-> [Imp.Arithmetic.Number a]%list_plus
                          ** (Imp.Arithmetic.Number (p \add 1)%z
                              |-> [Imp.Arithmetic.Number n]%list_plus
                              ** (Imp.Pointer.Assertion.LinkedList us (Imp.Arithmetic.Number n)
                                  ** Imp.Pointer.Assertion.LinkedList ws
                                    (Imp.Arithmetic.Number w))))
                          s h)
          (Imp.Pointer.Sequence
            (Imp.Pointer.Lookup k
              (Imp.Arithmetic.Addition (Imp.Arithmetic.Location i) (Imp.Arithmetic.Number 1%z)))
            (Imp.Pointer.Sequence
              (Imp.Pointer.Mutation
                (Imp.Arithmetic.Addition (Imp.Arithmetic.Location i) (Imp.Arithmetic.Number 1%z))
                (Imp.Arithmetic.Location j))
              (Imp.Pointer.Sequence
                (Imp.Pointer.Assignment j (Imp.Arithmetic.Location i))
                (Imp.Pointer.Assignment i (Imp.Arithmetic.Location k)))))
          (Imp.Pointer.Separation.reversal.invariant i j vs).
Proof.
  intros i j k vs a us ws n p w ij jk ik f z.
  let e1 : Imp.Arithmetic
    := Imp.Arithmetic.Addition (Imp.Arithmetic.Location &i) (Imp.Arithmetic.Number 1%z).
  let pa : Imp.Pointer.Assertion
    := (Imp.Arithmetic.Number &p |-> [Imp.Arithmetic.Number &a]%list_plus).
  let pn : Imp.Pointer.Assertion
    := (Imp.Arithmetic.Number (&p \add 1)%z |-> [Imp.Arithmetic.Number &n]%list_plus).
  let pw : Imp.Pointer.Assertion
    := (Imp.Arithmetic.Number (&p \add 1)%z |-> [Imp.Arithmetic.Number &w]%list_plus).
  let lu : Imp.Pointer.Assertion
    := Imp.Pointer.Assertion.LinkedList &us (Imp.Arithmetic.Number &n).
  let lw : Imp.Pointer.Assertion
    := Imp.Pointer.Assertion.LinkedList &ws (Imp.Arithmetic.Number &w).
  lemma fu : \forall (s : Imp.State) (t : Imp.State) (m : Memory.Heap), &lu s m -> &lu t m.
  {
    intros s t m y.
    let proof facto
      := Imp.Pointer.Assertion.Law.linkage.transfer &us
          (Imp.Arithmetic.Number &n) (Imp.Arithmetic.Number &n) &s &t &m
          (Identity.reflexivity &n) &y.
    ipso facto.
  }
  lemma fw : \forall (s : Imp.State) (t : Imp.State) (m : Memory.Heap), &lw s m -> &lw t m.
  {
    intros s t m y.
    let proof facto
      := Imp.Pointer.Assertion.Law.linkage.transfer &ws
          (Imp.Arithmetic.Number &w) (Imp.Arithmetic.Number &w) &s &t &m
          (Identity.reflexivity &w) &y.
    ipso facto.
  }
  lemma fixed
    : \forall (s : Imp.State) (t : Imp.State) (m : Memory.Heap),
        (&pa ** (&lu ** &lw)) s m -> (&pa ** (&lu ** &lw)) t m.
  {
    intros s t m x.
    lemma fa : \forall (m' : Memory.Heap), &pa &s m' -> &pa &t m'.
    {
      ut supra.
    }
    lemma fuw : \forall (m' : Memory.Heap), (&lu ** &lw) &s m' -> (&lu ** &lw) &t m'.
    {
      intros m' y.
      ipso (reversal.transformation _ _ _ _ &s &t &m' (&fu &s &t) (&fw &s &t) &y).
    }
    ipso (reversal.transformation _ _ _ _ &s &t &m &fa &fuw &x).
  }
  lemma d1
    : Imp.Pointer.Separation.Derivable
        (\fun (s : Imp.State) (h : Memory.Heap) .
          s &i = &p \Conjunction s &j = &w \Conjunction (&pa ** (&pn ** (&lu ** &lw))) s h)
        (Imp.Pointer.Lookup &k &e1)
        (\fun (s : Imp.State) (h : Memory.Heap) .
          s &i = &p
            \Conjunction s &j = &w
            \Conjunction s &k = &n
            \Conjunction (&pn ** (&pa ** (&lu ** &lw))) s h).
  {
    let r : Imp.Pointer.Assertion
      := \fun (s : Imp.State) (h : Memory.Heap) .
          s &i = &p \Conjunction s &j = &w \Conjunction (&pa ** (&lu ** &lw)) s h.
    lemma independent : Imp.Pointer.Assertion.Independent &r (Imp.Pointer.Lookup &k &e1).
    {
      intros s t m g x.
      match &x with | si x1 end.
      match &x1 with | sj x2 end.
      let proof facto
        := (trans (symm (&g &i &ik)), &si) \conj
            ((trans (symm (&g &j &jk)), &sj) \conj (&fixed &s &t &m &x2)).
      ipso facto.
    }
    lemma pre
      : \forall (s : Imp.State) (h : Memory.Heap),
          s &i = &p \Conjunction s &j = &w \Conjunction (&pa ** (&pn ** (&lu ** &lw))) s h
          -> ((\fun (s' : Imp.State) (h' : Memory.Heap) .
                Imp.Arithmetic.evaluate &e1 s' = (&p \add 1)%z
                \Conjunction (Imp.Arithmetic.Number (&p \add 1)%z
                              |-> [Imp.Arithmetic.Number &n]%list_plus)
                              s' h')
              ** &r) s h.
    {
      intros s h g.
      match &g with | si g1 end.
      match &g1 with | sj x end.
      let proof q
        : Imp.Arithmetic.evaluate &e1 &s = (&p \add 1)%z
        := congru (\fun (y : \Integer) . (y \add 1)%z), &si.
      let proof x1 := reversal.exchange _ _ _ &s &h &x.
      apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to &x1 |- *.
      apply \beta-reduction to &x1 |- *.
      match &x1 with | h1 x2 end.
      match &x2 with | h2 x3 end.
      match &x3 with | d x4 end.
      match &x4 with | e x5 end.
      match &x5 with | b c end.
      exists &h1.
      exists &h2.
      let proof facto
        := &d \conj (&e \conj ((&q \conj &b) \conj (&si \conj (&sj \conj &c)))).
      ipso facto.
    }
    lemma post
      : \forall (s : Imp.State) (h : Memory.Heap),
          ((\fun (s' : Imp.State) (h' : Memory.Heap) .
              s' &k = &n
              \Conjunction (Imp.Arithmetic.Number (&p \add 1)%z
                            |-> [Imp.Arithmetic.Number &n]%list_plus)
                            s' h')
            ** &r) s h
          -> s &i = &p
            \Conjunction s &j = &w
            \Conjunction s &k = &n
            \Conjunction (&pn ** (&pa ** (&lu ** &lw))) s h.
    {
      intros s h g.
      apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to &g.
      apply \beta-reduction to &g.
      match &g with | h1 g1 end.
      match &g1 with | h2 g2 end.
      match &g2 with | d g3 end.
      match &g3 with | e g4 end.
      match &g4 with | x y end.
      match &x with | sk b end.
      match &y with | si y1 end.
      match &y1 with | sj c end.
      lemma heap : (&pn ** (&pa ** (&lu ** &lw))) &s &h.
      {
        apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to |- *.
        apply \beta-reduction to |- *.
        exists &h1.
        exists &h2.
        let proof facto := &d \conj (&e \conj (&b \conj &c)).
        ipso facto.
      }
      let proof facto := &si \conj (&sj \conj (&sk \conj &heap)).
      ipso facto.
    }
    let proof facto
      := Imp.Pointer.Separation.Derivable.consequence _ _ _ _ _ &pre
          (Imp.Pointer.Separation.Derivable.frame _ _ &r _
            (Imp.Pointer.Separation.Derivable.lookup &k &e1 (&p \add 1)%z &n) &independent)
          &post.
    ipso facto.
  }
  lemma d2
    : Imp.Pointer.Separation.Derivable
        (\fun (s : Imp.State) (h : Memory.Heap) .
          s &i = &p
            \Conjunction s &j = &w
            \Conjunction s &k = &n
            \Conjunction (&pn ** (&pa ** (&lu ** &lw))) s h)
        (Imp.Pointer.Mutation &e1 (Imp.Arithmetic.Location &j))
        (\fun (s : Imp.State) (h : Memory.Heap) .
          s &i = &p
            \Conjunction s &j = &w
            \Conjunction s &k = &n
            \Conjunction (&pw ** (&pa ** (&lu ** &lw))) s h).
  {
    let r : Imp.Pointer.Assertion
      := \fun (s : Imp.State) (h : Memory.Heap) .
          s &i = &p
            \Conjunction s &j = &w
            \Conjunction s &k = &n
            \Conjunction (&pa ** (&lu ** &lw)) s h.
    lemma independent
      : Imp.Pointer.Assertion.Independent &r
          (Imp.Pointer.Mutation &e1 (Imp.Arithmetic.Location &j)).
    {
      intros s t m g x.
      match &x with | si x1 end.
      match &x1 with | sj x2 end.
      match &x2 with | sk x3 end.
      let proof none
        : \neg \Falsum
        := \fun (q : \Falsum) . q.
      let proof facto
        := (trans (symm (&g &i &none)), &si) \conj
            ((trans (symm (&g &j &none)), &sj) \conj
              ((trans (symm (&g &k &none)), &sk) \conj (&fixed &s &t &m &x3))).
      ipso facto.
    }
    lemma pre
      : \forall (s : Imp.State) (h : Memory.Heap),
          s &i = &p
          \Conjunction s &j = &w
          \Conjunction s &k = &n
          \Conjunction (&pn ** (&pa ** (&lu ** &lw))) s h
          -> ((\fun (s' : Imp.State) (h' : Memory.Heap) .
                \forsome (v : \Integer), (&e1 |-> [Imp.Arithmetic.Number v]%list_plus) s' h')
              ** &r) s h.
    {
      intros s h g.
      match &g with | si g1 end.
      match &g1 with | sj g2 end.
      match &g2 with | sk x end.
      let proof q
        : Imp.Arithmetic.evaluate &e1 &s = (&p \add 1)%z
        := congru (\fun (y : \Integer) . (y \add 1)%z), &si.
      apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to &x |- *.
      apply \beta-reduction to &x |- *.
      match &x with | h1 x1 end.
      match &x1 with | h2 x2 end.
      match &x2 with | d x3 end.
      match &x3 with | e x4 end.
      match &x4 with | b c end.
      lemma b'
        : \forsome (v : \Integer), (&e1 |-> [Imp.Arithmetic.Number v]%list_plus) &s &h1.
      {
        exists &n.
        lemma b''
          : Map.Avl.Equivalent &h1
              (Memory.Heap.block (Imp.Arithmetic.evaluate &e1 &s) [&n]%list_plus).
        {
          leibniz &q in |- *.
          ipso &b.
        }
        ipso &b''.
      }
      exists &h1.
      exists &h2.
      let proof facto
        := &d \conj
            (&e \conj (&b' \conj (&si \conj (&sj \conj (&sk \conj &c))))).
      ipso facto.
    }
    lemma post
      : \forall (s : Imp.State) (h : Memory.Heap),
          ((&e1 |-> [Imp.Arithmetic.Location &j]%list_plus) ** &r) s h
          -> s &i = &p
            \Conjunction s &j = &w
            \Conjunction s &k = &n
            \Conjunction (&pw ** (&pa ** (&lu ** &lw))) s h.
    {
      intros s h g.
      apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to &g.
      apply \beta-reduction to &g.
      match &g with | h1 g1 end.
      match &g1 with | h2 g2 end.
      match &g2 with | d g3 end.
      match &g3 with | e g4 end.
      match &g4 with | x y end.
      match &y with | si y1 end.
      match &y1 with | sj y2 end.
      match &y2 with | sk c end.
      let proof q
        : Imp.Arithmetic.evaluate &e1 &s = (&p \add 1)%z
        := congru (\fun (y : \Integer) . (y \add 1)%z), &si.
      lemma x'
        : Map.Avl.Equivalent &h1
            (Memory.Heap.block (Imp.Arithmetic.evaluate &e1 &s) [&s &j]%list_plus).
      {
        ipso &x.
      }
      leibniz
        -> &q,
        -> &sj
        in &x'.
      lemma heap : (&pw ** (&pa ** (&lu ** &lw))) &s &h.
      {
        apply \delta-reduction Imp.Pointer.Assertion.Conjunction.Separating to |- *.
        apply \beta-reduction to |- *.
        exists &h1.
        exists &h2.
        let proof facto := &d \conj (&e \conj (&x' \conj &c)).
        ipso facto.
      }
      let proof facto := &si \conj (&sj \conj (&sk \conj &heap)).
      ipso facto.
    }
    let proof facto
      := Imp.Pointer.Separation.Derivable.consequence _ _ _ _ _ &pre
          (Imp.Pointer.Separation.Derivable.frame _ _ &r _
            (Imp.Pointer.Separation.Derivable.mutation &e1 (Imp.Arithmetic.Location &j))
            &independent)
          &post.
    ipso facto.
  }
  lemma d34
    : Imp.Pointer.Separation.Derivable
        (\fun (s : Imp.State) (h : Memory.Heap) .
          s &i = &p
            \Conjunction s &j = &w
            \Conjunction s &k = &n
            \Conjunction (&pw ** (&pa ** (&lu ** &lw))) s h)
        (Imp.Pointer.Sequence
          (Imp.Pointer.Assignment &j (Imp.Arithmetic.Location &i))
          (Imp.Pointer.Assignment &i (Imp.Arithmetic.Location &k)))
        (Imp.Pointer.Separation.reversal.invariant &i &j &vs).
  {
    lemma pre
      : \forall (s : Imp.State) (h : Memory.Heap),
          s &i = &p
          \Conjunction s &j = &w
          \Conjunction s &k = &n
          \Conjunction (&pw ** (&pa ** (&lu ** &lw))) s h
          -> Imp.Pointer.Separation.reversal.invariant &i &j &vs
              (Assignment.McCarthy.store
                (Assignment.McCarthy.store s (&j \assignment s &i))
                (&i \assignment Assignment.McCarthy.store s (&j \assignment s &i) &k))
              h.
    {
      intros s h g.
      match &g with | si g1 end.
      match &g1 with | sj g2 end.
      match &g2 with | sk x end.
      let s1 : Imp.State := Assignment.McCarthy.store &s (&j \assignment &s &i).
      let s2 : Imp.State := Assignment.McCarthy.store &s1 (&i \assignment &s1 &k).
      let proof kj
        : \neg (&k = &j)
        := \fun (q : &k = &j) . &jk (symm &q).
      let proof ji
        : \neg (&j = &i)
        := \fun (q : &j = &i) . &ij (symm &q).
      let proof ti
        : Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &i)
            &s2
          = &n
        := trans
            (Assignment.McCarthy.Law.inverse &s1 &i (&s1 &k)),
            (trans (Assignment.McCarthy.Law.preservation &s &j (&s &i) &k &kj), &sk).
      let proof tj
        : Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &j)
            &s2
          = &p
        := trans
            (Assignment.McCarthy.Law.preservation &s1 &i (&s1 &k) &j &ji),
            (trans (Assignment.McCarthy.Law.inverse &s &j (&s &i)), &si).
      apply \delta-reduction Imp.Pointer.Separation.reversal.invariant to |- *.
      apply \beta-reduction to |- *.
      exists &us.
      exists (&a :: &ws)%list.
      divide et impera.
      - let proof facto
          := trans &f,
              (trans
                (congru (\fun (l : \List[\Integer]) . (l ++ &ws)%list),
                  (List.Law.appending.specification (List.reverse &us) &a)),
                (List.Law.concatenation.associativity (List.reverse &us) (&a :: [])%list &ws)).
        ipso facto.
      - let proof x1 := reversal.exchange _ _ _ &s &h &x.
        let proof x2
          := reversal.right_monotonicity _ _ _ &s &h
              (\fun (m : Memory.Heap) . reversal.exchange &pw &lu &lw &s m) &x1.
        let proof x3 := reversal.exchange _ _ _ &s &h &x2.
        lemma fl
          : \forall (m : Memory.Heap),
              &lu &s m
              -> Imp.Pointer.Assertion.LinkedList &us (Imp.Arithmetic.Location &i)
                  &s2
                  m.
        {
          intros m y.
          let proof facto
            := Imp.Pointer.Assertion.Law.linkage.transfer &us
                (Imp.Arithmetic.Number &n) (Imp.Arithmetic.Location &i) &s _ &m (symm &ti) &y.
          ipso facto.
        }
        lemma fr
          : \forall (m : Memory.Heap),
              (&pa ** (&pw ** &lw)) &s m
              -> Imp.Pointer.Assertion.LinkedList (&a :: &ws)%list (Imp.Arithmetic.Location &j)
                  &s2
                  m.
        {
          intros m y.
          let e2 : Imp.Arithmetic
            := Imp.Arithmetic.Addition (Imp.Arithmetic.Location &j) (Imp.Arithmetic.Number 1%z).
          unfold Imp.Pointer.Assertion.LinkedList in |- *.
          divide et impera.
          - leibniz &tj in |- *.
            ipso &z.
          - exists &w.
            let proof q1
              : Imp.Arithmetic.evaluate
                  &e2
                  &s2
                = (&p \add 1)%z
              := congru (\fun (y : \Integer) . (y \add 1)%z), &tj.
            lemma fa
              : \forall (m' : Memory.Heap),
                  &pa &s m'
                  -> (Imp.Arithmetic.Location &j |-> [Imp.Arithmetic.Number &a]%list_plus)
                      &s2
                      m'.
            {
              intros m' y'.
              lemma y''
                : Map.Avl.Equivalent &m'
                    (Memory.Heap.block
                      (Imp.Arithmetic.evaluate (Imp.Arithmetic.Location &j)
                        &s2)
                      [&a]%list_plus).
              {
                leibniz &tj in |- *.
                ipso &y'.
              }
              ipso &y''.
            }
            lemma fp
              : \forall (m' : Memory.Heap),
                  &pw &s m'
                  -> (&e2
                      |-> [Imp.Arithmetic.Number &w]%list_plus)
                      &s2
                      m'.
            {
              intros m' y'.
              lemma y''
                : Map.Avl.Equivalent &m'
                    (Memory.Heap.block
                      (Imp.Arithmetic.evaluate
                        &e2
                        &s2)
                      [&w]%list_plus).
              {
                leibniz &q1 in |- *.
                ipso &y'.
              }
              ipso &y''.
            }
            let proof facto
              := reversal.transformation _ _ _ _ &s _ &m &fa
                  (\fun (m' : Memory.Heap) .
                    reversal.transformation _ _ _ _ &s _ m' &fp (&fw &s _))
                  &y.
            ipso facto.
        }
        let proof facto := reversal.transformation _ _ _ _ &s _ &h &fl &fr &x3.
        ipso facto.
    }
    let proof facto
      := Imp.Pointer.Separation.Derivable.consequence _ _ _ _ _ &pre
          (Imp.Pointer.Separation.Derivable.composition _ _ _ _ _
            (Imp.Pointer.Separation.Derivable.assignment _ &j (Imp.Arithmetic.Location &i))
            (Imp.Pointer.Separation.Derivable.assignment _ &i (Imp.Arithmetic.Location &k)))
          (\fun (s : Imp.State) (h : Memory.Heap)
              (g : Imp.Pointer.Separation.reversal.invariant &i &j &vs s h) .
            g).
    ipso facto.
  }
  let proof facto
    := Imp.Pointer.Separation.Derivable.composition _ _ _ _ _ &d1
        (Imp.Pointer.Separation.Derivable.composition _ _ _ _ _ &d2 &d34).
  ipso facto.
Qed.

(* Imp.Pointer.Separation.Law.reversal.derivability *)
Theorem derivability
  : \forall (i : \Nat0) (j : \Nat0) (k : \Nat0) (vs : \List[\Integer]),
      \neg (i = j) -> \neg (j = k) -> \neg (i = k)
      -> Imp.Pointer.Separation.Derivable
          (Imp.Pointer.Assertion.LinkedList vs (Imp.Arithmetic.Location i))
          (Imp.Pointer.reverse i j k)
          (Imp.Pointer.Assertion.LinkedList (List.reverse vs) (Imp.Arithmetic.Location j)).
Proof.
  intros i j k vs ij jk ik.
  lemma loop
    : Imp.Pointer.Separation.Derivable
        (\fun (s : Imp.State) (h : Memory.Heap) .
          Imp.Pointer.Separation.reversal.invariant &i &j &vs s h
          \Conjunction Imp.Boolean.evaluate
                        (Imp.Boolean.Negation
                          (Imp.Boolean.Equal (Imp.Arithmetic.Location &i)
                            (Imp.Arithmetic.Number 0%z)))
                        s
                        = true)
        (Imp.Pointer.Sequence
          (Imp.Pointer.Lookup &k
            (Imp.Arithmetic.Addition (Imp.Arithmetic.Location &i) (Imp.Arithmetic.Number 1%z)))
          (Imp.Pointer.Sequence
            (Imp.Pointer.Mutation
              (Imp.Arithmetic.Addition (Imp.Arithmetic.Location &i) (Imp.Arithmetic.Number 1%z))
              (Imp.Arithmetic.Location &j))
            (Imp.Pointer.Sequence
              (Imp.Pointer.Assignment &j (Imp.Arithmetic.Location &i))
              (Imp.Pointer.Assignment &i (Imp.Arithmetic.Location &k)))))
        (Imp.Pointer.Separation.reversal.invariant &i &j &vs).
  {
    let proof d
      := Imp.Pointer.Separation.Derivable.existential _ _ _ (\fun (a : \Integer) .
          Imp.Pointer.Separation.Derivable.existential _ _ _ (\fun (us : \List[\Integer]) .
            Imp.Pointer.Separation.Derivable.existential _ _ _ (\fun (ws : \List[\Integer]) .
              Imp.Pointer.Separation.Derivable.existential _ _ _ (\fun (n : \Integer) .
                Imp.Pointer.Separation.Derivable.existential _ _ _ (\fun (p : \Integer) .
                  Imp.Pointer.Separation.Derivable.existential _ _ _ (\fun (w : \Integer) .
                    Imp.Pointer.Separation.Derivable.existential _ _ _
                      (\fun (f : List.reverse &vs = (List.reverse (a :: us) ++ ws)%list) .
                        Imp.Pointer.Separation.Derivable.existential _ _ _
                          (\fun (z : \neg (p = 0%z)) .
                            reversal.step &i &j &k &vs a us ws n p w &ij &jk &ik f z)))))))).
    let proof facto
      := Imp.Pointer.Separation.Derivable.consequence _ _ _ _ _ (reversal.opening &i &j &vs) &d
          (\fun (s : Imp.State) (h : Memory.Heap)
              (g : Imp.Pointer.Separation.reversal.invariant &i &j &vs s h) .
            g).
    ipso facto.
  }
  let proof d0
    := Imp.Pointer.Separation.Derivable.consequence _ _ _ _ _ (reversal.entry &i &j &vs &ij)
        (Imp.Pointer.Separation.Derivable.assignment
          (Imp.Pointer.Separation.reversal.invariant &i &j &vs) &j (Imp.Arithmetic.Number 0%z))
        (\fun (s : Imp.State) (h : Memory.Heap)
            (g : Imp.Pointer.Separation.reversal.invariant &i &j &vs s h) .
          g).
  let proof d1
    := Imp.Pointer.Separation.Derivable.consequence _ _ _ _ _
        (\fun (s : Imp.State) (h : Memory.Heap)
            (g : Imp.Pointer.Separation.reversal.invariant &i &j &vs s h) .
          g)
        (Imp.Pointer.Separation.Derivable.iteration _ _ _ &loop) (reversal.exit &i &j &vs).
  let proof facto := Imp.Pointer.Separation.Derivable.composition _ _ _ _ _ &d0 &d1.
  ipso facto.
Qed.

(* Imp.Pointer.Separation.Law.reversal.validity *)
Theorem validity
  : \forall (i : \Nat0) (j : \Nat0) (k : \Nat0) (vs : \List[\Integer]),
      \neg (i = j) -> \neg (j = k) -> \neg (i = k)
      -> {{ Imp.Pointer.Assertion.LinkedList vs (Imp.Arithmetic.Location i) }}
          (Imp.Pointer.reverse i j k)
        {{ Imp.Pointer.Assertion.LinkedList (List.reverse vs) (Imp.Arithmetic.Location j) }}.
Proof.
  intros i j k vs ij jk ik.
  let proof facto
    := Imp.Pointer.Separation.Law.soundness _ _ _
        (reversal.derivability &i &j &k &vs &ij &jk &ik).
  ipso facto.
Qed.

End reversal. (* Imp.Pointer.Separation.Law.reversal *)

End Law. (* Imp.Pointer.Separation.Law *)

End Separation. (* Imp.Pointer.Separation *)

End Pointer. (* Imp.Pointer *)

End Imp. (* Imp *)
