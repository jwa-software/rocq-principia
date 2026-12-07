(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Language.All.

Example language_all_delivers_lambda
  : Lambda
  := Lambda.Abstraction (Lambda.Abstraction (Lambda.Index 1%n0)).

Example language_all_computes_binding_de_bruijn_extend
  : Binding.De.Bruijn.extend 7%n0 (fun (n : Nat0) . n) 0%n0 = 7%n0
    /\ Binding.De.Bruijn.extend 7%n0 (fun (n : Nat0) . n) 3%n0 = 2%n0
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example language_all_computes_binding_de_bruijn_lift
  : Binding.De.Bruijn.lift (fun (n : Nat0) . Nat0.add n 5%n0) 0%n0 = 0%n0
    /\ Binding.De.Bruijn.lift (fun (n : Nat0) . Nat0.add n 5%n0) 3%n0 = 8%n0
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Example language_all_computes_lambda_rename
  : Lambda.rename Nat0.increment
      (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0)))
    = Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 2%n0))
  := Identity.reflexivity _.

Example language_all_computes_lambda_substitute_without_capture
  : Lambda.substitute (Binding.De.Bruijn.extend (Lambda.Index 0%n0) Lambda.Index)
      (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0)))
    = Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0))
  := Identity.reflexivity _.

Example language_all_computes_lambda_substitute
  : Lambda.substitute (Binding.De.Bruijn.extend (Lambda.Index 7%n0) Lambda.Index)
      (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0)))
    = Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 8%n0))
  := Identity.reflexivity _.

Example language_all_delivers_lambda_renaming_extensionality
  : forall (r : Nat0 -> Nat0) (r' : Nat0 -> Nat0),
      (forall (n : Nat0), r n = r' n)
      -> forall (t : Lambda), Lambda.rename r t = Lambda.rename r' t
  := Lambda.renaming.extensionality.

Example language_all_delivers_lambda_renaming_identity
  : forall (t : Lambda), Lambda.rename (fun (n : Nat0) . n) t = t
  := Lambda.renaming.identity.

Example language_all_delivers_lambda_renaming_composition
  : forall (r : Nat0 -> Nat0) (r' : Nat0 -> Nat0) (t : Lambda),
      Lambda.rename r (Lambda.rename r' t) = Lambda.rename (fun (n : Nat0) . r (r' n)) t
  := Lambda.renaming.composition.

Example language_all_delivers_lambda_renaming_composition_substitution
  : forall (r : Nat0 -> Nat0) (s : Nat0 -> Lambda) (t : Lambda),
      Lambda.rename r (Lambda.substitute s t)
      = Lambda.substitute (fun (n : Nat0) . Lambda.rename r (s n)) t
  := Lambda.renaming.composition.substitution.

Example language_all_delivers_lambda_substitution_extensionality
  : forall (s : Nat0 -> Lambda) (s' : Nat0 -> Lambda),
      (forall (n : Nat0), s n = s' n)
      -> forall (t : Lambda), Lambda.substitute s t = Lambda.substitute s' t
  := Lambda.substitution.extensionality.

Example language_all_delivers_lambda_substitution_identity
  : forall (t : Lambda), Lambda.substitute Lambda.Index t = t
  := Lambda.substitution.identity.

Example language_all_delivers_lambda_substitution_composition_renaming
  : forall (s : Nat0 -> Lambda) (r : Nat0 -> Nat0) (t : Lambda),
      Lambda.substitute s (Lambda.rename r t) = Lambda.substitute (fun (n : Nat0) . s (r n)) t
  := Lambda.substitution.composition.renaming.

Example language_all_delivers_lambda_substitution_composition
  : forall (s : Nat0 -> Lambda) (s' : Nat0 -> Lambda) (t : Lambda),
      Lambda.substitute s (Lambda.substitute s' t)
      = Lambda.substitute (fun (n : Nat0) . Lambda.substitute s (s' n)) t
  := Lambda.substitution.composition.

Example language_all_computes_lambda_instantiate
  : Lambda.instantiate (Lambda.Index 7%n0)
      (Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 1%n0)))
    = Lambda.Abstraction (Lambda.Application (Lambda.Index 0%n0) (Lambda.Index 8%n0))
  := Identity.reflexivity _.

Example language_all_delivers_lambda_step
  : Lambda.Step
      (Lambda.Application (Lambda.Abstraction (Lambda.Index 0%n0)) (Lambda.Index 5%n0))
      (Lambda.Index 5%n0)
  := Lambda.Step.contraction (Lambda.Index 0%n0) (Lambda.Index 5%n0).

Example language_all_computes_lambda_develop
  : Lambda.develop
      (Lambda.Application
        (Lambda.Abstraction (Lambda.Index 0%n0))
        (Lambda.Application (Lambda.Abstraction (Lambda.Index 0%n0)) (Lambda.Index 0%n0)))
    = Lambda.Index 0%n0
  := Identity.reflexivity _.

Example language_all_delivers_lambda_instantiation_renaming
  : forall (r : Nat0 -> Nat0) (u : Lambda) (b : Lambda),
      Lambda.rename r (Lambda.instantiate u b)
      = Lambda.instantiate (Lambda.rename r u) (Lambda.rename (Binding.De.Bruijn.lift r) b)
  := Lambda.instantiation.renaming.

Example language_all_delivers_lambda_instantiation_substitution
  : forall (s : Nat0 -> Lambda) (u : Lambda) (b : Lambda),
      Lambda.substitute s (Lambda.instantiate u b)
      = Lambda.instantiate (Lambda.substitute s u) (Lambda.substitute (Lambda.lift s) b)
  := Lambda.instantiation.substitution.

Example language_all_delivers_lambda_parallel_reflexivity
  : forall (t : Lambda), Lambda.Parallel t t
  := Lambda.parallel.reflexivity.

Example language_all_delivers_lambda_parallel_inclusion
  : forall (t : Lambda) (u : Lambda), Lambda.Step t u -> Lambda.Parallel t u
  := Lambda.parallel.inclusion.

Example language_all_delivers_lambda_parallel_renaming
  : forall (r : Nat0 -> Nat0) (t : Lambda) (t' : Lambda),
      Lambda.Parallel t t' -> Lambda.Parallel (Lambda.rename r t) (Lambda.rename r t')
  := Lambda.parallel.renaming.

Example language_all_delivers_lambda_parallel_substitution
  : forall (s : Nat0 -> Lambda) (s' : Nat0 -> Lambda) (t : Lambda) (t' : Lambda),
      Lambda.Parallel t t' -> (forall (n : Nat0), Lambda.Parallel (s n) (s' n))
      -> Lambda.Parallel (Lambda.substitute s t) (Lambda.substitute s' t')
  := Lambda.parallel.substitution.

Example language_all_delivers_lambda_parallel_triangle
  : forall (t : Lambda) (u : Lambda), Lambda.Parallel t u -> Lambda.Parallel u (Lambda.develop t)
  := Lambda.parallel.triangle.

Example language_all_delivers_lambda_parallel_diamond
  : forall (t : Lambda) (u : Lambda) (v : Lambda),
      Lambda.Parallel t u -> Lambda.Parallel t v
      -> forsome (w : Lambda), Lambda.Parallel u w /\ Lambda.Parallel v w
  := Lambda.parallel.diamond.

Example language_all_delivers_lambda_reduction_reflexivity
  : forall (t : Lambda), Lambda.Reduction t t
  := Lambda.reduction.reflexivity.

Example language_all_delivers_lambda_reduction_inclusion
  : forall (t : Lambda) (u : Lambda), Lambda.Step t u -> Lambda.Reduction t u
  := Lambda.reduction.inclusion.

Example language_all_delivers_lambda_reduction_transitivity
  : forall (t : Lambda) (u : Lambda) (v : Lambda),
      Lambda.Reduction t u -> Lambda.Reduction u v -> Lambda.Reduction t v
  := Lambda.reduction.transitivity.

Example language_all_delivers_lambda_reduction_congruence_application
  : forall (f : Lambda) (f' : Lambda) (u : Lambda) (u' : Lambda),
      Lambda.Reduction f f' -> Lambda.Reduction u u'
      -> Lambda.Reduction (Lambda.Application f u) (Lambda.Application f' u')
  := Lambda.reduction.congruence.application.

Example language_all_delivers_lambda_reduction_congruence_abstraction
  : forall (b : Lambda) (b' : Lambda),
      Lambda.Reduction b b' -> Lambda.Reduction (Lambda.Abstraction b) (Lambda.Abstraction b')
  := Lambda.reduction.congruence.abstraction.

Example language_all_delivers_lambda_reduction_parallel
  : forall (t : Lambda) (u : Lambda), Lambda.Parallel t u -> Lambda.Reduction t u
  := Lambda.reduction.parallel.

Example language_all_delivers_lambda_reduction_confluence
  : forall (t : Lambda) (u : Lambda) (v : Lambda),
      Lambda.Reduction t u -> Lambda.Reduction t v
      -> forsome (w : Lambda), Lambda.Reduction u w /\ Lambda.Reduction v w
  := Lambda.reduction.confluence.
