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
