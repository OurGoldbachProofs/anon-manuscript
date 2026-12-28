module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

/-- Data for the two-primary part of a finite group equipped with a
nondegenerate alternating Cassels–Tate pairing. The geometric identification
of a particular group and its pairing is external. -/
structure PrimaryPair (A : Type) [AddCommGroup A] where
  finite : Finite A
  primary : ∀ x : A, ∃ n : ℕ, (2^n : ℕ) • x = 0
  form : A →+ A →+ AddCircle (1 : ℚ)
  alternating : ∀ x, form x x = 0
  leftFaithful : ∀ x, (∀ y, form x y = 0) → x = 0

/-- Exact portion of a Kummer sequence ending at the two-torsion. -/
structure DescentData (M S A : Type) [AddCommGroup M] [AddCommGroup S]
    [AddCommGroup A] where
  kappa : M →+ S
  obstruction : S →+ A
  exact : Function.Exact kappa obstruction
  last : ∀ x : A, (2 : ℕ) • x = 0 ↔ ∃ s, obstruction s = x

end Qdf
