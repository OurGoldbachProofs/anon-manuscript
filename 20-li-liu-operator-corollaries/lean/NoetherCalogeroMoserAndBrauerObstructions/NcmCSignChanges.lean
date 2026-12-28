import NoetherCalogeroMoserAndBrauerObstructions.NcmFVandermonde

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

open MvPolynomial

def signPoly (ε : Fin n → ℤˣ) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval (fun i => C (coeffSign k (ε i)) * X i)

theorem signPolyTwice (ε : Fin n → ℤˣ) :
    (signPoly k n ε).comp (signPoly k n ε) = AlgHom.id k _ := by
  ext i : 1
  simp only [signPoly, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, AlgHom.id_apply]
  change C (coeffSign k (ε i)) * (C (coeffSign k (ε i)) * X i) = X i
  rw [← mul_assoc, ← map_mul, ← map_mul, Int.units_mul_self, map_one, map_one, one_mul]

def signChange (ε : Fin n → ℤˣ) : ratField k n ≃ₐ[k] ratField k n :=
  IsFractionRing.algEquivOfAlgEquiv (AlgEquiv.ofAlgHom
    (signPoly k n ε) (signPoly k n ε) (signPolyTwice k n ε) (signPolyTwice k n ε))

theorem signChange_apply (ε : Fin n → ℤˣ) (i : Fin n) :
    signChange k n ε (rootVar k n i) =
      coeffSign (ratField k n) (ε i) * rootVar k n i := by
  unfold signChange rootVar
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  change algebraMap _ (ratField k n) (signPoly k n ε (X i)) = _
  rw [signPoly, aeval_X, map_mul]
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, coeffSign_negative]

def action (π : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ) :
    ratField k n ≃ₐ[k] ratField k n :=
  (signChange k n ε).trans (permAction k n π)

theorem action_apply (π : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ) (i : Fin n) :
    action k n π ε (rootVar k n i) =
      coeffSign (ratField k n) (ε i) * rootVar k n (π i) := by
  rw [action, AlgEquiv.trans_apply, signChange_apply, map_mul, permAction_rootVar]
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, coeffSign_negative]

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
