import NoetherCalogeroMoserAndBrauerObstructions.NcmCSquares

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

open Polynomial

def signedRoot : Fin n ⊕ Fin n → ratField k n :=
  Sum.elim (rootVar k n) (fun i => -rootVar k n i)

theorem mixedDistinct (h₂ : (2 : k) ≠ 0) (i j : Fin n) :
    rootVar k n i ≠ -rootVar k n j := by
  intro he
  have hs : y k n i = y k n j := by rw [y,y,he,neg_sq]
  have hij := (yIndependent k n).injective hs
  subst j
  have h : (2 : ratField k n) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap k (ratField k n)) (algebraMap k _).injective).mpr h₂
  exact mul_ne_zero h (rootVar_ne_zero k n i) (by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)

theorem signedRoot_injective (h₂ : (2 : k) ≠ 0) :
    Function.Injective (signedRoot k n) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl ((rootVar_injective k n) h)
  · exact (mixedDistinct k n h₂ i j h).elim
  · exact (mixedDistinct k n h₂ j i h.symm).elim
  · exact congrArg Sum.inr ((rootVar_injective k n) (neg_injective h))

def orbitPoly : (ratField k n)[X] :=
  ∏ j, (X - C (signedRoot k n j))

theorem orbitPoly_ne : orbitPoly k n ≠ 0 := (monic_prod_X_sub_C _ _).ne_zero

theorem orbitPoly_factor :
    orbitPoly k n = ∏ i, (X ^ 2 - C (y k n i)) := by
  rw [orbitPoly, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change (X - C (rootVar k n i)) * (X - C (-rootVar k n i)) = _
  rw [_root_.map_neg, sub_neg_eq_add, y, _root_.map_pow, mul_comm, ← sq_sub_sq]

theorem orbitRoot (x : ratField k n) :
    eval x (orbitPoly k n) = 0 ↔ ∃ i, x ^ 2 = y k n i := by
  simp [orbitPoly_factor, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
