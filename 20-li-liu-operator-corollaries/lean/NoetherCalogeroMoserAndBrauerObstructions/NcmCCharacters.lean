import NoetherCalogeroMoserAndBrauerObstructions.NcmCSquares
import NoetherCalogeroMoserAndBrauerObstructions.NcmCSignChanges

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Signed

noncomputable section

open IntermediateField

variable (k : Type*) [Field k] (n : ℕ)

open Equiv.Perm

def productRoot : ratField k n := ∏ i, rootVar k n i

def delta : ratField k n := substitute k n (orientedProduct k n)

theorem productRoot_ne : productRoot k n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => rootVar_ne_zero k n i

theorem delta_ne : delta k n ≠ 0 :=
  (map_ne_zero_iff _ (substitute k n).injective).mpr (orientedProduct_nonzero k n)

theorem action_y (π : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ) (i : Fin n) :
    action k n π ε (y k n i) = y k n (π i) := by
  rw [y, map_pow, action_apply, mul_pow, ← map_pow, sq, Int.units_mul_self, map_one, one_mul]
  rfl

theorem action_productRoot (π : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ) :
    action k n π ε (productRoot k n) =
      coeffSign (ratField k n) (∏ i, ε i) * productRoot k n := by
  simp only [productRoot, map_prod, action_apply, Finset.prod_mul_distrib]
  rw [Fintype.prod_equiv π (fun i => rootVar k n (π i)) (rootVar k n) (fun _ => rfl)]

theorem action_delta (π : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ) :
    action k n π ε (delta k n) = coeffSign (ratField k n) (sign π) * delta k n := by
  simp only [delta, orientedProduct, map_prod, map_sub, substitute_root, action_y]
  exact product_skew_relabel π (fun i j => y k n i - y k n j)
    fun _ _ _ => (neg_sub _ _).symm

theorem action_mixed (π : Equiv.Perm (Fin n)) (ε : Fin n → ℤˣ) :
    action k n π ε (productRoot k n * delta k n) =
      coeffSign (ratField k n) ((∏ i, ε i) * sign π) * (productRoot k n * delta k n) := by
  rw [map_mul, action_productRoot, action_delta, map_mul, mul_mul_mul_comm]

end

end NoetherCalogeroMoserAndBrauerObstructions.Signed
