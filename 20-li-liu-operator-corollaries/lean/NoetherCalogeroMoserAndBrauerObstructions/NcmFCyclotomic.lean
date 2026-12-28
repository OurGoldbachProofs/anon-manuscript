import Mathlib.NumberTheory.Cyclotomic.Gal
import NoetherCalogeroMoserAndBrauerObstructions.NcmCCoefficients
import NoetherCalogeroMoserAndBrauerObstructions.NcmCFischer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

noncomputable section

open IsCyclotomicExtension

variable (L : Type*) [Field L] [Algebra ℚ L] [IsCyclotomicExtension {8} ℚ L]

/-- The standard action on the eighth roots of unity. -/
def γ : (ZMod 8)ˣ →* (L ≃ₐ[ℚ] L) :=
  (autEquivPow L (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8))).symm.toMonoidHom

theorem gamma_zeta (g : (ZMod 8)ˣ) :
    γ L g (zeta 8 ℚ L) = zeta 8 ℚ L ^ g.val.val :=
  autEquivPow_symm_apply_zeta L _ _

theorem gamma_surjective : Function.Surjective (γ L) :=
  (autEquivPow L (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8))).symm.surjective

theorem gamma_injective : Function.Injective (γ L) :=
  (autEquivPow L (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 8))).symm.injective

def eigenvalue (i : ZMod 8) : L := zeta 8 ℚ L ^ i.val

theorem eigenvalue_injective : Function.Injective (eigenvalue L) := by
  intro i j h
  exact ZMod.val_injective 8 ((zeta_spec 8 ℚ L).pow_inj i.val_lt j.val_lt h)

theorem eigenvalue_zero : eigenvalue L 0 = 1 := by
  simp [eigenvalue]

theorem zeta_mod_eight (m : ℕ) : zeta 8 ℚ L ^ (m % 8) = zeta 8 ℚ L ^ m := by
  simpa only [← (zeta_spec 8 ℚ L).eq_orderOf] using pow_mod_orderOf (zeta 8 ℚ L) m

theorem eigenvalue_add (i j : ZMod 8) :
    eigenvalue L (i+j) = eigenvalue L i * eigenvalue L j := by
  rw [eigenvalue, ZMod.val_add, eigenvalue, eigenvalue,
    zeta_mod_eight, pow_add]

theorem gamma_eigenvalue (g : (ZMod 8)ˣ) (i : ZMod 8) :
    γ L g (eigenvalue L i) = eigenvalue L (g.val * i) := by
  rw [eigenvalue, map_pow, gamma_zeta, ← pow_mul, eigenvalue, ZMod.val_mul,
    zeta_mod_eight]

end

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
