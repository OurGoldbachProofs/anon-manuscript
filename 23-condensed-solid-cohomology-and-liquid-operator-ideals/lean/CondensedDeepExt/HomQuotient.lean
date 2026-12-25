import CondensedDeepExt.HomComparison

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open MonoidalCategory LiquidNullSequence DerivedCondensed.Light
open CondensedAnalytic.LiquidTheory CondensedDeep
open scoped TensorProduct
namespace CondensedDeepExt


/-- A ring whose additive group is isomorphic to ℚ has a unique normalized
rational coordinate. Clear the denominator on the left to verify products. -/
def rationalRingOfAdd {R : Type*} [Ring R] (e : R ≃+ ℚ) : ℚ ≃+* R := by
  letI : Nontrivial R := e.toEquiv.nontrivial
  have h : e 1 ≠ 0 := (map_eq_zero_iff e e.injective).not.mpr one_ne_zero
  let f : R ≃+ ℚ := {
    toFun := fun x => e x / e 1
    invFun := fun r => e.symm (r * e 1)
    left_inv := fun x => by dsimp only; rw [div_mul_cancel₀ _ h, e.symm_apply_apply]
    right_inv := fun r => by dsimp only; rw [e.apply_symm_apply, mul_div_cancel_right₀ _ h]
    map_add' := fun x y => by rw [map_add, add_div] }
  have hf : f 1 = 1 := div_self h
  have hm (x y : R) : f (x * y) = f x * f y := by
    have he : (f x).den • x = (f x).num • (1 : R) := by
      apply f.injective
      rw [map_nsmul, map_zsmul, hf, nsmul_eq_mul, zsmul_eq_mul, mul_one, Rat.den_mul_eq_num]
    have ha : (f x).den • (x * y) = (f x).num • y := by
      rw [nsmul_eq_mul, ← mul_assoc, ← nsmul_eq_mul, he, zsmul_eq_mul, mul_one, zsmul_eq_mul]
    apply mul_left_cancel₀ (show ((f x).den : ℚ) ≠ 0 by exact_mod_cast (f x).den_ne_zero)
    rw [← mul_assoc _ (f x), Rat.den_mul_eq_num, ← nsmul_eq_mul, ← zsmul_eq_mul,
      ← map_nsmul, ← map_zsmul, ha]
  exact (RingEquiv.mk f.toEquiv hm (map_add f)).symm

/-- The quotient is the sheaf cokernel, with multiplication on endomorphisms
given by composition. -/
def quotientEndRing : ℚ ≃+* End AdelicQuotient :=
  rationalRingOfAdd (End.addEquiv.trans (quotientHom factorial_lower))

end CondensedDeepExt
