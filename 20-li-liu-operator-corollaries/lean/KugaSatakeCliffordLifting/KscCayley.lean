import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open Quaternion
variable {K : Type*} [Field K]

abbrev Oct (K : Type*) [Field K] := ℍ[K] × ℍ[K]

theorem dimensionOct (K : Type*) [Field K] : Module.finrank K (Oct K) = 8 := by
  rw [Module.finrank_prod, Quaternion.finrank_eq_four]

def cayley (d : K) (x y : Oct K) : Oct K :=
  (x.1 * y.1 + d • (star y.2 * x.2), y.2 * x.1 + x.2 * star y.1)

def octNorm (d : K) (x : Oct K) := normSq x.1 - d * normSq x.2

def octStar (x : Oct K) : Oct K := (star x.1, -x.2)

def trilinear (d : K) (x y z : Oct K) : K := (cayley d (cayley d x y) z).1.re

theorem realSwap (x y : ℍ[K]) : (x*y).re = (y*x).re := by
  rw [re_mul, re_mul]
  ring

theorem composition (d : K) (x y : Oct K) :
    octNorm d (cayley d x y) = octNorm d x * octNorm d y := by
  simp only [octNorm, cayley, normSq_add, normSq_smul, map_mul, normSq_star, Quaternion.star_smul,
    star_mul, star_star, mul_smul_comm, re_smul, smul_eq_mul]
  simp only [mul_assoc]
  rw [realSwap y.2]
  simp only [mul_assoc]
  ring

theorem cayleyConjugate (d : K) (x y : Oct K) :
    octStar (cayley d x y) = cayley d (octStar y) (octStar x) := by
  simp [cayley, octStar, add_comm]

theorem cayleyLeft (d : K) (x y : Oct K) :
    cayley d (octStar x) (cayley d x y) = octNorm d x • y := by
  apply Prod.ext
  · simp only [cayley, octStar, octNorm, Prod.smul_fst, star_add, star_mul, star_star,
      mul_add, add_mul, mul_neg, mul_smul_comm]
    rw [← mul_assoc, star_mul_self, mul_assoc y.1, star_mul_self,
      coe_mul_eq_smul, mul_coe_eq_smul]
    simp only [sub_smul, mul_smul, ← mul_assoc, smul_add, smul_neg]
    abel
  · simp only [cayley, octStar, octNorm, Prod.smul_snd, star_add, star_mul, star_star,
      Quaternion.star_smul, mul_add, add_mul, neg_mul, mul_smul_comm]
    rw [mul_assoc y.2, self_mul_star, ← mul_assoc x.2 (star x.2), self_mul_star,
      mul_coe_eq_smul, coe_mul_eq_smul]
    simp only [sub_smul, mul_smul, ← mul_assoc, smul_neg]
    abel

theorem reverseReal (x y z : ℍ[K]) :
    (star x * y * z).re = (star y * x * star z).re := by
  rw [← re_star (star x * y * z), star_mul, star_mul, star_star, realSwap]

theorem cyclicReal (d : K) (x y z : Oct K) :
    trilinear d x y z = trilinear d y z x := by
  simp only [trilinear, cayley, add_mul, mul_add, smul_mul_assoc, re_add, re_smul, smul_eq_mul, ← mul_assoc]
  rw [realSwap (y.1*z.1) x.1, reverseReal y.2 x.2 z.1, reverseReal z.2 x.2 (star y.1), star_star]
  rw [mul_assoc x.1]
  ring

theorem cayleyNeg (d : K) (x y : Oct K) : cayley d x (-y) = -cayley d x y := by
  simp only [cayley, Prod.fst_neg, Prod.snd_neg, star_neg, mul_neg, neg_mul, smul_neg, ← neg_add]
  rfl

theorem trilinearNeg (d : K) (x y z : Oct K) :
    trilinear d x (-y) (-z) = trilinear d x y z := by
  unfold trilinear
  rw [cayleyNeg d x y]
  simp only [cayley, Prod.fst_neg, Prod.snd_neg, star_neg, neg_mul_neg]

theorem normNeg (d : K) (x : Oct K) : octNorm d (-x) = octNorm d x := by
  simp [octNorm, normSq_neg]

end KugaSatakeCliffordLifting
