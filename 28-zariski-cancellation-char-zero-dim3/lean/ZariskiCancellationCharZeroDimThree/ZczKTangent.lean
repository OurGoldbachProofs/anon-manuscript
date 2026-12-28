import ZariskiCancellationCharZeroDimThree.ZczKEquation
import Mathlib.Algebra.TrivSqZeroExt.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Cubic

noncomputable section

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]

def asDer (g : R →ₐ[k] TrivSqZeroExt R R) (h : ∀ a, (g a).fst = a) : Derivation k R R :=
  Derivation.mk' (M := R) (R := k) (A := R)
    { toFun := fun a => (g a).snd
      map_add' := fun a b => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun a b => by rw [map_smul, TrivSqZeroExt.snd_smul]; rfl }
    (by
      intro a b
      change (g (a*b)).snd = a • (g b).snd + b • (g a).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, h, h, op_smul_eq_smul])

def jet (a d : R) : TrivSqZeroExt R R := (a,d)

theorem jetEquation (a b c d i j l m : R) (ha : a^2*c = b^2+a+d^3)
    (hd : 2*a*i*c + a^2*l = 2*b*j+i+3*d^2*m) :
    (jet a i)^2 * (-(jet c l)) + (jet b j)^2 + (jet d m)^3 + jet a i = 0 := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_pow]
    change a^2 * -c + b^2 + d^3 + a = 0
    rw [mul_neg, ha]
    ring
  · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_neg, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_pow, TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_pow, op_smul_eq_smul]
    change a^2 * -l + -c * (2 • (a^1*i)) + 2 • (b^1*j) + 3 • (d^2*m) + i = 0
    calc
      _ = -(2*a*i*c+a^2*l) + (2*b*j+i+3*d^2*m) := by ring
      _ = 0 := by rw [hd, neg_add_cancel]

end

end ZariskiCancellationCharZeroDimThree.Cubic
