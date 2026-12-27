import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers

namespace Eisen
abbrev E := QuadraticAlgebra ℤ (-1) (-1)
abbrev w : E := QuadraticAlgebra.omega

lemma norm_eq (a : E) : a.norm = a.re^2 - a.re*a.im + a.im^2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

lemma norm_pos {a : E} (ha : a ≠ 0) : 0 < a.norm := by
  rw [norm_eq]
  by_cases h : a.im = 0
  · have e : a.re ≠ 0 := fun e => ha (QuadraticAlgebra.ext e h)
    simpa [h] using sq_pos_of_ne_zero e
  nlinarith only [sq_nonneg (2*a.re-a.im),sq_pos_of_ne_zero h]

instance domainE : IsDomain E := by
  have : NoZeroDivisors E := ⟨by
    intro a b h
    by_contra! he
    have hp := mul_pos (norm_pos he.1) (norm_pos he.2)
    rw [← map_mul,h,QuadraticAlgebra.norm_zero] at hp
    exact lt_irrefl _ hp⟩
  exact NoZeroDivisors.to_isDomain _

lemma w_sq : w^2+w+1=0 := by
  apply QuadraticAlgebra.ext <;> decide

lemma w_cube : w^3=1 := by linear_combination (w-1)*w_sq

lemma primitive : IsPrimitiveRoot w 3 := by
  apply IsPrimitiveRoot.mk_of_lt w (by decide) w_cube
  intro i hi hi'
  interval_cases i <;> decide
/-
    have h := congrArg QuadraticAlgebra.im e <;> norm_num [w,sq] at h -/

lemma asPair (a : E) : a = (a.re:E) + (a.im:E)*w := by
  apply QuadraticAlgebra.ext <;> simp [w]

lemma norm_star_mul (a : E) : (a.norm:E) = a * star a :=
  QuadraticAlgebra.algebraMap_norm_eq_mul_star a

def size (a : E) : ℕ := a.norm.natAbs

lemma size_mul (a b : E) : size (a*b) = size a * size b := by
  simp [size,Int.natAbs_mul]

lemma size_pos {a : E} (ha : a ≠ 0) : 0 < size a :=
  Int.natAbs_pos.mpr (norm_pos ha).ne'

end Eisen

end OddOrderTranscendentalBrauerAndEnriquesTowers
