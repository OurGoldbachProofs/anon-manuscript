import NoetherCalogeroMoserAndBrauerObstructions.NcmFPowerMap
import Mathlib.FieldTheory.KummerExtension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Monomial

noncomputable section

open Polynomial

variable (k : Type*) [Field k] (m n : ℕ) [NeZero m]

def orbitRoot (ζ : k) (a : Fin n × Fin m) : ratField k n :=
  algebraMap k _ (ζ ^ a.2.val) * rootVar k n a.1

omit [NeZero m] in
theorem orbitRoot_pow {ζ : k} (hz : IsPrimitiveRoot ζ m) (a : Fin n × Fin m) :
    orbitRoot k m n ζ a ^ m = powerVar k m n a.1 := by
  rw [orbitRoot, mul_pow, ← map_pow, pow_right_comm, hz.pow_eq_one, one_pow,
    map_one, one_mul, powerVar]

theorem orbitInjective {ζ : k} (hz : IsPrimitiveRoot ζ m) :
    Function.Injective (orbitRoot k m n ζ) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ h
  have he := congrArg (· ^ m) h
  rw [orbitRoot_pow k m n hz, orbitRoot_pow k m n hz] at he
  have hi : i = j := (powerIndependent k m n).injective he
  subst j
  have hr : r = s := Fin.ext (hz.pow_inj r.isLt s.isLt
    ((algebraMap k (ratField k n)).injective (mul_right_cancel₀ (rootVar_ne_zero k n i) h)))
  rw [hr]

def orbit : (ratField k n)[X] :=
  ∏ i, (X ^ m - C (powerVar k m n i))

theorem orbit_factor {ζ : k} (hz : IsPrimitiveRoot ζ m) :
    orbit k m n = ∏ a : Fin n × Fin m, (X - C (orbitRoot k m n ζ a)) := by
  rw [orbit, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  have hζ := hz.map_of_injective (algebraMap k (ratField k n)).injective
  rw [X_pow_sub_C_eq_prod hζ (NeZero.pos m)
    (show rootVar k n i ^ m = powerVar k m n i from rfl), ← Fin.prod_univ_eq_prod_range]
  simp [orbitRoot]

omit [NeZero m] in
theorem orbit_eval (x : ratField k n) :
    eval x (orbit k m n) = 0 ↔ ∃ i, x ^ m = powerVar k m n i := by
  simp [orbit, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem orbit_nonzero : orbit k m n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ =>
    (monic_X_pow_sub_C (powerVar k m n i) (NeZero.ne m)).ne_zero

end

end NoetherCalogeroMoserAndBrauerObstructions.Monomial
