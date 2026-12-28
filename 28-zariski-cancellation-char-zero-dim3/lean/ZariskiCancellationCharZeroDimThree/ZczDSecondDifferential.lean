import ZariskiCancellationCharZeroDimThree.ZczDSecondAxis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k]

def vertical₂ (k : Type) [Field k] : Derivation k (A₂ k) (A₂ k) :=
  expTangent (shear₂_action k)

theorem vertical₂_isLND (k : Type) [Field k] : IsLND (vertical₂ k) :=
  expTangent_isLND (shear₂_action k)

theorem vertical₂_x (k : Type) [Field k] : vertical₂ k (x₂ k) = 0 := by
  apply expTangent_kills_fixed (shear₂_action k)
  rw [mem_expFixed, shear₂, point₂_x (R := Polynomial (A₂ k))]

theorem vertical₂_z (k : Type) [Field k] : vertical₂ k (z₂ k) = x₂ k ^ 2 := by
  rw [vertical₂, expTangent_apply, shear₂, point₂_z (R := Polynomial (A₂ k)), ← map_pow]
  simp

theorem vertical₂_y (k : Type) [Field k] : vertical₂ k (y₂ k) = 2*z₂ k := by
  rw [vertical₂, expTangent_apply, shear₂, point₂_y (R := Polynomial (A₂ k)), ← map_pow]
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.eval_ofNat]

theorem vertical₂_ne_zero (k : Type) [Field k] : vertical₂ k ≠ 0 := by
  let : IsDomain (A₂ k) := surface_domain k 2
  intro h
  have he := vertical₂_z k
  rw [h] at he
  exact pow_ne_zero 2 (x₂_nonzero k) he.symm

theorem derivative_relation {D : Derivation k (A₂ k) (A₂ k)} (hx : D (x₂ k) = 0) :
    x₂ k ^ 2 * D (y₂ k) = D (z₂ k) * (2*z₂ k) := by
  have e := congrArg D (second_eq k)
  rw [pow_two, pow_two, D.leibniz, D.leibniz, hx, map_sub, D.leibniz, D.map_one_eq_zero] at e
  simp only [smul_eq_mul] at e
  linear_combination e

theorem proportional_derivatives {D : Derivation k (A₂ k) (A₂ k)} (hx : D (x₂ k) = 0)
    (a : A₂ k) : x₂ k ^ 2 * D a = D (z₂ k) * vertical₂ k a := by
  have hx' : (x₂ k ^ 2 • D : Derivation k (A₂ k) (A₂ k)) =
      D (z₂ k) • vertical₂ k := by
    apply sub_eq_zero.mp
    apply Derivation.ext
    intro b
    refine zero_on_second ?_ ?_ ?_ b
    · simp [hx, vertical₂_x]
    · simp [vertical₂_y, derivative_relation hx]
    · simp [vertical₂_z, mul_comm]
  exact DFunLike.congr_fun hx' a

theorem proportional_kernel {D : Derivation k (A₂ k) (A₂ k)} (hx : D (x₂ k) = 0)
    (hn : D ≠ 0) : lndKer D = lndKer (vertical₂ k) := by
  let : IsDomain (A₂ k) := surface_domain k 2
  have hsq := pow_ne_zero 2 (x₂_nonzero k)
  have hd : D (z₂ k) ≠ 0 := by
    intro h
    apply hn
    apply Derivation.ext
    intro a
    have e := proportional_derivatives hx a
    rw [h, zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hsq
  apply SetLike.ext
  intro a
  rw [mem_lndKer, mem_lndKer]
  have he := proportional_derivatives hx a
  exact ⟨fun h => (mul_eq_zero.mp (he.symm.trans (by rw [h, mul_zero]))).resolve_left hd,
    fun h => (mul_eq_zero.mp (he.trans (by rw [h, mul_zero]))).resolve_left hsq⟩

end ZariskiCancellationCharZeroDimThree.Danielewski
