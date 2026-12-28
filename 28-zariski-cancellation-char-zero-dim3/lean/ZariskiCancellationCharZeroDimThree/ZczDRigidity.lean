import ZariskiCancellationCharZeroDimThree.ZczDUniformity
import ZariskiCancellationCharZeroDimThree.ZczDRegularity
import ZariskiCancellationCharZeroDimThree.ZczDWeightDivisibility
import ZariskiCancellationCharZeroDimThree.ZczDPell

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k]

theorem zero_on_second {D : Derivation k (A₂ k) (A₂ k)} (hx : D (x₂ k) = 0)
    (hy : D (y₂ k) = 0) (hz : D (z₂ k) = 0) (a : A₂ k) : D a = 0 := by
  induction a using second_induction with
  | hC c => exact D.map_algebraMap c
  | hadd a b ha hb => rw [map_add, ha, hb, zero_add]
  | hx a ha => rw [D.leibniz, ha, hx, smul_zero, smul_zero, zero_add]
  | hy a ha => rw [D.leibniz, ha, hy, smul_zero, smul_zero, zero_add]
  | hz a ha => rw [D.leibniz, ha, hz, smul_zero, smul_zero, zero_add]

variable [CharZero k] {D : Derivation k (A₂ k) (A₂ k)}

theorem y₂_fixed_forces_zero (hD : IsLND D) (hd : y₂ k ∣ D (y₂ k)) :
    ∀ a, D a = 0 := by
  let : IsDomain (A₂ k) := surface_domain k 2
  let : CharZero (A₂ k) := Algebra.charZero_of_charZero k (A₂ k)
  have hy := lnd_self_divides hD hd
  obtain ⟨hx, hz⟩ := pell_fixed hD (second_eq k) hy (y₂_nonzero k)
  exact zero_on_second hx hy hz

/-- Specialization annihilates y by its strict negative weight and factorial
closure. Pell rigidity then annihilates all three coordinates. -/
theorem lower_pole_order (hD : IsLND D) {e : ℕ} (h : Regular (deform D (e+1))) :
    Regular (deform D e) := by
  let : IsDomain (A₂ k) := surface_domain k 2
  have hd : y₂ k ∣ limitDerivation h (y₂ k) := by
    obtain ⟨p, hp⟩ := h (y₂ k)
    rw [limitDerivation_eval h hp]
    exact negative_orbit_divides (b := D (y₂ k)) (e+1)
      fun t => (hp t).trans (deform_y D (e+1) t)
  have hz := y₂_fixed_forces_zero (limit_isLND h (uniform_deform hD (e+1))) hd
  exact fun a => remove_parameter h (hz a) (fun t => deform_succ D e t a)

theorem deform_regular_zero (hD : IsLND D) : Regular (deform D 0) := by
  obtain ⟨e, he⟩ := regular_exists D
  induction e with
  | zero => exact he
  | succ e ih => exact ih (lower_pole_order hD he)

/-- Every locally nilpotent derivation on the second Danielewski surface fixes x. -/
theorem second_rigid (hD : IsLND D) : D (x₂ k) = 0 := by
  let : IsDomain (A₂ k) := surface_domain k 2
  let : CharZero (A₂ k) := Algebra.charZero_of_charZero k (A₂ k)
  obtain ⟨p, hp⟩ := deform_regular_zero hD (x₂ k)
  apply lnd_self_divides hD
  apply positive_orbit_divides (p := p)
  intro t
  rw [hp]
  exact deform_x D t

end ZariskiCancellationCharZeroDimThree.Danielewski
