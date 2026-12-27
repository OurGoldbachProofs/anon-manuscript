import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Ternary

variable {p : ℕ} [Fact p.Prime]

theorem root_lift {x a : ℤ_[p]} (h : ‖a^2-x‖ < ‖2*a‖^2) :
    ∃ z : ℤ_[p], z^2 = x := by
  let f : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C x
  have hd (y : ℤ_[p]) :
      Polynomial.aeval y (Polynomial.derivative f) = 2*y := by
    simp [f, Polynomial.derivative_pow]
  have hf (y : ℤ_[p]) : Polynomial.aeval y f = y^2 - x := by simp [f]
  obtain ⟨z,hz,_⟩ := hensels_lemma (F := f) (a := a) (by rwa [hd, hf])
  rw [hf, sub_eq_zero] at hz
  exact ⟨z,hz⟩

theorem mod_zero {x : ℤ_[p]} : PadicInt.toZMod x = 0 ↔ ¬ IsUnit x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
  rfl

theorem two_unit (hp : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  by_contra h
  have hz : ((2:ℕ) : ZMod p) = 0 := by simpa [map_ofNat] using mod_zero.mpr h
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp hz))

theorem dyadic_one {x : ℤ_[2]} (h : PadicInt.toZModPow 3 x = 1) :
    ∃ z : ℤ_[2], z ^ 2 = x := by
  apply root_lift (a := 1)
  have hd : 1-x ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 3) := by
    rw [RingHom.mem_ker, map_sub, map_one, h, sub_self]
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hd
  have h₂ : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 2))
  rw [one_pow, mul_one, h₂]
  exact hd.trans_lt (by norm_num)

end Ternary
end OddOrderTranscendentalBrauerAndEnriquesTowers
