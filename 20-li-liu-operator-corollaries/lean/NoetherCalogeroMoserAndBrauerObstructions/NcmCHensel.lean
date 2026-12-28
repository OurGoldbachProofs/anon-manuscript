import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import NoetherCalogeroMoserAndBrauerObstructions.NcmCResidues
import NoetherCalogeroMoserAndBrauerObstructions.NcmCDyadic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem residueVanish (x : ℤ_[p]) : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem oddDerivative (hp : p ≠ 2) (a : ZMod p) (ha : a ^ 8 = 16) :
    (8 : ZMod p) * a ^ 7 ≠ 0 := by
  have h : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h')
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 ^ 3 by norm_num]
    exact pow_ne_zero _ h
  have h16 : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 2 ^ 4 by norm_num]
    exact pow_ne_zero _ h
  exact mul_ne_zero h8 (pow_ne_zero _ (fun he => h16 (ha.symm.trans (by simp [he]))))

theorem oddPadicSixteen (h : p ≠ 2) : ∃ x : ℚ_[p], x ^ 8 = 16 := by
  obtain ⟨a,ha⟩ := oddPrimeSixteen h
  let t := (a.val : ℤ_[p])
  let F : ℤ_[p][X] := X ^ 8 - 16
  have ht : PadicInt.toZMod t = a := by simp [t]
  have hF : ‖aeval t F‖ < 1 := by
    rw [residueVanish]
    simp [F, ht, ha, map_ofNat]
  have hD : ‖aeval t (derivative F)‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    rw [← not_lt, residueVanish]
    simpa [F, ht, map_ofNat, derivative_pow] using oddDerivative h a ha
  obtain ⟨z,hz,_⟩ := hensels_lemma (F := F) (a := t) (by rw [hD, one_pow]; exact hF)
  refine ⟨z, ?_⟩
  have hz' : z ^ 8 = 16 := by simpa [F, sub_eq_zero] using hz
  change (PadicInt.Coe.ringHom z) ^ 8 = 16
  rw [← map_pow, hz', map_ofNat]

theorem wangPlace (q : ℕ) [Fact q.Prime] :
    (∃ x : ℚ_[q], x ^ 8 = 16) ↔ q ≠ 2 := by
  refine ⟨?_, oddPadicSixteen⟩
  rintro h rfl
  exact dyadicSixteen h

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
