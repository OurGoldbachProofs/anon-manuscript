import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan
open Matrix

variable {p : ℕ} [Fact p.Prime] {e : ℕ}

theorem onePlusLevelUnit (he : 0 < e) (x : PadicInt p) :
    IsUnit (1 + (p : PadicInt p) ^ e * x) := by
  by_contra hn
  have hm : 1 + (p : PadicInt p) ^ e * x ∈ IsLocalRing.maximalIdeal (PadicInt p) := hn
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
  simp [zero_pow he.ne'] at hm

theorem pLevelZero (p e : ℕ) [Fact p.Prime] :
    PadicInt.toZModPow e ((p : PadicInt p) ^ e) = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem diagonalAtDouble {x : PadicInt p} (hx : PadicInt.toZModPow (2 * e) x = 1) :
    ∃ z : PadicInt p, x = 1 + ((p : PadicInt p) ^ e) ^ 2 * z := by
  have hz : x - 1 ∈ RingHom.ker (PadicInt.toZModPow (2 * e)) := by
    rw [RingHom.mem_ker, map_sub, hx, map_one, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.mul_comm 2 e, pow_mul] at hz
  obtain ⟨z, hz⟩ := hz
  exact ⟨z, (sub_eq_iff_eq_add.mp hz).trans (add_comm _ _)⟩

theorem offDiagonalAtDouble {x : PadicInt p} (hx : PadicInt.toZModPow (2 * e) x = 0) :
    ∃ z : PadicInt p, x = ((p : PadicInt p) ^ e) ^ 2 * z := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton,
    Nat.mul_comm 2 e, pow_mul] at hx
  exact hx

end SerreUniformitySiegelAndNonSplitCartan
