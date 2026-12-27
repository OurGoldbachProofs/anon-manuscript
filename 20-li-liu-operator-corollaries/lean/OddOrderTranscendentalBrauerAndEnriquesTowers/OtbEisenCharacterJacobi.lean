import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbEisenBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Eisen

/-! Order-three characters in the Eisenstein integers and their Jacobi sums. -/

theorem existsCubic (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ χ : MulChar (ZMod p) E, χ ≠ 1 ∧ χ ^ 3 = 1 := by
  have hd : 3 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hd primitive
  exact ⟨χ, (orderOf_eq_prime_iff.mp hχ).symm⟩

lemma cubicInv {G : Type*} [Group G] {x : G} (h : x ^ 3 = 1) : x⁻¹ = x ^ 2 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact h)

lemma cubicMap {R : Type*} [CommRing R] {χ : MulChar R E} {K : Type*} [CommRing K] (h3 : χ ^ 3 = 1) (f : E →+* K) :
    χ.ringHomComp f ^ 3 = 1 := by
  rw [MulChar.ringHomComp_pow, h3, MulChar.ringHomComp_one]

variable {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) E}

lemma starCubic (h3 : χ ^ 3 = 1) (x : ZMod p) : star (χ x) = χ⁻¹ x := by
  rw [cubicInv h3, MulChar.pow_apply' χ two_ne_zero]
  by_cases hx : x = 0
  · simp [hx, χ.map_zero]
  obtain ⟨k, _, hk⟩ := MulChar.exists_apply_eq_pow h3 primitive hx
  have h : star w = w ^ 2 := by apply QuadraticAlgebra.ext <;> decide
  rw [hk, star_pow, h, ← pow_mul, ← pow_mul, mul_comm]

theorem starJacobi (h3 : χ ^ 3 = 1) :
    star (jacobiSum χ χ) = jacobiSum χ⁻¹ χ⁻¹ := by
  simp only [jacobiSum, star_sum, star_mul, starCubic h3]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

lemma cubicNonzero {K : Type*} [CommRing K] (h : χ ≠ 1) (h3 : χ ^ 3 = 1)
    (f : E →+* K) (hf : f w ≠ 1) : χ.ringHomComp f ≠ 1 := by
  intro he
  apply h
  rw [MulChar.eq_one_iff]
  intro x
  have hx : f (χ x) = 1 := MulChar.eq_one_iff.mp he x
  obtain ⟨k, hk, hv⟩ := MulChar.exists_apply_eq_pow h3 primitive x.ne_zero
  rw [hv, map_pow] at hx
  rw [hv]
  interval_cases k
  · exact pow_zero _
  · exact (hf (by simpa using hx)).elim
  · apply False.elim
    apply hf
    have hw : f w ^ 3 = 1 := by rw [← map_pow, w_cube, map_one]
    rwa [pow_succ, hx, one_mul] at hw

theorem normJacobi (h : χ ≠ 1) (h3 : χ ^ 3 = 1) : (jacobiSum χ χ).norm = (p : ℤ) := by
  let K := FractionRing E
  let f := algebraMap E K
  have hi : Function.Injective f := IsFractionRing.injective E K
  have hχ : χ.ringHomComp f ≠ 1 := (MulChar.ringHomComp_ne_one_iff hi).mpr h
  have hχχ : χ.ringHomComp f * χ.ringHomComp f ≠ 1 := by
    rw [← pow_two, ← cubicInv (cubicMap h3 f)]
    exact inv_ne_one.mpr hχ
  have hn : ringChar K ≠ ringChar (ZMod p) := by
    rw [ringChar.eq K 0, ringChar.eq (ZMod p) p]
    exact (Fact.out (p := p.Prime)).ne_zero.symm
  have H := jacobiSum_mul_jacobiSum_inv hn hχ hχ hχχ
  apply Int.cast_injective (α := E)
  rw [norm_star_mul, starJacobi h3, Int.cast_natCast]
  apply hi
  rw [map_mul, map_natCast, ← jacobiSum_ringHomComp, ← jacobiSum_ringHomComp,
      ← MulChar.ringHomComp_inv]
  simpa only [ZMod.card] using H

end Eisen
end OddOrderTranscendentalBrauerAndEnriquesTowers
