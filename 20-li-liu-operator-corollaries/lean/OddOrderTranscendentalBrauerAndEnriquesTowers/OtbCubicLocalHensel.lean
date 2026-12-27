import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic

/-- Projective solubility, in homogeneous coordinates. -/
def Soluble {K : Type*} [CommRing K] (a b c d : K) : Prop :=
  ∃ x y z t : K, a*x^3 + b*y^3 + c*z^3 + d*t^3 = 0 ∧
    (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0)

theorem real_point {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (c d : ℝ) :
    Soluble a b c d := by
  have h := Real.rpow_inv_natCast_pow (div_nonneg hb ha.le) (n := 3) (by decide)
  refine ⟨-((b/a)^((3:ℕ):ℝ)⁻¹), 1, 0, 0, ?_, by simp⟩
  rw [show ∀ u : ℝ, (-u)^3 = -(u^3) by intro u; ring, h]
  field_simp
  ring

variable {p : ℕ} [Fact p.Prime]

theorem integral_point {a b c d : ℤ_[p]} (h : Soluble a b c d) :
    Soluble (a : ℚ_[p]) b c d := by
  obtain ⟨x,y,z,t,e,hn⟩ := h
  refine ⟨x,y,z,t,?_,?_⟩
  · exact congrArg PadicInt.Coe.ringHom e
  · simpa only [PadicInt.coe_ne_zero] using hn

theorem hensel {a b s : ℤ_[p]} (h : ‖a*s^3+b‖ < ‖3*a*s^2‖^2) :
    ∃ x : ℤ_[p], a*x^3+b = 0 := by
  let f : Polynomial ℤ_[p] := Polynomial.C a * Polynomial.X^3 + Polynomial.C b
  have hd : Polynomial.aeval s (Polynomial.derivative f) = 3*a*s^2 := by
    simp [f, Polynomial.derivative_pow]
    ring
  have hf (y : ℤ_[p]) : Polynomial.aeval y f = a*y^3+b := by simp [f]
  obtain ⟨z,hz,_⟩ := hensels_lemma (F := f) (a := s) (by rwa [hd, hf])
  exact ⟨z, (hf z).symm.trans hz⟩

theorem mod_zero {x : ℤ_[p]} : PadicInt.toZMod x = 0 ↔ ¬IsUnit x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
  rfl

theorem prime_unit {q : ℕ} (hq : q.Prime) (hne : p ≠ q) : (q : ZMod p) ≠ 0 := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).mp
    ((ZMod.natCast_eq_zero_iff q p).mp h))

theorem smooth_lift {a b : ℤ_[p]} (hp : p ≠ 3)
    (ha : PadicInt.toZMod a ≠ 0) (he : PadicInt.toZMod (a+b) = 0) :
    ∃ x : ℤ_[p], a*x^3+b = 0 := by
  have hu : IsUnit (3*a) := by
    by_contra h
    have h3 : (3 : ZMod p) ≠ 0 := by simpa using prime_unit Nat.prime_three hp
    exact mul_ne_zero h3 ha (by simpa [map_ofNat] using mod_zero.mpr h)
  apply hensel (s := 1)
  rw [one_pow, one_pow, mul_one, mul_one, PadicInt.isUnit_iff.mp hu, one_pow]
  exact PadicInt.not_isUnit_iff.mp (mod_zero.mp he)

theorem wild_lift {a b s : ℤ_[3]} (ha : PadicInt.toZMod a ≠ 0)
    (hs : PadicInt.toZMod s ≠ 0) (he : PadicInt.toZModPow 3 (a*s^3+b) = 0) :
    ∃ x : ℤ_[3], a*x^3+b = 0 := by
  have hu : IsUnit (a*s^2) := by
    by_contra h
    exact mul_ne_zero ha (pow_ne_zero 2 hs) (by simpa using mod_zero.mpr h)
  have hd : a*s^3+b ∈ RingHom.ker (PadicInt.toZModPow (p := 3) 3) := by
    rwa [RingHom.mem_ker]
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hd
  have h3 : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 3))
  apply hensel (s := s)
  rw [mul_assoc (3 : ℤ_[3]), norm_mul, PadicInt.isUnit_iff.mp hu, mul_one, h3]
  exact hd.trans_lt (by norm_num)

theorem cube_mod_nine {a : ℤ_[3]}
    (ha : PadicInt.toZModPow 2 a = 1 ∨ PadicInt.toZModPow 2 a = -1) :
    ∃ x : ℤ_[3], x^3 = a := by
  have table : ∀ u : ZMod (3^3),
      let v := ZMod.castHom (show 3^2 ∣ 3^3 by decide) (ZMod (3^2)) u
      v = 1 ∨ v = -1 → ∃ i : Fin 9, (i.val : ZMod 3) ≠ 0 ∧ (i.val : ZMod (3^3))^3 = u := by
    decide +kernel
  obtain ⟨i,hi,hz⟩ := table (PadicInt.toZModPow 3 a) (by
    simpa only [ZMod.castHom_apply, PadicInt.cast_toZModPow (p := 3) 2 3 (by decide)] using ha)
  obtain ⟨x,hx⟩ := wild_lift (a := 1) (s := i.val) (b := -a)
    (by simp) (by simpa using hi) (by simp [hz])
  exact ⟨x,by simpa [← sub_eq_add_neg, sub_eq_zero] using hx⟩

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
