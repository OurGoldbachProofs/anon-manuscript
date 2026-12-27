import QuadraticFormsAndSpinorGenera.SpinorLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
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

theorem odd_unit_sum (hp : p ≠ 2) {u : ℤ_[p]} (hu : IsUnit u) :
    ∃ a b : ℤ_[p], a^2 + b^2 = u := by
  have hu' : PadicInt.toZMod u ≠ 0 := fun h ↦ (mod_zero.mp h) hu
  obtain ⟨s,t,he⟩ := ZMod.sq_add_sq p (PadicInt.toZMod u)
  have hr : ∃ a b : ZMod p, a ≠ 0 ∧ a^2 + b^2 = PadicInt.toZMod u := by
    by_cases h : s = 0
    · refine ⟨t,s,?_, by rwa [add_comm]⟩
      intro ht
      exact hu' (by rw [← he,h,ht]; ring)
    · exact ⟨s,t,h,he⟩
  obtain ⟨a,b,ha,hab⟩ := hr
  let A := (a.val : ℤ_[p])
  let B := (b.val : ℤ_[p])
  have hA : PadicInt.toZMod A = a := by simp [A]
  have hB : PadicInt.toZMod B = b := by simp [B]
  have hU : IsUnit A := by
    by_contra h
    exact ha (hA.symm.trans (mod_zero.mpr h))
  have hV : ¬ IsUnit (A^2-(u-B^2)) := by
    rw [← mod_zero, map_sub, map_sub, map_pow, map_pow, hA, hB, ← hab]
    ring
  obtain ⟨x,hx⟩ := root_lift (a := A) (x := u-B^2) (by
    rw [PadicInt.isUnit_iff.mp ((two_unit hp).mul hU), one_pow]
    exact PadicInt.not_isUnit_iff.mp hV)
  exact ⟨x,B,by rw [hx]; ring⟩

def DyadicCode (x : ℤ_[2]) : Prop :=
  let r := PadicInt.toZModPow 3 x
  r = 1 ∨ r = 2 ∨ r = 5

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

theorem dyadic_sum {x : ℤ_[2]} (h : DyadicCode x) :
    ∃ a b : ℤ_[2], a^2+b^2=x := by
  rcases h with h|h|h
  · obtain ⟨z,hz⟩ := dyadic_one h
    exact ⟨z,0,by simp [hz]⟩
  · obtain ⟨z,hz⟩ := dyadic_one (x := x-1) (by rw [map_sub, h, map_one]; ring)
    exact ⟨z,1,by rw [hz]; ring⟩
  · obtain ⟨z,hz⟩ := dyadic_one (x := x-4) (by rw [map_sub, h, map_ofNat]; ring)
    exact ⟨z,2,by rw [hz]; ring⟩

theorem dyadic_nonzero {x : ℤ_[2]} (h : DyadicCode x) : x ≠ 0 := by
  intro e
  subst x
  unfold DyadicCode at h
  simp only [map_zero] at h
  exact (by decide +kernel : ¬ ((0 : ZMod (2^3)) = 1 ∨
    (0 : ZMod (2^3)) = 2 ∨ (0 : ZMod (2^3)) = 5)) h

theorem dyadic_table :
    ∀ a b : ZMod (2^4), a^2 + b^2 = 1 →
      let t := ZMod.castHom (show 2^3 ∣ 2^4 by decide) (ZMod (2^3)) a
      (1-t = 1 ∨ 1-t = 2 ∨ 1-t = 5) ∨ (1+t = 1 ∨ 1+t = 2 ∨ 1+t = 5) := by
  decide +kernel

theorem dyadic_choice {a b c : ℤ_[2]} (h : K a b c = 1) :
    DyadicCode (1-a) ∨ DyadicCode (1+a) := by
  have hu : (16 : ZMod (2^4)) = 0 := by decide +kernel
  have hv := congrArg (PadicInt.toZModPow 4) h
  unfold K at hv
  rw [map_add, map_add, map_mul, map_ofNat, hu, zero_mul, add_zero, map_pow, map_pow,
    map_one] at hv
  have hh := dyadic_table _ _ hv
  unfold DyadicCode
  simp only [map_sub, map_add, map_one]
  simpa only [ZMod.castHom_apply, PadicInt.cast_toZModPow (p := 2) 3 4 (by decide)] using hh

theorem dyadic_position : ¬ DyadicCode (3 : ℤ_[2]) := by
  unfold DyadicCode
  simp only [map_ofNat]
  decide +kernel

end Ternary
end QuadraticFormsAndSpinorGenera
