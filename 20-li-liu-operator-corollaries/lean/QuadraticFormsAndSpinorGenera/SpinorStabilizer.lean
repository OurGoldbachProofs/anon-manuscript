import QuadraticFormsAndSpinorGenera.SpinorNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Ternary

variable {p : ℕ} [Fact p.Prime]

def UnitSquare (t : ℚ_[p]) : Prop :=
  ∃ u : ℤ_[p], IsUnit u ∧ ∃ s : ℚ_[p], s ≠ 0 ∧ t = (u : ℚ_[p])*s^2

theorem unit_trace {t : ℚ_[p]} (ht : t ≠ 0) {r : ℤ_[p]} (hr : IsUnit r)
    (s : ℚ_[p]) (he : t*r = 4*s^2) : UnitSquare t := by
  obtain ⟨u,hu⟩ := hr.exists_right_inv
  have he' : (r : ℚ_[p])*u = 1 := by rw [← PadicInt.coe_mul, hu, PadicInt.coe_one]
  have hs : s ≠ 0 := by
    intro h
    exact mul_ne_zero ht (PadicInt.coe_ne_zero.mpr hr.ne_zero) (by rw [he,h]; ring)
  refine ⟨u,⟨⟨u,r,(mul_comm _ _).trans hu,hu⟩,rfl⟩,2*s,mul_ne_zero two_ne_zero hs,?_⟩
  linear_combination (u : ℚ_[p])*he - t*he'

theorem rotation_odd (hp : p ≠ 2) (t : ℚ_[p]) : Rotation t ↔ UnitSquare t := by
  constructor
  · rintro ⟨ht,a,b,c,d,he,x,y,z,u,v,w,l,m,n,hx,_,_,_,hv,_,_,_,hn⟩
    let A := 1+x+v+n
    let B := 1+x-v-n
    let C := 1-x+v-n
    let D := 1-x-v+n
    have h : IsUnit ((A+B)+(C+D)) := by
      rw [show (A+B)+(C+D) = 2*2 by unfold A B C D; ring]
      exact (two_unit hp).mul (two_unit hp)
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with h|h <;>
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with h|h
    · refine unit_trace ht h a ?_
      unfold A
      push_cast
      linear_combination he + hx + hv + hn
    · refine unit_trace ht h b ?_
      unfold B
      push_cast
      linear_combination he + hx - hv - hn
    · refine unit_trace ht h c ?_
      unfold C
      push_cast
      linear_combination he - hx + hv - hn
    · refine unit_trace ht h d ?_
      unfold D
      push_cast
      linear_combination he - hx - hv + hn
  · rintro ⟨u,hu,s,hs,rfl⟩
    exact unit_square_rotation hu (odd_unit_sum hp hu) hs

theorem anisotropic_mod_four :
    ∀ a : ZMod (2^2), 1+a^2 ≠ 0 := by decide +kernel

theorem integral_pair_left {a b : ℚ_[2]} {t : ℤ_[2]} (h : a^2 + b^2 = (t : ℚ_[2]))
    (hab : ‖b‖ ≤ ‖a‖) : ‖a‖ ≤ 1 := by
  by_contra! he
  have ha : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hi : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ he
  let s : ℤ_[2] := ⟨a⁻¹,hi.le⟩
  let r : ℤ_[2] := ⟨b/a,by change ‖b/a‖ ≤ 1; rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ha)).mpr hab⟩
  have hy : 1+r^2=t*s^2 := by
    apply PadicInt.ext
    push_cast
    change 1+(b/a)^2 = (t : ℚ_[2])*(a⁻¹)^2
    rw [← h]
    field_simp
  have hs : ‖s‖ < 1 := by rw [PadicInt.norm_def]; exact hi
  obtain ⟨u,hu⟩ := (PadicInt.norm_lt_one_iff_dvd s).mp hs
  have hh := congrArg (PadicInt.toZModPow 2) hy
  have hz : (2 : ZMod (2^2))^2 = 0 := by decide +kernel
  rw [hu, map_add, map_one, map_pow, map_mul, map_pow, map_mul, map_natCast,
    mul_pow, show ((2:ℕ) : ZMod (2^2)) = 2 by decide, hz, zero_mul, mul_zero] at hh
  exact anisotropic_mod_four _ hh

theorem integral_pair {a b : ℚ_[2]} {t : ℤ_[2]} (h : a^2 + b^2 = (t : ℚ_[2])) :
    ∃ x y : ℤ_[2], (x : ℚ_[2]) = a ∧ (y : ℚ_[2]) = b ∧ x^2+y^2=t := by
  have hv : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 := by
    rcases le_total ‖a‖ ‖b‖ with hl|hl
    · have hh := integral_pair_left ((add_comm _ _).trans h) hl
      exact ⟨hl.trans hh, hh⟩
    · have hh := integral_pair_left h hl
      exact ⟨hh,hl.trans hh⟩
  refine ⟨⟨a,hv.1⟩,⟨b,hv.2⟩,rfl,rfl,?_⟩
  apply PadicInt.ext
  push_cast
  exact h

theorem rotation_dyadic (t : ℚ_[2]) : Rotation t ↔ NormI t := by
  constructor
  · exact fun h ↦ (relative_iff t).mp (rotation_relative h)
  · rintro ⟨ht,a,b,he⟩
    have h : ((a^2-b^2)/t)^2 + (2*(a*b)/t)^2 = ((1 : ℤ_[2]) : ℚ_[2]) := by
      rw [PadicInt.coe_one]
      field_simp
      rw [he]
      ring
    obtain ⟨x,y,hx,hy,_⟩ := integral_pair h
    refine planar ht he x y ?_ ?_
    · rw [hx]; field_simp
    · rw [hy]; field_simp

theorem three_outside : ¬ NormI (3 : ℚ_[2]) := by
  rintro ⟨_,a,b,he⟩
  have hh : a^2+b^2 = ((3 : ℤ_[2]) : ℚ_[2]) := by
    rw [← he]
    simpa using (PadicInt.coe_natCast (p := 2) 3).symm
  obtain ⟨x,y,_,_,hxy⟩ := integral_pair hh
  have hv := congrArg (PadicInt.toZModPow 2) hxy
  rw [map_add, map_pow, map_pow, map_ofNat] at hv
  exact (by decide +kernel : ∀ u v : ZMod (2^2), u^2+v^2 ≠ 3) _ _ hv

end Ternary
end QuadraticFormsAndSpinorGenera
