import K3HassePrincipleAndAllOrderFibrations.KhfCasselsLocal
import K3HassePrincipleAndAllOrderFibrations.KhfCasselsNorm
import K3HassePrincipleAndAllOrderFibrations.KhfEisenCassels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations

namespace Cubic
open Eisen

variable {x y z t : ℤ} {Z : E}

set_option maxHeartbeats 1500000 in
theorem chart_to_plane (hc : 5*x^3+9*y^3+10*z^3+12*t^3=0)
    (hg : casselsG x y z t = 60*(1+2*w)*Z) :
    planeH w x (w^2*y) (w*z) = -3*Z := by
  have he : planeH w x (w^2*y) (w*z) = (1+2*w)*chart x y z t := by
    apply QuadraticAlgebra.ext <;>
      simp [planeH,planeU,planeV,chart,chartRe,chartIm,w,pow_succ,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat,
        QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;>
      linear_combination -hc
  have h := mul_left_cancel₀ (show (60:E) ≠ 0 by decide)
    (show (60:E)*chart x y z t=60*((1+2*w)*Z) by rw [← mul_assoc]; exact hg)
  rw [he,h,← mul_assoc,← sq,show (1+2*w)^2 = (-3:E) by linear_combination 4*w_sq]

lemma rotated (hc : 5*x^3+9*y^3+10*z^3+12*t^3=0) :
    5*(x:E)^3+9*(w^2*y)^3+10*(w*z)^3+12*(t:E)^3=0 := by
  rw [mul_pow,mul_pow,← pow_mul,show 2*3=3*2 by decide,pow_mul,w_cube,one_pow,one_mul,one_mul]
  exact_mod_cast hc

theorem chart_balanced (hc : 5*x^3+9*y^3+10*z^3+12*t^3=0)
    (np : ∀ p : ℕ, p.Prime → ¬((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z ∧ (p:ℤ) ∣ t))
    (hg : casselsG x y z t = 60*(1+2*w)*Z) : Balanced 18 Z := by
  have hrot := rotated hc
  have hf := chart_to_plane hc hg
  intro p hp hp3 π hπ nc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ρ,hρ⟩ := residue hπ
  have h2 : (2:ZMod p) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_two (by omega : p ≠ 2)
  have h3 : (3:ZMod p) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_three (by omega : p ≠ 3)
  have h5 : (5:ZMod p) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime (ZMod p) Nat.prime_five (by omega : p ≠ 5)
  have : NeZero (2:ZMod p) := ⟨h2⟩
  have : NeZero (3:ZMod p) := ⟨h3⟩
  have : NeZero (5:ZMod p) := ⟨h5⟩
  by_cases hn : ρ Z = 0
  · have hω := (root_prim (by omega : p ≠ 3) ρ).ne_zero (by decide)
    have hnp : ¬(ρ x = 0 ∧ ρ (w^2*y) = 0 ∧ ρ (w*z) = 0 ∧ ρ t = 0) := by
      simpa [hω,ZMod.intCast_zmod_eq_zero_iff_dvd] using np p hp
    have hr : ρ w ^2+ρ w+1 = 0 := by simpa using congrArg ρ w_sq
    have he : 5*ρ x^3+9*ρ (w^2*y)^3+10*ρ (w*z)^3+12*ρ t^3=0 := by
      simpa [map_ofNat] using congrArg ρ hrot
    have hz : planeH (ρ w) (ρ x) (ρ (w^2*y)) (ρ (w*z))=0 := by
      simpa [planeH,planeU,planeV,hn,map_ofNat] using congrArg ρ hf
    have n : ¬∃ c : ZMod p, c^3 = 18 := by simpa [IsCubeAt] using nc
    have hg' := chart_regular hr he hnp n hz
    let H := planeH (-(1+w)) x (w^2*y) (w*z)
    have hH : ρ H ≠ 0 := by simpa [planeH,planeU,planeV,H,map_ofNat] using hg'
    apply cubic_multiplicity (A := 18) (H := -12*H)
      (R := 2*planeA (x:E) (w^2*y) (w*z)) (S := 2*((x-3*(w^2*y))*t)) hπ ρ hρ
      (by simpa [map_ofNat] using n)
    · rw [map_mul,map_neg,map_ofNat]
      exact mul_ne_zero (neg_ne_zero.mpr (by
        rw [show (12:ZMod p)=2*2*3 by ring]; exact mul_ne_zero (mul_ne_zero h2 h2) h3)) hH
    · have e := plane_identity _ _ _ _ _ w_sq hrot
      rw [hf] at e
      unfold H
      linear_combination 4*e
  rw [multiplicity_eq_zero_of_not_dvd (mt (hρ _).mpr hn)]
  exact dvd_zero _

theorem cassels_empty : ¬Soluble (5:ℚ) 9 10 12 := by
  intro hs
  obtain ⟨x,y,z,t,Z,hc,hn,hg,h2,hr,hi⟩ := cassels_primitive hs
  exact cassels_reciprocity Z (chart_balanced hc hn hg) h2 hr hi

theorem cassels_guy_wall :
    Soluble (5:ℝ) 9 10 12 ∧ (∀ p : ℕ, ∀ [Fact p.Prime], Soluble (5:ℚ_[p]) 9 10 12) ∧
      ¬Soluble (5:ℚ) 9 10 12 :=
  ⟨cassels_everywhere.1,cassels_everywhere.2,cassels_empty⟩
end Cubic

end K3HassePrincipleAndAllOrderFibrations
