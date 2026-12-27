import K3HassePrincipleAndAllOrderFibrations.KhfCasselsLocalPoint
import K3HassePrincipleAndAllOrderFibrations.KhfEisenLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Cubic

open Eisen

/-- Real and imaginary coefficients of the third chart polynomial before
multiplication by the constant −60ω². -/
def chartRe (x y z t : ℤ) : ℤ :=
  -2*(x^3+2*t^3) - 8*x^2*z - 24*x*y*z + 6*y^3 - 12*y*z^2 + 18*z^3

def chartIm (x y z t : ℤ) : ℤ :=
  -4*(x^3+2*t^3) - 3*x^2*y - 9*x*y^2 - 24*x*y*z + 4*x*z^2 - 15*y^3 + 4*z^3

def chart (x y z t : ℤ) : E :=
  ⟨chartRe x y z t - chartIm x y z t, chartRe x y z t⟩

def casselsG (x y z t : ℤ) : E := 60 * chart x y z t

theorem third_chart (x y z t : ℤ) :
    casselsG x y z t = -60 * w^2 *
      ((chartRe x y z t : E) + (chartIm x y z t : E)*w) := by
  rw [show -60 * w^2 = (60:E) * (1+w) by linear_combination (-60:E)*w_sq, mul_assoc]
  unfold casselsG
  congr 1
  rw [show (1+w:E) = ⟨1,1⟩ by decide +kernel]
  apply QuadraticAlgebra.ext <;> simp [chart,w]
  ring

variable {x y z t : ℤ}

theorem dyadic_reduction (hy : ¬ (2:ℤ) ∣ y) :
    reduce (chart x y z t) = 1 := by
  have he : 2 ∣ chartRe x y z t := by
    refine ⟨-(x^3+2*t^3) -4*x^2*z -12*x*y*z +3*y^3 -6*y*z^2 +9*z^3,?_⟩
    unfold chartRe
    ring
  have hf : ¬2 ∣ chartIm x y z t := by
    obtain ⟨u,hu⟩ := Int.two_dvd_mul_add_one x
    obtain ⟨v,hv⟩ := Int.two_dvd_mul_add_one y
    have h2 : Prime (2:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_two
    have hn : ¬2 ∣ y^3 := fun h => hy (h2.dvd_of_dvd_pow h)
    have hd : 2 ∣ chartIm x y z t + y^3 := by
      refine ⟨-2*(x^3+2*t^3) -3*(u*y+x*v-x*y) -3*x*y^2 -12*x*y*z +2*x*z^2
        -7*y^3 +2*z^3,?_⟩
      unfold chartIm
      linear_combination -3*y*hu - 3*x*hv
    omega
  have hcast : (chartRe x y z t : Four) = 0 := by
    apply (CharP.intCast_eq_zero_iff Four 2 _).mpr
    exact_mod_cast he
  have hodd := cast_odd (show ¬2 ∣ chartRe x y z t - chartIm x y z t by omega)
  rw [asPair (chart x y z t),map_add,map_mul,map_intCast,map_intCast]
  change ((chartRe x y z t - chartIm x y z t : ℤ) : Four) +
    (chartRe x y z t : Four)*reduce w = 1
  rw [hodd,hcast,zero_mul,add_zero]

/-- The extra factor of nine in the real coordinate follows after imposing
the surface congruence through precision twenty-seven. -/
theorem ternary_chart (h : 5*x^3+9*y^3+10*z^3+12*t^3 = 0) (hx : ¬(3:ℤ) ∣ x) :
    27 ∣ chartRe x y z t + chartIm x y z t ∧
    9 ∣ 2 * chartIm x y z t - chartRe x y z t + 3*x^3 := by
  obtain ⟨r,s,rfl,rfl⟩ := cassels_coordinates h hx
  have pr : Prime (3:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_three
  have hx2 : 3 ∣ x^2-1 := (pr.dvd_or_dvd (show 3 ∣ x*(x^2-1) by
    rw [show x*(x^2-1) = x^3-x by ring]; exact ternary_cube x)).resolve_left hx
  obtain ⟨m,hm⟩ := hx2
  obtain ⟨n,hn⟩ := ternary_cube y
  unfold chartRe chartIm
  constructor
  · refine ⟨594*r^3 + 210*r^2*x - 630*r^2*y + 22*r*x^2 - 164*r*x*y + 222*r*y^2
      - 12*s^3 - 12*s^2*x - 4*s*x^2 - 10*x^2*y + 31*x*y^2 - 26*y^3 + m*y - n,?_⟩
    linear_combination 9*y*hm - 9*hn
  · refine ⟨-810*r^3 - 198*r^2*x + 918*r^2*y - 6*r*x^2 + 132*r*x*y - 342*r*y^2
      - 36*s^3 - 36*s^2*x - 12*s*x^2 - x^3 - 24*x*y^2 + 38*y^3,?_⟩
    ring

theorem chart_quotient (h : 5*x^3+9*y^3+10*z^3+12*t^3 = 0) (hn : Primitive x y z t) :
    ∃ z0 : E, casselsG x y z t = 60*(1+2*w)*z0 ∧ reduce z0 = 1 ∧
      (9:ℤ) ∣ z0.re ∧ ¬(3:ℤ) ∣ z0.im := by
  have hx := unit_three h hn
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ternary_chart h hx
  let z0 : E := ⟨9*a,3*b-x^3⟩
  have he : chart x y z t = (1+2*w)*z0 := by
    rw [show (1+2*w:E) = ⟨1,2⟩ by decide +kernel]
    apply QuadraticAlgebra.ext
    · simp [chart,z0]
      apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
      linear_combination ha - 2*hb
    · simp [chart,z0]
      apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
      linear_combination 2*ha - hb
  refine ⟨z0,by rw [casselsG, he, mul_assoc],?_,⟨a,rfl⟩,?_⟩
  · have hr := dyadic_reduction (x := x) (z := z) (t := t) (unit_two h hn)
    have h2 : (2:Four) = 0 := by simpa using (CharP.cast_eq_zero Four 2)
    rw [he,map_mul,map_add,map_one,map_mul,map_ofNat,h2,zero_mul,add_zero,one_mul] at hr
    exact hr
  · have pr : Prime (3:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_three
    change ¬(3:ℤ) ∣ 3*b-x^3
    have hn3 : ¬3 ∣ x^3 := fun hd => hx (pr.dvd_of_dvd_pow hd)
    omega

theorem cassels_primitive (hs : Soluble (5:ℚ) 9 10 12) :
    ∃ (x y z t : ℤ) (z0 : E), 5*x^3+9*y^3+10*z^3+12*t^3=0 ∧
      (∀ p:ℕ, p.Prime → ¬((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z ∧ (p:ℤ) ∣ t)) ∧
      casselsG x y z t = 60*(1+2*w)*z0 ∧ reduce z0 = 1 ∧
      (9:ℤ) ∣ z0.re ∧ ¬(3:ℤ) ∣ z0.im := by
  obtain ⟨x,y,z,t,h,hn⟩ := primitive_cassels_point hs
  obtain ⟨z0,he⟩ := chart_quotient h hn
  exact ⟨x,y,z,t,z0,h,hn,he⟩

end Cubic
end K3HassePrincipleAndAllOrderFibrations
