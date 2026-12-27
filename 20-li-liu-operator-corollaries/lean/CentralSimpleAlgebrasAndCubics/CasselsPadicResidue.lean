import CentralSimpleAlgebrasAndCubics.CasselsPadicPoint
import CentralSimpleAlgebrasAndCubics.CasselsLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic

open Eisen

/-! The modular form of the descent uses no exact integral point. -/

variable {x y z t : ℤ}

theorem unit_two_mod (h : 8 ∣ 5*x^3+9*y^3+10*z^3+12*t^3) (hn : ¬(2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ t)) :
    ¬ (2:ℤ) ∣ y := by
  have pr : Prime (2:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_two
  rintro ⟨b,rfl⟩
  rw [mul_pow] at h
  obtain ⟨a,rfl⟩ := pr.dvd_of_dvd_pow (show 2 ∣ x^3 by omega)
  rw [mul_pow] at h
  obtain ⟨c,rfl⟩ := pr.dvd_of_dvd_pow (show 2 ∣ z^3 by omega)
  rw [mul_pow] at h
  have ht := pr.dvd_of_dvd_pow (show 2 ∣ t^3 by omega)
  exact hn ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,ht⟩

theorem unit_three_mod (h : 27 ∣ 5*x^3+9*y^3+10*z^3+12*t^3) (hn : ¬(3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z ∧ 3 ∣ t)) :
    ¬ (3:ℤ) ∣ x := by
  have pr : Prime (3:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_three
  rintro ⟨a,rfl⟩
  rw [mul_pow] at h
  obtain ⟨c,rfl⟩ := pr.dvd_of_dvd_pow (show 3 ∣ z^3 by omega)
  rw [mul_pow] at h
  obtain ⟨d,rfl⟩ := pr.dvd_of_dvd_pow (show 3 ∣ t^3 by omega)
  rw [mul_pow] at h
  have hy := pr.dvd_of_dvd_pow (show 3 ∣ y^3 by omega)
  exact hn ⟨⟨a,rfl⟩,hy,⟨c,rfl⟩,⟨d,rfl⟩⟩

theorem coordinates_mod (h : 27 ∣ 5*x^3+9*y^3+10*z^3+12*t^3) (hx : ¬ (3:ℤ) ∣ x) :
    ∃ r s : ℤ, z = x-3*y+9*r ∧ t = x+3*s := by
  have cx := ternary_cube x
  have cz := ternary_cube z
  have cy := ternary_cube y
  have ct := ternary_cube t
  have pr : Prime (3:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_three
  have hx2 : 3 ∣ x^2-1 := (pr.dvd_or_dvd (show 3 ∣ x*(x^2-1) by
    rw [show x*(x^2-1) = x^3-x by ring]; exact cx)).resolve_left hx
  obtain ⟨a,ha⟩ := show 3 ∣ z-x by omega
  have ez : z = x+3*a := by omega
  have de : 9 ∣ z^3-x^3 := ⟨x^2*a+3*x*a^2+3*a^3,by rw [ez]; ring⟩
  obtain ⟨s,hs⟩ := show 3 ∣ t-x by omega
  have et : t = x+3*s := by omega
  have dt : 9 ∣ t^3-x^3 := ⟨x^2*s+3*x*s^2+3*s^3,by rw [et]; ring⟩
  obtain ⟨u,hu⟩ := hx2
  have de' : 27 ∣ z^3-x^3-9*a := by
    refine ⟨u*a+x*a^2+a^3,?_⟩
    rw [ez]
    linear_combination 9*a*hu
  obtain ⟨r,hr⟩ := show 3 ∣ a+y by omega
  exact ⟨r,s,by omega,et⟩

theorem chart_mod (h : 27 ∣ 5*x^3+9*y^3+10*z^3+12*t^3) (hx : ¬(3:ℤ) ∣ x) :
    27 ∣ chartRe x y z t + chartIm x y z t ∧
    9 ∣ 2 * chartIm x y z t - chartRe x y z t + 3*x^3 := by
  obtain ⟨r,s,rfl,rfl⟩ := coordinates_mod h hx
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


theorem cassels_two_value (P : LocalPoint 2 5 9 10 12) (n : ℕ) (hn : 3 ≤ n) :
    let x := approx n P.x
    let y := approx n P.y
    let z := approx n P.z
    let t := approx n P.t
    reduce (chart x y z t) = 1 ∧
    casselsG x y z t = 4*(15*chart x y z t) ∧ reduce (15*chart x y z t) = 1 := by
  have hd : (8:ℤ) ∣ (2:ℤ)^n := pow_dvd_pow (2:ℤ) hn
  have hy := unit_two_mod (hd.trans (P.congruence n)) (P.primitive (by omega : 0 < n))
  have h := dyadic_reduction (x := approx n P.x) (z := approx n P.z)
    (t := approx n P.t) hy
  refine ⟨h,?_,?_⟩
  · unfold casselsG
    ring
  · rw [map_mul, map_ofNat, h, mul_one]
    decide +kernel

theorem cassels_three_value (P : LocalPoint 3 5 9 10 12) (n : ℕ) (hn : 3 ≤ n) :
    let x := approx n P.x
    let y := approx n P.y
    let z := approx n P.z
    let t := approx n P.t
    ¬ (3:ℤ) ∣ x ∧ ∃ z0 : E, chart x y z t = (1+2*w)*z0 ∧
      casselsG x y z t = 60*(1+2*w)*z0 ∧ (9:ℤ) ∣ z0.re ∧ ¬(3:ℤ) ∣ z0.im := by
  have hd : (27:ℤ) ∣ (3:ℤ)^n := pow_dvd_pow (3:ℤ) hn
  have h := hd.trans (P.congruence n)
  have hx := unit_three_mod h (P.primitive (by omega : 0 < n))
  dsimp only
  let x := approx n P.x
  let y := approx n P.y
  let z := approx n P.z
  let t := approx n P.t
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := chart_mod h hx
  let z0 : E := ⟨9*a,3*b-x^3⟩
  have he : chart x y z t = (1+2*w)*z0 := by
    rw [show (1+2*w:E) = ⟨1,2⟩ by decide +kernel]
    apply QuadraticAlgebra.ext
    · simp [chart,z0,x,y,z,t]
      apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
      linear_combination ha - 2*hb
    · simp [chart,z0,x,y,z,t]
      apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
      linear_combination 2*ha - hb
  refine ⟨hx,z0,he,?_,⟨a,rfl⟩,?_⟩
  · rw [casselsG, he, mul_assoc]
  · have pr : Prime (3:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_three
    change ¬(3:ℤ) ∣ 3*b-x^3
    have hn3 : ¬3 ∣ x^3 := fun he => hx (pr.dvd_of_dvd_pow he)
    omega

end Cubic
end CentralSimpleAlgebrasAndCubics

