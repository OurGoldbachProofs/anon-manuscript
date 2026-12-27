import K3HassePrincipleAndAllOrderFibrations.KhfCubicPrimitiveTools
import K3HassePrincipleAndAllOrderFibrations.KhfCubicLocalCassels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Cubic

/-- Primitive integral coordinates, retaining the leading coefficient five. -/
theorem primitive_cassels_point (hs : Soluble (5:ℚ) 9 10 12) :
    ∃ x y z t : ℤ, 5*x^3+9*y^3+10*z^3+12*t^3 = 0 ∧ Primitive x y z t := by
  have h : Soluble (1:ℚ) (225:ℤ) (250:ℤ) (300:ℤ) := by
    obtain ⟨x,y,z,t,he,hn⟩ := hs
    refine ⟨5*x,y,z,t,?_,?_⟩
    · push_cast
      linear_combination 25*he
    · simpa using hn
  obtain ⟨a,y,z,t,e,hp⟩ := primitive_point h
  have pr : Prime (5:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_five
  have ha : 5 ∣ a := pr.dvd_of_dvd_pow (n := 3)
    ⟨-(45*y^3+50*z^3+60*t^3), by linear_combination e⟩
  obtain ⟨x,rfl⟩ := ha
  refine ⟨x,y,z,t,?_,?_⟩
  · apply mul_left_cancel₀ (show (25:ℤ) ≠ 0 by decide)
    linear_combination e
  · rintro p hpr ⟨hx,hy,hz,ht⟩
    exact hp p hpr ⟨dvd_mul_of_dvd_right hx _,hy,hz,ht⟩

variable {x y z t : ℤ}

theorem unit_two (h : 5*x^3+9*y^3+10*z^3+12*t^3 = 0) (hn : Primitive x y z t) :
    ¬ (2:ℤ) ∣ y := by
  have pr : Prime (2:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_two
  rintro ⟨b,rfl⟩
  rw [mul_pow] at h
  obtain ⟨a,rfl⟩ := pr.dvd_of_dvd_pow (show 2 ∣ x^3 by omega)
  rw [mul_pow] at h
  obtain ⟨c,rfl⟩ := pr.dvd_of_dvd_pow (show 2 ∣ z^3 by omega)
  rw [mul_pow] at h
  have ht := pr.dvd_of_dvd_pow (show 2 ∣ t^3 by omega)
  exact hn 2 Nat.prime_two ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,by exact_mod_cast ht⟩

theorem unit_three (h : 5*x^3+9*y^3+10*z^3+12*t^3 = 0) (hn : Primitive x y z t) :
    ¬ (3:ℤ) ∣ x := by
  have pr : Prime (3:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_three
  rintro ⟨a,rfl⟩
  rw [mul_pow] at h
  obtain ⟨c,rfl⟩ := pr.dvd_of_dvd_pow (show 3 ∣ z^3 by omega)
  rw [mul_pow] at h
  obtain ⟨d,rfl⟩ := pr.dvd_of_dvd_pow (show 3 ∣ t^3 by omega)
  rw [mul_pow] at h
  have hy := pr.dvd_of_dvd_pow (show 3 ∣ y^3 by omega)
  exact hn 3 Nat.prime_three ⟨⟨a,rfl⟩,by exact_mod_cast hy,⟨c,rfl⟩,⟨d,rfl⟩⟩

theorem ternary_cube (u : ℤ) : 3 ∣ u^3-u := by
  have table : ∀ r : ZMod 3, r^3-r = 0 := by decide +kernel
  have hv := table u
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  push_cast
  exact hv

theorem cassels_coordinates (h : 5*x^3+9*y^3+10*z^3+12*t^3 = 0) (hx : ¬ (3:ℤ) ∣ x) :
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

end Cubic
end K3HassePrincipleAndAllOrderFibrations
