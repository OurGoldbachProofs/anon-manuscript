import K3HassePrincipleAndAllOrderFibrations.KhfCubicLocalGood

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Cubic

theorem cassels_real : Soluble (5 : ℝ) 9 10 12 :=
  real_point (by norm_num) (by norm_num) 10 12

theorem cassels_two : Soluble (5 : ℚ_[2]) 9 10 12 := by
  obtain ⟨x,hx⟩ := smooth_lift (a := (5 : ℤ_[2])) (b := 9) (by decide)
    (by rw [map_ofNat]; decide +kernel)
    (by simp only [map_add,map_ofNat]; decide +kernel)
  have h : Soluble (5 : ℤ_[2]) 9 10 12 :=
    ⟨x,1,0,0,by simpa using hx,by simp⟩
  simpa only [← PadicInt.Coe.ringHom_apply, map_ofNat] using integral_point h

local instance fivePrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem cassels_five : Soluble (5 : ℚ_[5]) 9 10 12 := by
  obtain ⟨y,hy⟩ := smooth_lift (a := (9 : ℤ_[5])) (b := 12*2^3) (by decide)
    (by rw [map_ofNat]; decide +kernel)
    (by simp only [map_add,map_mul,map_pow,map_ofNat]; decide +kernel)
  have h : Soluble (5 : ℤ_[5]) 9 10 12 :=
    ⟨0,y,0,2,by simpa using hy,by right; right; right; norm_num⟩
  simpa only [← PadicInt.Coe.ringHom_apply, map_ofNat] using integral_point h

theorem cassels_three : Soluble (5 : ℚ_[3]) 9 10 12 := by
  obtain ⟨x,hx⟩ := wild_lift (a := (5 : ℤ_[3])) (b := 10+12) (s := 1)
    (by rw [map_ofNat]; decide +kernel) (by simp)
    (by simp only [map_add,map_mul,map_pow,map_one,map_ofNat]; decide +kernel)
  have h : Soluble (5 : ℤ_[3]) 9 10 12 :=
    ⟨x,0,1,1,by simpa [add_assoc] using hx,by simp⟩
  simpa only [← PadicInt.Coe.ringHom_apply, map_ofNat] using integral_point h

theorem cassels_padic (p : ℕ) [hp : Fact p.Prime] : Soluble (5 : ℚ_[p]) 9 10 12 := by
  by_cases h2 : p = 2
  · subst p
    exact cassels_two
  by_cases h3 : p = 3
  · subst p
    exact cassels_three
  by_cases h5 : p = 5
  · subst p
    exact cassels_five
  have h2' := mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h2
  have h3' := mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h3
  have h5' := mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_five).mp h5
  have h9 : ¬ p ∣ 9 := by rw [show 9 = 3*3 by decide, hp.out.dvd_mul]; simp [h3']
  have h10 : ¬ p ∣ 10 := by rw [show 10 = 2*5 by decide, hp.out.dvd_mul]; simp [h2',h5']
  have h12 : ¬ p ∣ 12 := by
    rw [show 12 = 2*(2*3) by decide, hp.out.dvd_mul, hp.out.dvd_mul]
    simp [h2',h3']
  simpa using good_prime h3 h5' h9 h10 h12

theorem cassels_everywhere :
    Soluble (5 : ℝ) 9 10 12 ∧ ∀ p : ℕ, ∀ [Fact p.Prime], Soluble (5 : ℚ_[p]) 9 10 12 :=
  ⟨cassels_real,fun p _ => cassels_padic p⟩

end Cubic
end K3HassePrincipleAndAllOrderFibrations
