import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbTwists
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbRoots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Enriques
variable {K : Type*} [Field K] [CharZero K]

theorem firstChart (a : K) (h : a^2 = -265) : Point K := by
  refine ⟨-1,by norm_num,-2,3,1,1,1,2*a,by norm_num,by norm_num,by norm_num,?_⟩
  linear_combination -4*h

theorem secondChart (a : K) (h : a^2 = -1590) : Point K := by
  refine ⟨-60,by norm_num,-5,1,1,0,1/5,a/15,by norm_num,by norm_num,by norm_num,?_⟩
  linear_combination -4*h/15

theorem thirdChart (a : K) (h : a^2 = 6) : Point K := by
  refine ⟨30,by norm_num,-3,5,3,1,2*a/15,10,by norm_num,by norm_num,?_,by norm_num⟩
  linear_combination 8*h/3

theorem atInfinity : Point ℝ := thirdChart _ (Real.sq_sqrt (by norm_num))

theorem castRoot {p : ℕ} [Fact p.Prime] (d : ℤ) (h : ∃ z : ℤ_[p], z^2=d) :
    ∃ z : ℚ_[p], z^2=d := by
  obtain ⟨z,e⟩ := h
  exact ⟨z,by simpa using congrArg PadicInt.Coe.ringHom e⟩

theorem unitLift {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (d : ℤ) (n : (d:ZMod p) ≠ 0)
    (s : IsSquare (d:ZMod p)) : ∃ z : ℚ_[p], z^2=d :=
  castRoot d (Surface.root_unit hp (by simpa using n) (by simpa using s))

theorem atTwo : Point ℚ_[2] := by
  obtain ⟨a,ha⟩ := castRoot (p:=2) (-15) (Ternary.dyadic_one (by rw [map_intCast]; decide +kernel))
  obtain ⟨b,hb⟩ := castRoot (p:=2) 2089 (Ternary.dyadic_one (by rw [map_intCast]; decide +kernel))
  push_cast at ha hb
  refine ⟨1,one_ne_zero,-5,4,1,a,2*a/5,b,by norm_num,?_,?_,?_⟩
  · linear_combination ha
  · linear_combination 4*ha/5
  · linear_combination hb

theorem atThree : Point ℚ_[3] := by
  obtain ⟨a,ha⟩ := unitLift (p:=3) (by decide) (-5) (by decide +kernel) ⟨1,by decide +kernel⟩
  obtain ⟨b,hb⟩ := unitLift (p:=3) (by decide) 7 (by decide +kernel) ⟨1,by decide +kernel⟩
  push_cast at ha hb
  refine ⟨1,one_ne_zero,-1,5,1,0,6*a/5,20*b,by norm_num,by norm_num,?_,?_⟩
  · linear_combination 36*ha/5
  · linear_combination 400*hb

theorem finite (p : ℕ) [Fact p.Prime] : Point ℚ_[p] := by
  by_cases h : p=2
  · subst p; exact atTwo
  by_cases h3 : p=3
  · subst p; exact atThree
  have hp : p.Prime := Fact.out
  have n : ((6:ℤ):ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ¬(p:ℤ) ∣ ((2:ℕ):ℤ)*((3:ℕ):ℤ)
    exact fun d => ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd d).elim
      (fun a => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast a)))
      (fun a => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast a)))
  by_cases q : IsSquare ((6:ℤ):ZMod p)
  · obtain ⟨a,e⟩ := unitLift h _ n q
    exact thirdChart a (by simpa using e)
  have m : ((-265:ℤ):ZMod p) ≠ 0 := by
    intro z
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,show (-265:ℤ) = -(5*53) by norm_num,dvd_neg] at z
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd z with v|v
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp (by exact_mod_cast v)
      subst p; exact q ⟨1,by decide +revert⟩
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53)).mp (by exact_mod_cast v)
      subst p; exact q ⟨18,by decide +revert⟩
  by_cases b : IsSquare ((-265:ℤ):ZMod p)
  · obtain ⟨a,e⟩ := unitLift h _ m b
    exact firstChart a (by simpa using e)
  have v : ((6:ℤ):ZMod p)*((-265:ℤ):ZMod p)=((-1590:ℤ):ZMod p) := by norm_num
  obtain ⟨a,e⟩ := unitLift h (-1590) (v ▸ mul_ne_zero n m) (v ▸ Surface.nonsquare_mul q b)
  exact secondChart a (by simpa using e)
end Enriques
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
