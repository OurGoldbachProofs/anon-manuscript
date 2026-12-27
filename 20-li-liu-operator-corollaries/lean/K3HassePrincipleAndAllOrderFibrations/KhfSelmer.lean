import K3HassePrincipleAndAllOrderFibrations.KhfJacobiCount
import K3HassePrincipleAndAllOrderFibrations.KhfThreeColors
import K3HassePrincipleAndAllOrderFibrations.KhfCasselsGuy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace K3HassePrincipleAndAllOrderFibrations
namespace Selmer
open K3HassePrincipleAndAllOrderFibrations.Cubic

def Point (K : Type*) [CommRing K] : Prop :=
  ∃ x y z : K, 3*x^3+4*y^3+5*z^3=0 ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)

theorem empty : ¬ Point ℚ := by
  rintro ⟨x,y,z,e,h⟩
  exact cassels_empty ⟨z,x,z,y,by linear_combination 3*e,by tauto⟩

theorem real : Point ℝ := by
  have e := Real.rpow_inv_natCast_pow (show (0:ℝ) ≤ 4/3 by norm_num) (n := 3) (by decide)
  refine ⟨-((4/3:ℝ)^((3:ℕ):ℝ)⁻¹),1,0,?_,by simp⟩
  linear_combination -3*e

local instance primeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem at2 : Point ℤ_[2] := by
  obtain ⟨x,h⟩ := smooth_lift (a := (3:ℤ_[2])) (b := 5) (by decide)
    (by rw [map_ofNat]; decide +kernel) (by rw [map_add,map_ofNat,map_ofNat]; decide +kernel)
  exact ⟨x,0,1,by simpa using h,by simp⟩

theorem at3 : Point ℤ_[3] := by
  obtain ⟨y,h⟩ := wild_lift (a := 4) (b := 5*4^3) (s := 1)
    (by rw [map_ofNat]; decide +kernel) (by simp)
    (by simp only [map_add,map_mul,map_pow,map_one,map_ofNat]; decide +kernel)
  exact ⟨0,y,4,by simpa using h,by right; right; norm_num⟩

theorem at5 : Point ℤ_[5] := by
  obtain ⟨x,h⟩ := smooth_lift (a := (3:ℤ_[5])) (b := 4*2^3) (by decide)
    (by rw [map_ofNat]; decide +kernel)
    (by simp only [map_add,map_mul,map_pow,map_ofNat]; decide +kernel)
  exact ⟨x,2,0,by simpa using h,by right; left; norm_num⟩

theorem finite (p : ℕ) [hp : Fact p.Prime] : Point ℚ_[p] := by
  suffices Point ℤ_[p] by
    obtain ⟨x,y,z,h,hz⟩ := this
    refine ⟨x,y,z,?_,by simpa only [PadicInt.coe_ne_zero] using hz⟩
    simpa only [PadicInt.Coe.ringHom_apply,map_mul,map_pow,map_ofNat,map_add,map_zero] using
      congrArg PadicInt.Coe.ringHom h
  by_cases h₂ : p = 2
  · subst p; exact at2
  by_cases h₃ : p = 3
  · subst p; exact at3
  by_cases h₅ : p = 5
  · subst p; exact at5
  have n2 : (2:ZMod p) ≠ 0 := by simpa using prime_unit Nat.prime_two h₂
  have n3 : (3:ZMod p) ≠ 0 := by simpa using prime_unit Nat.prime_three h₃
  have n4 : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p) = 2*2 by ring]; exact mul_ne_zero n2 n2
  have n5 : (5:ZMod p) ≠ 0 := by simpa using prime_unit Nat.prime_five h₅
  rcases (if hp1 : p%3=1 then diagonal hp1 n3 n4 n5 else affine n3 n4 n5) with ⟨u,v,e⟩|⟨v,e⟩
  · obtain ⟨x,h⟩ := smooth_lift (a := (3:ℤ_[p])) (b := 4*u.val^3+5*v.val^3) h₃
      (by rwa [map_ofNat]) (by simpa [map_ofNat,← add_assoc] using e)
    refine ⟨x,u.val,v.val,by rwa [add_assoc],?_⟩
    by_contra! he
    have hu : u = 0 := by simpa using congrArg PadicInt.toZMod he.2.1
    have hv : v = 0 := by simpa using congrArg PadicInt.toZMod he.2.2
    exact n3 (by simpa [hu,hv] using e)
  obtain ⟨y,h⟩ := smooth_lift (a := (4:ℤ_[p])) (b := 5*v.val^3) h₃
    (by rwa [map_ofNat]) (by simpa [map_ofNat] using e)
  have hv : v ≠ 0 := fun z => n4 (by simpa [z] using e)
  exact ⟨0,y,v.val,by simpa using h,Or.inr (Or.inr (by exact_mod_cast
    (show v.val ≠ 0 from fun z => hv (by simpa [z] using (ZMod.natCast_zmod_val v).symm))))⟩

theorem hasse : Point ℝ ∧ (∀ p : ℕ, ∀ [Fact p.Prime], Point ℚ_[p]) ∧ ¬Point ℚ :=
  ⟨real,finite,empty⟩
end Selmer

end K3HassePrincipleAndAllOrderFibrations
