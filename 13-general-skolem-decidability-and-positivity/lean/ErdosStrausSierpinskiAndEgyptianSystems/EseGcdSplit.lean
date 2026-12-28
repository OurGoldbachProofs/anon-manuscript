module

public import Mathlib.Data.Nat.GCD.Basic
public import ErdosStrausSierpinskiAndEgyptianSystems.EseProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

variable {k s t x y z a b d g : ℕ}

theorem reducedPair (hy : 0 < y) (hz : 0 < z) :
    ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ 0 < g ∧ a.Coprime b ∧ y = g*a ∧ z = g*b := by
  let g := y.gcd z
  have hg : 0 < g := Nat.gcd_pos_of_pos_left z hy
  have hy' : y = g * (y / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left y z)).symm
  have hz' : z = g * (z / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right y z)).symm
  exact ⟨_,_,g,positiveFactor (hy' ▸ hy : 0 < g*(y/g)),positiveFactor (hz' ▸ hz : 0 < g*(z/g)),
    hg,Nat.coprime_div_gcd_div_gcd hg,hy',hz'⟩

theorem reducedBalance (hg : 0 < g) (h : Balance k s t x (g*a) (g*b)) :
    k*x*g*a*b = t*g*a*b+s*x*(a+b) := by
  apply Nat.eq_of_mul_eq_mul_left hg
  unfold Balance at h
  nlinarith only [h]

theorem firstDivides (co : a.Coprime b) (cs : (g*a).Coprime s)
    (h : k*x*g*a*b = t*g*a*b+s*x*(a+b)) : a ∣ x := by
  have as' := Nat.Coprime.of_dvd_left (dvd_mul_left a g) cs
  apply as'.dvd_of_dvd_mul_left
  apply (Nat.coprime_self_add_right.mpr co).dvd_of_dvd_mul_right
  apply (Nat.dvd_add_iff_right (show a ∣ t*g*a*b from
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mpr
  rw [← h]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem scaleDivides (ha : 0 < a) (hb : 0 < b) (ct : (a*b*d).Coprime t)
    (h : k*(a*b*d)*g*a*b = t*g*a*b+s*(a*b*d)*(a+b)) : d ∣ g := by
  have v : k*a*b*d*g = t*g+s*d*(a+b) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb)
    nlinarith only [h]
  apply (Nat.Coprime.of_dvd_left (dvd_mul_left d (a*b)) ct).dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (show d ∣ s*d*(a+b) from
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mpr
  rw [← v]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

end Ese
