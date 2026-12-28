module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseRosati
public import Mathlib.Data.Nat.GCD.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese

variable {k s t a b c d e : ℕ}

theorem surfaceSplit (hc : 0 < c) (ha : 0 < a) (co : (a*c*d).Coprime s)
    (h : Surface k s t a b c d) :
    ∃ e, 0 < e ∧ c*e = a+b ∧ k*a*b*d = s*e+t := by
  unfold Surface at h
  have cs := Nat.Coprime.of_dvd_left
    (show c ∣ a*c*d from dvd_mul_of_dvd_left (dvd_mul_left _ _) _) co
  have z : c ∣ s*(a+b) := by
    apply (Nat.dvd_add_iff_left (dvd_mul_left c t)).mpr
    rw [← h]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨e,u⟩ := cs.dvd_of_dvd_mul_left z
  refine ⟨e,positiveFactor (show 0 < c*e by rw [← u]; positivity),u.symm,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hc
  rw [u] at h
  nlinarith only [h]

theorem ratioCoprime (co : a.Coprime b) (h : c*e = a+b) :
    a.Coprime c ∧ b.Coprime c := by
  have d : c ∣ a+b := ⟨e,h.symm⟩
  exact ⟨Nat.Coprime.of_dvd_right d (Nat.coprime_self_add_right.mpr co),
    Nat.Coprime.of_dvd_right d (Nat.coprime_add_self_right.mpr co.symm)⟩

end Ese
