module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmRadical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem pillai_radical {a b x y c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : d ∣ c) (hu : d ∣ b^y) (hv : d ∣ a^x) :
    rad (c/d * (b^y/d) * (a^x/d)) * d ≤ c * (a*b) := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos hd hc
  have hc' : 0 < c/d := Nat.div_pos (Nat.le_of_dvd hc hd) hp
  have hl := rad_mono (Nat.div_dvd_of_dvd hu) (pow_pos hb y)
  have hr := rad_mono (Nat.div_dvd_of_dvd hv) (pow_pos ha x)
  calc
    _ ≤ (c/d*b*a)*d := by
      apply Nat.mul_le_mul_right
      refine (rad_mul _ _).trans (Nat.mul_le_mul ((rad_mul _ _).trans (Nat.mul_le_mul
        (Nat.radical_le_self_iff.mpr hc'.ne') ?_)) ?_)
      · exact hl.trans ((rad_pow _ _).trans (Nat.radical_le_self_iff.mpr hb.ne'))
      · exact hr.trans ((rad_pow _ _).trans (Nat.radical_le_self_iff.mpr ha.ne'))
    _ = c/d*d*(a*b) := by ring
    _ = _ := by rw [Nat.div_mul_cancel hd]

theorem primitive_powers {a b x y c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (eq : c + b^y = a^x) :
    ∃ d A B C : ℕ, 0 < d ∧ d ≤ c ∧ Triple A B C ∧ C*d = a^x ∧
      rad (A*B*C)*d ≤ c*(a*b) := by
  obtain ⟨hd,dw,_,ht⟩ := primitive hc (pow_pos hb y) eq
  exact ⟨_,_,_,_,hd,Nat.le_of_dvd hc (Nat.gcd_dvd_left _ _),ht,Nat.div_mul_cancel dw,
    pillai_radical ha hb hc (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) dw⟩

end Iwm
