import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Descent
variable {a b : ℤ}

theorem extract (ha : 0 < a) (hc : IsCoprime a b)
    (h : IsSquare (a*b)) : ∃ r : ℤ, 0 < r ∧ a = r^2 := by
  obtain ⟨c,e⟩ := h
  obtain ⟨r,hr⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc)
    (show a*b=c^2 by rw [sq,e])
  rcases hr with e|e
  · refine ⟨|r|,abs_pos.mpr ?_,by rwa [sq_abs]⟩
    intro he; rw [he] at e; nlinarith
  · nlinarith

theorem coprime (x : ℚ) : IsCoprime x.num (x.den:ℤ) :=
  Int.isCoprime_iff_gcd_eq_one.mpr x.reduced

theorem integral (x y : ℚ) (h : y^2 = x^3+x) :
    IsSquare (x.num * (x.den:ℤ) * (x.num^2 + (x.den:ℤ)^2)) := by
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨y*(x.den:ℚ)^2,?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  linear_combination -(x.den:ℚ)^4 * h

theorem impossible (ha : 0 < a) (hb : 0 < b) (co : IsCoprime a b)
    (s : IsSquare (a*b*(a^2+b^2))) : False := by
  have ac : IsCoprime a (a^2+b^2) := by
    simpa [sq,add_comm] using (co.mul_right co).add_mul_left_right a
  have bc : IsCoprime b (a^2+b^2) := by
    simpa [sq] using (co.symm.mul_right co.symm).add_mul_left_right b
  obtain ⟨m,hm,em⟩ := extract ha (co.mul_right ac) (by rwa [← mul_assoc])
  obtain ⟨n,hn,en⟩ := extract hb (co.symm.mul_right bc) (by rwa [← mul_assoc,mul_comm b a])
  obtain ⟨r,_,er⟩ := extract (show 0 < a^2+b^2 by positivity) (ac.mul_left bc).symm
    (by rwa [mul_comm])
  apply not_fermat_42 (c := r) hm.ne' hn.ne'
  rw [em,en] at er
  convert er using 1; ring

theorem affine (x y : ℚ) (h : y^2 = x^3+x) : x=0 ∧ y=0 := by
  by_cases z : x = 0
  · exact ⟨z,by simpa [z] using h⟩
  have p : 0 < x := by
    rcases lt_or_gt_of_ne z with lt|gt
    · nlinarith [mul_neg_of_neg_of_pos lt (show 0 < x^2+1 by positivity)]
    exact gt
  have hp : 0 < x.num := by
    have h' : 0 < (x.num:ℚ) := by rw [← Rat.mul_den_eq_num]; positivity
    exact_mod_cast h'
  exact (impossible hp (by positivity) (coprime x) (integral x y h)).elim

end Descent
end OddOrderTranscendentalBrauerAndEnriquesTowers
