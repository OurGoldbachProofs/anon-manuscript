import Mathlib
import EffectiveWaringAndMahler.SignedPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.HigherSigned

def fourth (t : ℤ) : ℤ := if t < 0 then -(t^4) else t^4

theorem termFourth (t : ℤ) : SignedPowers.signedTerm 4 (fourth t) := by
  unfold fourth
  split
  · exact SignedPowers.negTerm _ _
  · exact SignedPowers.posTerm _ _

theorem quarticResidues (n : ℤ) :
    ∃ a b c d : ℤ, n%24 = (fourth a+fourth b+fourth c+fourth d)%24 := by
  have := Int.emod_nonneg n (by decide : (24:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 24)
  interval_cases n%24
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨0,0,0,1,by decide⟩
  · exact ⟨0,0,1,1,by decide⟩
  · exact ⟨0,1,1,1,by decide⟩
  · exact ⟨1,1,1,1,by decide⟩
  · exact ⟨0,-1,-3,-3,by decide⟩
  · exact ⟨0,0,-3,-3,by decide⟩
  · exact ⟨0,0,-1,-2,by decide⟩
  · exact ⟨0,0,0,-2,by decide⟩
  · exact ⟨0,0,0,3,by decide⟩
  · exact ⟨0,0,1,3,by decide⟩
  · exact ⟨0,1,1,3,by decide⟩
  · exact ⟨1,1,1,3,by decide⟩
  · exact ⟨0,-1,-1,-3,by decide⟩
  · exact ⟨0,0,-1,-3,by decide⟩
  · exact ⟨0,0,0,-3,by decide⟩
  · exact ⟨0,0,0,2,by decide⟩
  · exact ⟨0,0,1,2,by decide⟩
  · exact ⟨0,0,3,3,by decide⟩
  · exact ⟨0,1,3,3,by decide⟩
  · exact ⟨1,1,3,3,by decide⟩
  · exact ⟨0,-1,-1,-1,by decide⟩
  · exact ⟨0,0,-1,-1,by decide⟩
  · exact ⟨0,0,0,-1,by decide⟩

theorem quarticStencil (u : ℤ) :
    SignedPowers.signedSum 4 8 (24*u+12) := by
  refine ⟨[(u+2)^4,-((u+1)^4),-((u+1)^4),-((u+1)^4),u^4,u^4,u^4,-((u-1)^4)],rfl,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      first | exact SignedPowers.posTerm _ _ | exact SignedPowers.negTerm _ _
  · simp only [List.sum_cons,List.sum_nil]
    ring

theorem twelveSignedFourths : SignedPowers.signedBasis 4 12 := by
  intro n
  obtain ⟨a,b,c,d,h⟩ := quarticResidues (n-12)
  let r := fourth a+fourth b+fourth c+fourth d
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp (show r ≡ n-12 [ZMOD 24] from h.symm)
  have h4 : SignedPowers.signedSum 4 4 r := by
    refine ⟨[fourth a,fourth b,fourth c,fourth d],rfl,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl|rfl|rfl|rfl) <;> exact termFourth _
    · simp [r,add_assoc]
  rw [show n = 24*u+12+r by omega]
  exact SignedPowers.joinSigned (quarticStencil u) h4

theorem fifthShift (n : ℤ) :
    ∃ t : ℤ, (n+360-t^5)%2 = 1 ∧ (n+360-t^5)%3 ≠ 0 := by
  have := Int.emod_nonneg n (by decide : (6:ℤ) ≠ 0)
  have := Int.emod_lt_of_pos n (by decide : (0:ℤ) < 6)
  have ha := Int.emod_add_mul_ediv n 6
  generalize n%6 = z at *
  interval_cases z
  · exact ⟨1,by norm_num;omega⟩
  · exact ⟨0,by norm_num;omega⟩
  · exact ⟨1,by norm_num;omega⟩
  · exact ⟨16,by norm_num;omega⟩
  · exact ⟨3,by norm_num;omega⟩
  · exact ⟨0,by norm_num;omega⟩

theorem quinticModulus (w : ℤ) (h2 : w%2 = 1) (h3 : w%3 ≠ 0) :
    720 ∣ w-(w^5)^5 := by
  have ha : w^25 % 16 = w%16 := by
    rw [show w^25 % 16 = (w%16)^25%16 from
      (show w ≡ w%16 [ZMOD 16] by simp [Int.ModEq]).pow 25]
    have := Int.emod_nonneg w (by decide : (16:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 16)
    rw [← Int.emod_emod_of_dvd w (by decide : (2:ℤ) ∣ 16)] at h2
    generalize w%16 = z at *
    interval_cases z <;> omega
  have hb : w^25 % 9 = w%9 := by
    rw [show w^25 % 9 = (w%9)^25%9 from
      (show w ≡ w%9 [ZMOD 9] by simp [Int.ModEq]).pow 25]
    have := Int.emod_nonneg w (by decide : (9:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 9)
    rw [← Int.emod_emod_of_dvd w (by decide : (3:ℤ) ∣ 9)] at h3
    generalize w%9 = z at *
    interval_cases z <;> omega
  have hc : w^25 % 5 = w%5 := by
    rw [show w^25 % 5 = (w%5)^25%5 from
      (show w ≡ w%5 [ZMOD 5] by simp [Int.ModEq]).pow 25]
    have := Int.emod_nonneg w (by decide : (5:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 5)
    interval_cases w%5 <;> decide
  have da := Int.modEq_iff_dvd.mp (show w^25 ≡ w [ZMOD 16] from ha)
  have db := Int.modEq_iff_dvd.mp (show w^25 ≡ w [ZMOD 9] from hb)
  have dc := Int.modEq_iff_dvd.mp (show w^25 ≡ w [ZMOD 5] from hc)
  rw [← pow_mul,show 5*5 = 25 by decide]
  have hb' := (by rw [Int.isCoprime_iff_gcd_eq_one]; decide : IsCoprime (9:ℤ) 5).mul_dvd db dc
  exact (by rw [Int.isCoprime_iff_gcd_eq_one]; decide : IsCoprime (16:ℤ) 45).mul_dvd da hb'

theorem quinticStencil (x : ℤ) :
    SignedPowers.signedSum 5 8 (720*x-360) := by
  refine ⟨[(x-4)^5,(x-1)^5,x^5,(x+3)^5,-((x-3)^5),-((x-3)^5),
    -((x+2)^5),-((x+2)^5)],rfl,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      first | exact SignedPowers.posTerm _ _ | exact SignedPowers.negTerm _ _
  · simp only [List.sum_cons,List.sum_nil]
    ring

theorem tenSignedFifths : SignedPowers.signedBasis 5 10 := by
  intro n
  obtain ⟨t,ht,hr⟩ := fifthShift n
  let w := n+360-t^5
  obtain ⟨x,hx⟩ := quinticModulus w ht hr
  have h2 : SignedPowers.signedSum 5 2 ((w^5)^5+t^5) := by
    refine ⟨[(w^5)^5,t^5],rfl,?_,by simp⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl) <;> exact SignedPowers.posTerm _ _
  have he : n = 720*x-360+((w^5)^5+t^5) := by unfold w at *; linarith
  conv => arg 3; rw [he]
  exact SignedPowers.joinSigned (quinticStencil x) h2

end EffectiveWaringAndMahler.HigherSigned

#print axioms EffectiveWaringAndMahler.HigherSigned.termFourth
#print axioms EffectiveWaringAndMahler.HigherSigned.quarticResidues
#print axioms EffectiveWaringAndMahler.HigherSigned.quarticStencil
#print axioms EffectiveWaringAndMahler.HigherSigned.twelveSignedFourths
#print axioms EffectiveWaringAndMahler.HigherSigned.fifthShift
#print axioms EffectiveWaringAndMahler.HigherSigned.quinticModulus
#print axioms EffectiveWaringAndMahler.HigherSigned.quinticStencil
#print axioms EffectiveWaringAndMahler.HigherSigned.tenSignedFifths
