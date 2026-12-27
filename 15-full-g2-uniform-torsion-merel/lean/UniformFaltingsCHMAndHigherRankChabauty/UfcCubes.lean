import UniformFaltingsCHMAndHigherRankChabauty.UfcEisenstein

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open UniqueFactorizationMonoid

theorem cubeFactor {a b c : ℤ} (hc : IsCoprime a b) (he : a*b = c^3) :
    ∃ r : ℤ, a = r^3 := by
  obtain ⟨d,hd⟩ := exists_associated_pow_of_mul_eq_pow' hc he
  rcases Int.associated_iff.mp hd with hd|hd
  · exact ⟨d,hd.symm⟩
  · exact ⟨-d, by rw [(show Odd 3 by decide).neg_pow,hd,neg_neg]⟩

theorem cubePair {a b c : ℤ} (hc : IsCoprime a b) (he : a*b = c^3) :
    ∃ r s : ℤ, a = r^3 ∧ b = s^3 ∧ c = r*s := by
  obtain ⟨r,hr⟩ := cubeFactor hc he
  obtain ⟨s,hs⟩ := cubeFactor hc.symm ((mul_comm _ _).trans he)
  exact ⟨r,s,hr,hs,(show Odd 3 by decide).pow_injective (by change c^3 = (r*s)^3; rw [← he,hr,hs,mul_pow])⟩

def Smaller (c : ℤ) : Prop :=
  ∃ a b t : ℤ, t ≠ 0 ∧ t.natAbs < c.natAbs ∧ a^3 + b^3 = 4*t^3

theorem shrinkDivisor {k e c : ℤ} (hk : k ∣ e) (he : e ∣ c) (hc : c ≠ 0) :
    k.natAbs < (3*c).natAbs := by
  have h := Int.natAbs_le_of_dvd_ne_zero (hk.trans he) hc
  rw [Int.natAbs_mul]
  rw [show (3 : ℤ).natAbs = 3 by rfl]
  have := Int.natAbs_pos.mpr hc
  omega

theorem evenSumCube {r s e c : ℤ} (hp : IsCoprime r s)
    (hr : ¬ (2 : ℤ) ∣ r) (hs : ¬ (2 : ℤ) ∣ s)
    (h : r*s*(r+s) = 4*e^3) (he : e ∣ c) (hc : c ≠ 0) : Smaller (3*c) := by
  have h4 : IsCoprime (4 : ℤ) (r*s) := by
    rw [show (4 : ℤ) = 2^2 by decide]
    exact ((Int.prime_two.coprime_iff_not_dvd.mpr hr).mul_right
      (Int.prime_two.coprime_iff_not_dvd.mpr hs)).pow_left
  obtain ⟨u,hu⟩ := h4.dvd_of_dvd_mul_left (show (4 : ℤ) ∣ r*s*(r+s) from ⟨_,h⟩)
  have hx : IsCoprime r (r+s) := by simpa [add_comm] using hp.add_mul_left_right 1
  have hy : IsCoprime s (r+s) := by simpa using hp.symm.add_mul_left_right 1
  have hu' : u ∣ r+s := ⟨4, by rw [mul_comm,hu]⟩
  have hm : r*s*u = e^3 := by rw [hu] at h; linarith
  obtain ⟨a,t,ha,ht,het⟩ := cubePair
    (hp.mul_right (hx.of_isCoprime_of_dvd_right hu')) (by rw [← mul_assoc]; exact hm)
  obtain ⟨b,z,hb,hz,htz⟩ := cubePair (hy.of_isCoprime_of_dvd_right hu') ht
  have hz' : z ∣ e := ⟨a*b,by rw [het,htz]; ring⟩
  have hz0 : z ≠ 0 := fun h0 => hc (zero_dvd_iff.mp (h0 ▸ hz'.trans he))
  exact ⟨a,b,z,hz0,shrinkDivisor hz' he hc,by rw [← ha,← hb,← hz,hu]⟩

theorem rearrangeCubes {i j e c : ℤ} (hp : IsCoprime i j)
    (h : i*j*(i-j) = 4*e^3) (he : e ∣ c) (hc : c ≠ 0) : Smaller (3*c) := by
  have hi : IsCoprime i (i-j) := by
    simpa [sub_eq_add_neg,add_comm] using hp.neg_right.add_mul_left_right 1
  have hj : IsCoprime j (i-j) := by
    simpa [sub_eq_add_neg] using hp.symm.add_mul_left_right (-1)
  have hn {a b : ℤ} (hab : IsCoprime a b) (ha : 2 ∣ a) : ¬ 2 ∣ b :=
    fun hb => Int.prime_two.not_isUnit (hab.isUnit_of_dvd' ha hb)
  have hneg : -e ∣ c := by simpa using he
  by_cases h1 : 2 ∣ i
  · exact evenSumCube hj (hn hp h1) (hn hi h1) (by linear_combination h) he hc
  by_cases h2 : 2 ∣ j
  · exact evenSumCube hi.neg_right h1 (by simpa only [dvd_neg] using hn hj h2)
      (by linear_combination -h) hneg hc
  exact evenSumCube hp.neg_right h1 (by simpa using h2)
    (by linear_combination -h) hneg hc

theorem descendPrimitive {b D c : ℤ} (hp : IsCoprime b (3*(4*D))) (hc : c ≠ 0)
    (h : D*(b^2-9*b*(4*D)+27*(4*D)^2) = c^3) : Smaller (3*c) := by
  have hD := hp.of_mul_right_right.of_mul_right_right
  have hcp : IsCoprime D (b^2-9*b*(4*D)+27*(4*D)^2) := by
    rw [show b^2-9*b*(4*D)+27*(4*D)^2 = b^2 + D*(-36*b+432*D) by ring]
    exact hD.symm.pow_right.add_mul_left_right _
  obtain ⟨e,m,hD',hm,he⟩ := cubePair hcp h
  let K := CyclotomicField 3 ℚ
  have : IsCyclotomicExtension {3} ℚ K := by
    convert CyclotomicField.isCyclotomicExtension 3 ℚ using 1
    exact Subsingleton.elim _ _
  have : NumberField K := IsCyclotomicExtension.numberField {3} ℚ _
  obtain ⟨i,j,hb,hd⟩ := eisParam (IsCyclotomicExtension.zeta_spec 3 ℚ K) hp hm
  have hi : IsCoprime i j := by
    obtain ⟨x,y,hxy⟩ := hp
    have hb' : b = i^3+j^3-3*i*j^2 + 3*i*j*(i-j) := by linarith
    rw [hb',hd] at hxy
    exact ⟨x*(i^2-3*j^2) + (x+y)*3*j*(i-j), x*j^2, by linear_combination hxy⟩
  exact rearrangeCubes hi (hd.symm.trans (by rw [hD'])) ⟨m,he⟩ hc

end Ufc
