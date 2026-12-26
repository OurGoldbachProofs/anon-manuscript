import GraphMatroidUltimateCore.PlaneDigit
import GraphMatroidUltimateCore.PlaneFrequencies
import GraphMatroidUltimateCore.FrequencyAssembly

namespace GraphMatroidUltimate
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem planeHist (A B C u v : K) :
    frequencyHist (frequencyQ A B C u v) (fun _ => True) = planeFrequency A B C u v := by
  funext t
  rw [frequencyHist_value, planeFrequency]
  simp only [and_true, frequencyQ, planeValue]

theorem planeSingularError (hp : 5 ≤ p) (A B C u v : K) (hd : A*C-B^2=0) :
    (p:ℤ)^7 ∣ frequencySum (planeFrequency A B C u v) := by
  choose g hg using fun t => planeSingularFrequencies (by omega) A B C u v t hd
  have h : ∑ t, g t = (p : ℤ) := by
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
    rw [mul_sum]
    simp_rw [← hg]
    rw [← planeHist,frequencyHist_total]
    simp [frequencyI,ZMod.card]
  have he : frequencySum (planeFrequency A B C u v) = (p:ℤ)^p * frequencySum g := by
    simp only [frequencySum,hg,prod_mul_distrib,prod_const,card_univ,ZMod.card,mul_sum]
  rw [he,show (p:ℤ)^7 = (p:ℤ)^5 * (p:ℤ)^2 by ring]
  exact mul_dvd_mul (pow_dvd_pow _ hp) (frequencyMass g h)

theorem planeProfileError (hp : 5 ≤ p) (A B C u v : K) :
    (p:ℤ)^7 ∣ frequencySum (frequencyHist (frequencyQ A B C u v) (fun _ => True)) -
      regularProfile (A*C-B^2) := by
  rw [planeHist]
  by_cases hd : A*C-B^2=0
  · rw [regularProfile,ite_eq_left hd,sub_zero]
    exact planeSingularError hp A B C u v hd
  obtain ⟨c,hc⟩ := planeFrequencies (by omega) A B C u v hd
  let n := fun t : K => (p:ℤ)-planeE (A*C-B^2) + if t=0 then p*planeE (A*C-B^2) else 0
  have hn : planeFrequency A B C u v = fun t => n (1*t+ -c) := by
    funext t
    rw [hc]
    by_cases h : t = c
    · simp [n,h,planeI]
    · simp [n,planeI,h,← sub_eq_add_neg,sub_eq_zero]
  rw [hn,frequencyAffine n _ _ one_ne_zero,regularProfile,ite_eq_right hd]
  simp [n]

def translationTotal (p : ℕ) [Fact p.Prime] : ℤ :=
  (p:ℤ)^2 * ∑ q : PlaneForm (ZMod p),
    (∑ u, ∑ v, frequencyGoodCount (frequencyQ q.1 q.2.1 q.2.2 u v)) *
      planeB q.1 q.2.1 q.2.2

theorem translationTotal_digit (hp : 5 ≤ p) :
    (p:ℤ)^9 ∣ translationTotal p - 2*(p:ℤ)^8*((p-1).factorial:ℤ)^2 := by
  have h : 3 ≤ p := by omega
  rw [← sub_add_sub_cancel (translationTotal p) (translationDigit p)]
  refine dvd_add ?_ (translationDigit_value hp)
  let g := fun (q : PlaneForm K) (u v : K) =>
    frequencySum (frequencyHist (frequencyQ q.1 q.2.1 q.2.2 u v) (fun _ => True))
  have hr : (p:ℤ)^7 ∣ ∑ q : PlaneForm K,
      ((∑ u, ∑ v, g q u v) - (p:ℤ)^2*regularProfile (planeDet q))*planeB q.1 q.2.1 q.2.2 := by
    apply dvd_sum
    rintro ⟨A,B,C⟩ _
    apply dvd_mul_of_dvd_left
    have he (x : ℤ) : (p:ℤ)^2*x = ∑ _u : K, ∑ _v : K, x := by
      simp [sq,ZMod.card,mul_assoc]
    rw [he,← sum_sub_distrib]
    refine dvd_sum fun u _ => ?_
    rw [← sum_sub_distrib]
    exact dvd_sum fun v _ => planeProfileError hp A B C u v
  have he := mul_dvd_mul (dvd_refl ((p:ℤ)^2)) hr
  rw [← pow_add] at he
  convert he using 1
  have hz : regularProfile (0 : K) = 0 := by simp [regularProfile]
  unfold translationTotal translationDigit
  rw [← sub_zero (∑ D : K, regularProfile D * planeMass D),
    ← zero_mul (planeFormula (0 : K)),← hz,← planeWeightedSum h]
  simp_rw [frequencyPlane_total h]
  change (p:ℤ)^2 * (∑ q : PlaneForm K,
    ((∑ u, ∑ v, g q u v) - (p:ℤ)^2 * planeLines q.1 q.2.1 q.2.2 * frequencyIsoWeight p -
    (p:ℤ)^3*(p+1-planeLines q.1 q.2.1 q.2.2)*parabolaWeight p +
    (p:ℤ)^5 * frequencySum (frequencyDelta (p := p))) * planeB q.1 q.2.1 q.2.2) - _ = _
  simp only [frequencyIsoWeight, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  ring

end
end GraphMatroidUltimate
