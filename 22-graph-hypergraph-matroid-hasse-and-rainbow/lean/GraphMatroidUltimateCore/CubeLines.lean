import GraphMatroidUltimateCore.PlaneTotal
import GraphMatroidUltimateCore.CubeCarry

namespace GraphMatroidUltimate
open GraphMatroidFrontier
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

/-- A horizontal orbit potential, with slope L in the central increment. -/
def horizontalPotential (d l L x : K) := l/(2*d)*x^2+(L/d-l/2)*x

theorem horizontalDifference (hp : 5 ≤ p) (d l L x : K) (hd : d ≠ 0) :
    horizontalPotential d l L (x+d) - horizontalPotential d l L x = l*x+L := by
  have ht := twoUnit (show 3 ≤ p by omega)
  unfold horizontalPotential
  field_simp
  ring

def horizontalAlpha (d l : K) := l/(2*d*(1+d))

def horizontalBeta (d m u w i j : K) :=
  (m*j+w)/d - ((m+1)*(i+j)+u+w)/(1+d)

theorem horizontalProfile (hp : 5 ≤ p) (d l m u w i j y : K) (hd : d ≠ 0) (he : 1+d ≠ 0) :
    horizontalPotential d l (m*j+w) y -
      horizontalPotential (1+d) l ((m+1)*(i+j)+u+w) y =
    horizontalAlpha d l * y^2 + horizontalBeta d m u w i j * y := by
  have ht := twoUnit (show 3 ≤ p by omega)
  unfold horizontalPotential horizontalAlpha horizontalBeta
  field_simp
  ring

/-- Completion of the square with separate row, column and symbol offsets. -/
theorem horizontalSeparate (hp : 5 ≤ p) (a b c e : K) (ha : a ≠ 0) :
    ∃ R C S : K → K, ∀ i j y : K,
      a*y^2+(b*i+c*j+e)*y =
        a*(y+(b*i+c*j+e)/(2*a))^2 + R i + C j - S (i+j) := by
  have ht := twoUnit (show 3 ≤ p by omega)
  refine ⟨fun i => ((b*c-b^2)*i^2-2*b*e*i-e^2)/(2^2*a),
          fun j => ((b*c-c^2)*j^2-2*c*e*j)/(2^2*a),
          fun k => b*c*k^2/(2^2*a), ?_⟩
  intro i j y
  field_simp
  ring

theorem horizontalNonconstant (d m u w : K) (hd : d ≠ 0) (he : 1+d ≠ 0) :
    ¬∀ i j, horizontalBeta d m u w i j = horizontalBeta d m u w 0 0 := by
  intro h
  have hi := h 1 0
  have hj := h 0 1
  unfold horizontalBeta at hi hj
  field_simp at hi hj
  have z : d=0 := (mul_eq_zero.mp (show d*(1+d)=0 by linear_combination -hi-d*hj)).resolve_right he
  contradiction

def regularShearCount (t : K) :=
  frequencySum (fun x => (p:ℤ)-1 + if x=t then (p:ℤ)*1 else 0) - frequencyIsoWeight p

theorem regularShearFourth (hp : 5 ≤ p) (t : K) :
    (p:ℤ)^4 ∣ regularShearCount t := by
  have h := frequencySignedDigit (show 3 ≤ p by omega) 1 (.inl rfl) t
  obtain ⟨q,hq⟩ := h
  obtain ⟨b,hb⟩ := pow_dvd_pow (p:ℤ) (show 4 ≤ p by omega)
  refine ⟨q - b * frequencySum (frequencyDelta (p:=p)),?_⟩
  rw [regularShearCount,frequencyIsoWeight,sub_eq_iff_eq_add.mp hq,hb,frequencyFactorial]
  ring

theorem singularShearNinth (hp : 5 ≤ p) :
    (p:ℤ)^9 ∣ (p:ℤ)^2 * ((p:ℤ)^(p+1) * p.factorial * (p-1).factorial) := by
  rw [frequencyFactorial]
  obtain ⟨a,ha⟩ := pow_dvd_pow (p:ℤ) (show 6 ≤ p+1 by omega)
  rw [ha]
  exact ⟨a*((p-1).factorial:ℤ)^2,by ring⟩

theorem translationTotal_ninth (hp : 5 ≤ p) :
    (p:ℤ)^9 ∣ translationTotal p - 2*(p:ℤ)^8 := by
  have hf : (p:ℤ) ∣ ((p-1).factorial:ℤ)^2 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.wilsons_lemma]
    ring
  have ht := translationTotal_digit hp
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := ht
  refine ⟨b+2*a,?_⟩
  linear_combination hb + 2*(p:ℤ)^8*ha

theorem translationTotal_sharp (hp : 5 ≤ p) :
    (p:ℤ)^8 ∣ translationTotal p ∧ ¬(p:ℤ)^9 ∣ translationTotal p := by
  have h := translationTotal_ninth hp
  constructor
  · obtain ⟨a,ha⟩ := h
    refine ⟨2+p*a,?_⟩
    linear_combination ha
  · intro hg
    have h' := dvd_sub hg h
    rw [sub_sub_cancel,mul_comm (2:ℤ),pow_succ] at h'
    have hp' : (p:ℤ) ∣ 2 :=
      (mul_dvd_mul_iff_left (show (p:ℤ)^8 ≠ 0 by positivity)).mp h'
    have := Int.le_of_dvd (by decide) hp'
    omega

end
end GraphMatroidUltimate
