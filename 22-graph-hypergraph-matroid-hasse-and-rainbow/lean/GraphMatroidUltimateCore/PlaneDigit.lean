import GraphMatroidUltimateCore.PlaneCancellation
import GraphMatroidUltimateCore.FrequencyDigit
import GraphMatroidUltimateCore.FrequencyCorrection

namespace GraphMatroidUltimate
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def regularProfile (D : K) : ℤ := if D = 0 then 0 else
  frequencySum (fun t : K => p-planeE D + if t=0 then p*planeE D else 0)

def signedMain (p : ℕ) : ℤ := ((p:ℤ)-1)*p^2*((p-1).factorial:ℤ)^2

theorem regularError (hp : 3 ≤ p) (D : K) :
    (p:ℤ)^4 ∣ regularProfile D - planeE D * signedMain p := by
  by_cases hd : D=0
  · simp [hd,regularProfile,planeSignZero]
  have e := planeSignSquare hp D hd
  have he : planeE D = 1 ∨ planeE D = -1 := by
    have m : (planeE D - 1)*(planeE D + 1) = 0 := by linear_combination e
    rcases mul_eq_zero.mp m with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rw [regularProfile,ite_eq_right hd,signedMain]
  have h := frequencySignedDigit hp (planeE D) he 0
  rw [frequencyFactorial] at h
  convert h using 1
  ring

theorem profileSumDigit (hp : 3 ≤ p) :
    (p:ℤ)^5 ∣ (∑ D : ZMod p, regularProfile D * planeMass D) -
      signedMain p * (p:ℤ)^2 * ((p:ℤ)^3-3*(p:ℤ)^2+p+3) := by
  rw [mul_assoc (signedMain p),← planeMassSigned hp,mul_sum,← sum_sub_distrib]
  apply dvd_sum
  intro D _
  rw [← mul_assoc,mul_comm (signedMain p),← sub_mul,show (p:ℤ)^5=(p:ℤ)^4*p by ring]
  refine mul_dvd_mul (regularError hp D) ?_
  rw [planeMass,planeQCount,mul_assoc]
  exact dvd_mul_right _ _

def parabolaWeight (p : ℕ) [Fact p.Prime] : ℤ :=
  frequencySum (frequencyHist (fun x : ZMod p => x^2) (fun _ => True))

theorem parabolaWeight_dvd : (p:ℤ)^2 ∣ parabolaWeight p := by
  apply frequencyMass
  rw [frequencyHist_total]
  simp [frequencyI, ZMod.card]

/-- The regular profiles with all line and point corrections.
Singular whole-space profiles are dropped modulo the ninth power. -/
def translationDigit (p : ℕ) [Fact p.Prime] : ℤ :=
  (p:ℤ)^4 * (∑ D : ZMod p, regularProfile D * planeMass D) -
  (p:ℤ)^4 * (∑ q : PlaneForm (ZMod p), planeLines q.1 q.2.1 q.2.2 * planeB q.1 q.2.1 q.2.2) *
    (((p:ℤ)-1)*(p.factorial:ℤ)^2 + (p:ℤ)^p * frequencySum (frequencyDelta (p := p))) -
  (p:ℤ)^5 * (∑ q : PlaneForm (ZMod p), (p+1-planeLines q.1 q.2.1 q.2.2) *
    planeB q.1 q.2.1 q.2.2) * parabolaWeight p +
  (p:ℤ)^7 * (∑ q : PlaneForm (ZMod p), planeB q.1 q.2.1 q.2.2) *
    frequencySum (frequencyDelta (p := p))

theorem translationDigit_value (hp : 5 ≤ p) :
    (p:ℤ)^9 ∣ translationDigit p - 2*(p:ℤ)^8*((p-1).factorial:ℤ)^2 := by
  have h : 3 ≤ p := by omega
  obtain ⟨m,hm⟩ := profileSumDigit h
  obtain ⟨q,hq⟩ := parabolaWeight_dvd (p:=p)
  obtain ⟨u,hu⟩ := pow_dvd_pow (p:ℤ) (show 3 ≤ p by omega)
  rw [translationDigit,planeIsotropicCount h,planeOtherDirections h,planeEntireCount h,
    sub_eq_iff_eq_add.mp hm,hq,frequencyFactorial,hu,signedMain]
  refine ⟨m - ((p:ℤ)^4-(p:ℤ)^3-4*(p:ℤ)^2+3*p+5) * u * frequencySum (frequencyDelta (p := p))
    - ((p:ℤ)^5-2*(p:ℤ)^4-2*(p:ℤ)^3+5*(p:ℤ)^2+p-3) * q
    + ((p:ℤ)^4-2*(p:ℤ)^3-(p:ℤ)^2+2*p+2) * frequencySum (frequencyDelta (p := p))
    + ((p-1).factorial:ℤ)^2 * (-(p:ℤ)^4+3*(p:ℤ)^3-(p:ℤ)^2-3*p),?_⟩
  ring

end
end GraphMatroidUltimate
