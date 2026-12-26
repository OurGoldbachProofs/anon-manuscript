import GraphMatroidUltimateCore.PlaneMass

namespace GraphMatroidUltimate
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem planeEntireCount (hp : 3 ≤ p) :
    (∑ q : PlaneForm K, planeB q.1 q.2.1 q.2.2) =
      (p:ℤ)^2 * ((p:ℤ)^4-2*(p:ℤ)^3-(p:ℤ)^2+2*p+2) := by
  have h := planeWeightedSum hp (fun _ => 1)
  simp only [one_mul] at h
  exact h.trans (planeMassTotal hp)

theorem planeEntireSigned (hp : 3 ≤ p) :
    (∑ q : PlaneForm K, planeE (planeDet q) * planeB q.1 q.2.1 q.2.2) =
      (p:ℤ)^2 * ((p:ℤ)^3-3*(p:ℤ)^2+p+3) := by
  rw [planeWeightedSum hp,planeSignZero,zero_mul,sub_zero,planeMassSigned hp]

theorem planeIsotropicCount (hp : 3 ≤ p) :
    (∑ q : PlaneForm K, planeLines q.1 q.2.1 q.2.2 * planeB q.1 q.2.1 q.2.2) =
      (p:ℤ)^2 * ((p:ℤ)^4-(p:ℤ)^3-4*(p:ℤ)^2+3*p+5) := by
  have h (q : PlaneForm K) : planeLines q.1 q.2.1 q.2.2 * planeB q.1 q.2.1 q.2.2 =
      planeB q.1 q.2.1 q.2.2 + planeE (planeDet q) * planeB q.1 q.2.1 q.2.2 := by
    by_cases e : q=(0,0,0)
    · subst q
      simp [planeZeroCount]
    rcases q with ⟨A,B,C⟩
    change planeLines A B C * planeB A B C = planeB A B C + planeE (A*C-B^2)*planeB A B C
    rw [planeLineCount hp A B C e,planeE]
    ring
  simp only [h,sum_add_distrib,planeEntireCount hp,planeEntireSigned hp]
  ring

theorem planeOtherDirections (hp : 3 ≤ p) :
    (∑ q : PlaneForm K, (p+1-planeLines q.1 q.2.1 q.2.2) * planeB q.1 q.2.1 q.2.2) =
      (p:ℤ)^2 * ((p:ℤ)^5-2*(p:ℤ)^4-2*(p:ℤ)^3+5*(p:ℤ)^2+p-3) := by
  simp only [sub_mul,sum_sub_distrib,← mul_sum,planeIsotropicCount hp,planeEntireCount hp]
  ring

theorem planeTwoDigits (hp : 3 ≤ p) :
    (p:ℤ)^2 ∣ (∑ q : PlaneForm K, planeE (planeDet q) * planeB q.1 q.2.1 q.2.2) ∧
    (p:ℤ)^2 ∣ (∑ q : PlaneForm K, planeLines q.1 q.2.1 q.2.2 * planeB q.1 q.2.1 q.2.2) ∧
    (p:ℤ)^2 ∣ (∑ q : PlaneForm K, (p+1-planeLines q.1 q.2.1 q.2.2) * planeB q.1 q.2.1 q.2.2) := by
  rw [planeEntireSigned hp,planeIsotropicCount hp,planeOtherDirections hp]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

theorem planeThirdDigit (hp : 3 ≤ p) :
    ((p:ℤ)^3 ∣ (∑ q : PlaneForm K, planeLines q.1 q.2.1 q.2.2 * planeB q.1 q.2.1 q.2.2)) ↔
      p=5 := by
  rw [planeIsotropicCount hp,show (p:ℤ)^3 = (p:ℤ)^2*p by ring]
  have h : (p:ℤ) ≠ 0 := by positivity
  rw [mul_dvd_mul_iff_left (pow_ne_zero 2 h)]
  have t : (p:ℤ) ∣ (p:ℤ)^4-(p:ℤ)^3-4*(p:ℤ)^2+3*p := by
    refine ⟨(p:ℤ)^3-(p:ℤ)^2-4*p+3,?_⟩
    ring
  rw [show (p:ℤ)^2*p=(p:ℤ)^3 by ring,dvd_add_right t]
  have e : (p:ℤ) ∣ 5 ↔ p ∣ 5 := by norm_cast
  rw [e,Nat.dvd_prime (by decide : Nat.Prime 5)]
  omega

end
end GraphMatroidUltimate
