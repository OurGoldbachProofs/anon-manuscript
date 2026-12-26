import PowerCover
import ShellStability
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace E6RayTransfer
open PowerCover E6FamilyStability

-- Absolute value and sign bounds for the two error terms of the cubic estimate.
theorem localSix (s r t a b c V D : ℝ)
    (hr : 0 < r) (hb : r ≤ 21/200) (ht : |t| ≤ 3/10*r)
    (hm : 1/250 < s*(s-3)/48-3/10*|s/18-b*(1-a)/60|-b*a/300+
      21/200*min 0 (25*b*a/1152-c))
    (hv : 1+s*(s+1)*r/48-b*((1-a)*t/60+a*(r/300-25*r^2/1152)) ≤ V)
    (hd : D ≤ 1+s*r/12-s*t/18+c*r^2) : D+r/250 < V := by
  let A := s/18-b*(1-a)/60
  let B := 25*b*a/1152-c
  have h1 : -(3/10*r)*|A| ≤ A*t := by
    have k := mul_le_mul_of_nonneg_left ht (abs_nonneg A)
    rw [← abs_mul] at k
    linarith only [k,neg_le_abs (A*t)]
  have h2 : 21/200*r*min 0 B ≤ B*r^2 := by
    have k := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right hb hr.le)
      (min_le_left (0:ℝ) B)
    linarith only [k,mul_le_mul_of_nonneg_right (min_le_right (0:ℝ) B) (sq_nonneg r)]
  unfold A at h1
  unfold B at h2
  linarith only [h1,h2,hv,hd,mul_lt_mul_of_pos_right hm hr]

theorem laterWeights {a T tail : ℝ} (h : 0 < T) (hu : T ≤ 88)
    (e : a*T = 72+tail) (l : -3/2*(T-72) ≤ tail) (u : tail ≤ T-72) :
    1/2 ≤ a ∧ a ≤ 1 := by
  constructor <;> apply le_of_mul_le_mul_right _ h <;> linarith

-- Each of the first two units has two closed half-panels per region.
theorem ray (s x y M R : ℝ) (hs : 4 ≤ s)
    (m4 : s ≤ 5 → 200 ≤ x ∧ 50 ≤ y)
    (m5 : 5 ≤ s → s ≤ 6 → 200 ≤ x ∧ 30 ≤ y)
    (m6 : 6 ≤ s → 275 ≤ x ∧ 5 ≤ y)
    (p4 : ∀ u, u < 4 → region6 u x y → ∀ k : ℝ, (k = 4 ∨ k = 4+1/2) →
      k ≤ s → s ≤ k+1/2 → Certified s k (1/2) M R)
    (p5 : ∀ u, (u = 4 ∨ u = 6) → region6 u x y → ∀ k : ℝ, (k = 5 ∨ k = 5+1/2) →
      k ≤ s → s ≤ k+1/2 → Certified s k (1/2) M R)
    (p6 : region6 5 x y → ∀ i : ℕ, 6 ≤ i → i < 18 → (i:ℝ) ≤ s →
      s ≤ (i:ℝ)+1 → Certified s i 1 M R)
    (ht : 18 ≤ s → R < M) : R < M := by
  rcases le_total s 5 with h|h
  · obtain ⟨u,hu,he⟩ := cells6 x y (m4 h).1 (m4 h).2
    exact halves hs (by linarith) (p4 u hu he _ (.inl rfl))
      (fun a b => p4 u hu he _ (.inr rfl) a (by linarith))
  rcases le_total s 6 with k|k
  · obtain ⟨a,b⟩ := m5 h k
    have e : ∃ u : ℕ, (u = 4 ∨ u = 6) ∧ region6 u x y := by
      by_cases z : 365 ≤ x ∧ 326 ≤ y
      · exact ⟨4,.inl rfl,z⟩
      exact ⟨6,.inr rfl,a,b,z⟩
    obtain ⟨u,hu,he⟩ := e
    exact halves h (by linarith) (p5 u hu he _ (.inl rfl))
      (fun v w => p5 u hu he _ (.inr rfl) v (by linarith))
  rcases lt_or_ge s 18 with l|l
  · obtain ⟨i,hi,hu,a,b⟩ := grid s 6 (by norm_num; exact k) l
    exact strict (p6 (m6 k) i hi hu a b) a b zero_lt_one
  exact ht l
end E6RayTransfer

#print axioms E6RayTransfer.localSix
#print axioms E6RayTransfer.laterWeights
#print axioms E6RayTransfer.ray
