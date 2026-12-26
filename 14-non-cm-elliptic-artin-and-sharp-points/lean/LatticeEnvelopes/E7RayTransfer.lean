import PowerCover
import ShellStability
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section

namespace E7RayTransfer
open PowerCover Finset

theorem sixth (x : ℝ) (h : -0.09 ≤ x) : 1-6*x+21*x^2-56*x^3 ≤ ((1+x)^6)⁻¹ := by
  have p : 0 < 1+x := by linarith
  rw [← one_div,le_div_iff₀ (by positivity : 0 < (1+x)^6)]
  have e : 0 ≤ 126+504*x+840*x^2+720*x^3+315*x^4+56*x^5 := by
    have a : 0 ≤ 126+504*x := by linarith
    have b : 0 ≤ 840+720*x := by linarith
    have c : 0 ≤ 315+56*x := by linarith
    linarith only [a,mul_nonneg b (sq_nonneg x),mul_nonneg c (show 0 ≤ x^4 by positivity)]
  linarith only [mul_nonneg e (show 0 ≤ x^4 by positivity)]

theorem shell {ι : Type} (S : Finset ι) (x : ι → ℝ) (r D : ℝ)
    (hr : 0 < r) (hn : 0 < S.card) (hd : D ≤ 1+0.48*r)
    (hz : ∑ i ∈ S, x i = 0) (hv : ∑ i ∈ S, x i^2 = S.card*(2*r/63))
    (hx : ∀ i ∈ S, |x i| ≤ 0.09) :
    S.card*(D+0.01*r) < ∑ i ∈ S, ((1+x i)^6)⁻¹ := by
  have b (i : ι) (hi : i ∈ S) : 1-6*x i+15.96*x i^2 ≤ ((1+x i)^6)⁻¹ := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hx i hi)
    linarith only [sixth (x i) hl,mul_le_mul_of_nonneg_right hu (sq_nonneg (x i))]
  have k := sum_le_sum b
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,← mul_sum,hz,hv,mul_zero,sub_zero,mul_one] at k
  apply lt_of_lt_of_le _ k
  have c : 0 < (S.card:ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_left hd c.le,mul_pos c hr]

theorem ray (s x y M R : ℝ) (hs : 6 ≤ s) (hx : 275 ≤ x) (hy : 5 ≤ y)
    (p6 : ∀ u, u < 3 → region7 u x y → ∀ k : ℝ, (k = 6 ∨ k = 6+1/2) →
      k ≤ s → s ≤ k+1/2 → Certified s k (1/2) M R)
    (p7 : region7 3 x y → ∀ i : ℕ, 7 ≤ i → i < 18 → (i:ℝ) ≤ s →
      s ≤ (i:ℝ)+1 → Certified s i 1 M R)
    (ht : 18 ≤ s → R < M) : R < M := by
  rcases le_total s 7 with h|h
  · obtain ⟨u,hu,he⟩ := cells7 x y hx hy
    exact halves hs (by linarith) (p6 u hu he _ (.inl rfl))
      (fun a b => p6 u hu he _ (.inr rfl) a (by linarith))
  rcases lt_or_ge s 18 with l|l
  · obtain ⟨i,hi,hu,a,b⟩ := grid s 7 (by norm_num; exact h) l
    exact strict (p7 ⟨hx,hy⟩ i hi hu a b) a b zero_lt_one
  exact ht l
end E7RayTransfer

#print axioms E7RayTransfer.sixth
#print axioms E7RayTransfer.shell
#print axioms E7RayTransfer.ray
