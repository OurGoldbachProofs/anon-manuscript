import CondensedFrontier.JointEstimate

/-! Compression with bounded column correlations. The same sketch can be
read by a sparse output or by a dense pair of linear forms. -/
noncomputable section
namespace CondensedFrontier.Joint
open Finset
variable {I J B : Type*} [Fintype I] [Fintype J]

def encoded (w : I → J → ℝ) (v : I → ℝ) : J → ℝ := ∑ i, v i • w i

lemma reading (w : I → J → ℝ) (v : I → ℝ) (u : J → ℝ) :
    u ⬝ᵥ encoded w v = (fun i => u ⬝ᵥ w i) ⬝ᵥ v := by
  rw [encoded,dotProduct_sum,dotProduct_comm (fun i => u ⬝ᵥ w i)]
  simp only [dotProduct_smul,smul_eq_mul]
  rfl

lemma coherence (w : I → J → ℝ) (v : I → ℝ) (i : I) {μ : ℝ} (hm : 0 ≤ μ)
    (hd : w i ⬝ᵥ w i = 1) (ho : ∀ j, i ≠ j → |w i ⬝ᵥ w j| ≤ μ) :
    |v i| ≤ |w i ⬝ᵥ encoded w v| + μ * ∑ j, |v j| := by
  classical
  have hv : (∑ j, if i = j then v j else 0) = v i := by simp
  have hx : |v i - w i ⬝ᵥ encoded w v| ≤ μ * ∑ j, |v j| := by
    rw [encoded,dotProduct_sum,← hv,← sum_sub_distrib,Finset.mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [dotProduct_smul,smul_eq_mul]
    by_cases h : i = j
    · subst j
      simpa [hd] using mul_nonneg hm (abs_nonneg (v i))
    · rw [ite_eq_right h,zero_sub,abs_neg,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (ho j h) (abs_nonneg _)
  linarith only [hx,abs_sub_abs_le_abs_sub (v i) (w i ⬝ᵥ encoded w v)]

theorem compression (s : Finset B) (w : B → I → J → ℝ)
    (v : B → I → ℝ) (i : B → I) {μ a : ℝ} (hm : 0 ≤ μ) (ha : 0 ≤ a)
    (hd : ∀ b ∈ s, w b (i b) ⬝ᵥ w b (i b) = 1)
    (ho : ∀ b ∈ s, ∀ j, i b ≠ j → |w b (i b) ⬝ᵥ w b j| ≤ μ)
    (hv : ∀ b ∈ s, a + μ * ∑ j, |v b j| ≤ |v b (i b)|) :
    s.card * a^2 ≤ ∑ b ∈ s, energy (encoded (w b) (v b)) := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro b hb
  let u := w b (i b)
  let z := encoded (w b) (v b)
  have he : energy u = 1 := by simpa [energy,u,sq,dotProduct] using hd b hb
  have ht : a ≤ |u ⬝ᵥ z| :=
    le_of_add_le_add_right ((hv b hb).trans
      (coherence _ _ _ hm (hd b hb) (ho b hb)))
  have hc : (u ⬝ᵥ z)^2 ≤ energy u * energy z := sum_mul_sq_le_sq_mul_sq univ u z
  rw [he,one_mul] at hc
  exact (pow_le_pow_left₀ ha ht 2).trans (by rw [sq_abs]; exact hc)

-- Logarithms of block length, relative rank, original and encoded one-norms.
theorem seven_eighths (b r s z : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hf : s + r ≤ (6/7 - 1/2)*b)
    (hz : z ≤ (2*(6/7)+1/2)*s + r - b/2) :
    r ≤ b/2 ∧ 2*(6/7)*z + r ≤ b/2 - b/686 := by
  constructor <;> linarith

theorem full_power (b s z : ℝ)
    (hs : s ≤ (1-5/8)*b) (hz : z ≤ (2+1/2)*s - 5/8*b) :
    2*z ≤ 5/8*b := by
  linarith

end CondensedFrontier.Joint
