import CondensedCrown.JointContract

/-! Descending elimination with a bounded total variation of the weights. -/

noncomputable section
namespace CondensedCrown.Joint
open Finset

variable {p : ℕ → ℕ → ℝ}

lemma transform_bound (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1)
    (w : ℕ → ℝ) (s : Finset ℕ) (k : ℕ) :
    |∑ u ∈ s, w u * p k u| ≤ ∑ u ∈ s, |w u| := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun u _ => ?_
  rw [abs_mul, abs_of_nonneg (hp k u).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hp k u).2

lemma descend (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1)
    (hd : ∀ i, 1/2 ≤ p i i) (hz : ∀ i j, j < i → p i j = 0)
    (t a c : ℕ) (h : c+1 ≤ a+t) :
    ∃ w : ℕ → ℝ, (∀ u, u ∉ Icc a c → w u = 0) ∧
      1 + ∑ u ∈ Icc a c, |w u| ≤ 3^t ∧
      ∀ i, a ≤ i → i ≤ c → ∑ u ∈ Icc a c, w u * p i u = 1 := by
  induction t generalizing a with
  | zero =>
    exact ⟨fun _ => 0, fun _ _ => rfl, by simp, fun i hi hi' => by omega⟩
  | succ t ih =>
    by_cases ha : a ≤ c
    · obtain ⟨v,hs,hm,hv⟩ := ih (a+1) (by omega)
      let S := ∑ u ∈ Icc (a+1) c, v u * p a u
      let x := (1-S) / p a a
      let w := fun u => if u = a then x else v u
      have hd' : 0 < p a a := by linarith only [hd a]
      have hx : |x| ≤ 2*3^t := by
        have ht : |S| ≤ ∑ u ∈ Icc (a+1) c, |v u| := transform_bound hp v _ _
        have hr := abs_sub (1:ℝ) S
        rw [abs_one] at hr
        unfold x
        rw [abs_div, abs_of_pos hd', div_le_iff₀ hd']
        linarith only [ht,hr,hm,mul_le_mul_of_nonneg_left (hd a)
          (by positivity : (0:ℝ) ≤ 2*3^t)]
      have hI : Icc a c = insert a (Icc (a+1) c) := by
        ext i
        simp only [mem_insert, mem_Icc]
        omega
      have hn : a ∉ Icc (a+1) c := by simp
      have hsum (f : ℕ → ℝ → ℝ) : ∑ u ∈ Icc a c, f u (w u) =
          f a x + ∑ u ∈ Icc (a+1) c, f u (v u) := by
        rw [hI,sum_insert hn]
        congr 1
        · simp [w]
        exact sum_congr rfl fun u hu => by
          have hu' := mem_Icc.mp hu
          simp [w,show u ≠ a by omega]
      refine ⟨w,?_,?_,?_⟩
      · intro u hu
        rw [hI,mem_insert,not_or] at hu
        simp [w,hu.1,hs u hu.2]
      · rw [hsum (fun _ r => |r|),pow_succ]
        linarith only [hx,hm]
      intro i hi hi'
      rw [hsum (fun u r => r*p i u)]
      rcases hi.eq_or_lt with rfl|hl
      · change x * p a a + S = 1
        rw [show x * p a a = 1-S from div_mul_cancel₀ _ hd'.ne']
        ring
      rw [hz i a hl,mul_zero,zero_add,hv i hl hi']
    exact ⟨fun _ => 0, fun _ _ => rfl, by
      simpa using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := t+1)),
      fun i hi hi' => by omega⟩

end CondensedCrown.Joint
