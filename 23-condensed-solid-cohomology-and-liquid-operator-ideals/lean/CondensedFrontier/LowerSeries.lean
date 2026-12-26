import CondensedFrontier.LowerSquare

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

open Finset Matrix

def Rep (M : Mat) (s b : ℝ) : Prop :=
  ∃ (x y : ℕ → Vec) (v : ℕ → ℝ),
    (∀ i j, HasSum (fun k => x k i * y k j) (M i j)) ∧
    HasSum v s ∧ (∀ k, 0 ≤ v k) ∧ (∀ k, v k ≤ b) ∧
    (∀ k, mass (vecMulVec (x k) (y k)) ≤ (v k)^3)

variable {M : Mat} {s b : ℝ}

lemma max_atom {v : ℕ → ℝ} (hs : HasSum v s) (hn : ∀ k, 0 ≤ v k) :
    ∃ i, ∀ j, v j ≤ v i := by
  by_cases h : ∀ j, v j ≤ 0
  · exact ⟨0, fun j => (h j).trans (hn _)⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hf := Filter.eventually_cofinite.mp
    (hs.summable.tendsto_cofinite_zero.eventually_lt_const hj)
  have ht : j ∈ hf.toFinset := hf.mem_toFinset.mpr (lt_irrefl _)
  obtain ⟨k,_,hk⟩ := exists_max_image hf.toFinset v ⟨_,ht⟩
  refine ⟨k, fun i => ?_⟩
  rcases lt_or_ge (v i) (v j) with hi|hi
  · exact hi.le.trans (hk j ht)
  exact hk i (hf.mem_toFinset.mpr (not_lt.mpr hi))

lemma extract (h : Rep M s b) :
    ∃ (X Y : Vec) (p : ℝ), 0 ≤ p ∧ p ≤ b ∧ mass (vecMulVec X Y) ≤ p^3 ∧
      Rep (M - vecMulVec X Y) (s-p) p := by
  obtain ⟨x,y,v,hs,ht,hn,hb,hm⟩ := h
  obtain ⟨i,hi⟩ := max_atom ht hn
  refine ⟨x i,y i,v i,hn i,hb i,hm i,
    (fun k => if k = i then 0 else x k),y,omitAt v i,?_,drop ht i,?_,?_,?_⟩
  · intro j l
    change HasSum _ (M j l - x i j * y i l)
    refine (drop (hs j l) i).congr_fun ?_
    intro k
    by_cases hk : k = i <;> simp [omitAt,hk]
  · intro k
    unfold omitAt
    split <;> simp [hn]
  · intro k
    unfold omitAt
    split
    · exact hn _
    · exact hi _
  · intro k
    by_cases hk : k = i
    · simp [hk,mass,omitAt]
    · simpa only [omitAt,ite_eq_right hk] using hm k

lemma rep_estimate (h : Rep M s b) : 0 ≤ s ∧ mass M ≤ b^2*s ∧ mass M ≤ s^3 := by
  obtain ⟨x,y,v,hs,ht,hn,hb,hm⟩ := h
  let σ (i j : I) : ℝ := if M i j < 0 then -1 else 1
  have hu : HasSum (fun k => ∑ i, ∑ j, σ i j * (x k i * y k j)) (mass M) := by
    have he (i j : I) : |M i j| = σ i j * M i j := by
      unfold σ
      split
      · rename_i hi
        rw [abs_of_neg hi,neg_one_mul]
      · rename_i hi
        rw [abs_of_nonneg (not_lt.mp hi),one_mul]
    simp only [mass,he]
    exact hasSum_sum (fun i _ => hasSum_sum fun j _ => (hs i j).mul_left _)
  have aux (z : ℝ) (hz : ∀ k, v k ≤ z) : mass M ≤ z^2*s := by
    refine hasSum_le (fun k => ?_) hu (ht.mul_left _)
    refine le_trans (b := mass (vecMulVec (x k) (y k))) ?_ ?_
    · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [vecMulVec_apply]
      unfold σ
      split
      · rw [neg_one_mul]
        exact neg_le_abs _
      · rw [one_mul]
        exact le_abs_self _
    · refine (hm k).trans ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn _) (hz _) 2) (hn _)
  refine ⟨ht.nonneg hn,aux b hb,?_⟩
  rw [pow_succ]
  exact aux s (fun k => (ht.summable.le_tsum k (fun j _ => hn j)).trans_eq ht.tsum_eq)

lemma residual_mass (M N : Mat) : mass M ≤ mass (M-N)+mass N := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simpa only [Matrix.sub_apply,sub_add_cancel] using abs_add_le ((M-N) i j) (N i j)

end CondensedFrontier.Lower
