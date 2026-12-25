import PoissonMaster.Wall
namespace PoissonMaster
open Finset
noncomputable section
set_option maxHeartbeats 600000

theorem shiftSupport {ι : Type*} [Fintype ι] (l u s : ι → ℝ) (ordered : ∀ i, l i ≤ u i) :
    (∀ i j, ∀ x ∈ Set.Icc (l i) (u i), ∀ y ∈ Set.Icc (l j) (u j),
      s i+s j+|x-y| ≤ 2) ↔
    ∃ z : ℝ, ∀ i, Set.Icc (l i-z) (u i-z) ⊆ Set.Icc (-(1-s i)) (1-s i) := by
  constructor
  · intro h
    cases isEmpty_or_nonempty ι with
    | inl _ => exact ⟨0,fun i => isEmptyElim i⟩
    | inr _ =>
      obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => u i+s i-1) univ_nonempty
      refine ⟨u i+s i-1, ?_⟩
      intro j x hx
      have h' := h i j (u i) ⟨ordered i,le_rfl⟩ (l j) ⟨le_rfl,ordered j⟩
      exact ⟨by linarith [hx.1, le_abs_self (u i-l j)], by linarith [hx.2, hi j (mem_univ j)]⟩
  · rintro ⟨z,hz⟩ i j x hx y hy
    have h1 := hz i (show x-z ∈ Set.Icc (l i-z) (u i-z) from
      ⟨sub_le_sub_right hx.1 _,sub_le_sub_right hx.2 _⟩)
    have h2 := hz j (show y-z ∈ Set.Icc (l j-z) (u j-z) from
      ⟨sub_le_sub_right hy.1 _,sub_le_sub_right hy.2 _⟩)
    rw [← le_sub_iff_add_le', abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

def hermite (n : ℕ) (μ σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then μ else
    if i.val+1 = j.val ∨ j.val+1 = i.val then σ*Real.sqrt (max i.val j.val : ℕ) else 0

theorem hermiteSymm (n : ℕ) (μ σ : ℝ) : (hermite n μ σ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hermite, max_comm j.val i.val, or_comm, eq_comm (a := j)]

theorem hermiteFloor (n : ℕ) (μ σ eig : ℝ) (hs : 0 ≤ σ)
    (eigen : Module.End.HasEigenvalue (Matrix.toLin' (hermite n μ σ)) eig) :
    μ - 2 * Real.sqrt (n-1 : ℕ) * σ ≤ eig := by
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball eigen
  rw [mem_closedBall_iff_norm', Real.norm_eq_abs,
    show hermite n μ σ i i = μ by simp [hermite]] at hi
  let S := (univ.erase i).filter (fun j => i.val+1 = j.val ∨ j.val+1 = i.val)
  have count : S.card ≤ 2 := by
    have sub : S.image Fin.val ⊆ {i.val+1,i.val-1} := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have h := (mem_filter.mp hk).2
      simp only [mem_insert, mem_singleton]
      omega
    have he := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective] at he
    exact he.trans (card_insert_le _ _ |>.trans (by simp))
  have bound : ∑ j ∈ univ.erase i, ‖hermite n μ σ i j‖ ≤
      2 * Real.sqrt (n-1 : ℕ) * σ := by
    have h2 : (S.card:ℝ) ≤ 2 := by exact_mod_cast count
    calc
      _ = ∑ j ∈ S, ‖hermite n μ σ i j‖ := by
        symm
        refine sum_subset (filter_subset _ _) ?_
        intro j hj hn
        have h : ¬(i.val+1 = j.val ∨ j.val+1 = i.val) :=
          fun p => hn (mem_filter.mpr ⟨hj,p⟩)
        simp [hermite,(mem_erase.mp hj).1.symm,h]
      _ ≤ ∑ _j ∈ S, σ * Real.sqrt (n-1 : ℕ) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨ne,he⟩ := mem_filter.mp hj
        simp only [hermite, ite_eq_right (mem_erase.mp ne).1.symm, ite_eq_left he,
          Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ σ * Real.sqrt (max i.val j.val : ℕ))]
        gcongr
        omega
      _ = (S.card:ℝ) * (σ * Real.sqrt (n-1 : ℕ)) := by simp
      _ ≤ 2 * (σ * Real.sqrt (n-1 : ℕ)) := by gcongr
      _ = _ := by ring
  linarith only [hi, bound, le_abs_self (μ-eig)]

theorem wallReciprocal (k : ℝ) (hk : 0 < k) : 1/wall k = k+wall k/2 := by
  simpa using (budget k 0 hk).symm

theorem scalarSO (D : ℝ) (h : 3 ≤ D) :
    3 < D/wall 2 + 1/2 - 2*Real.sqrt D := by
  have hc := (wallRoot 2 (by norm_num)).1
  have he := Real.sq_sqrt (show 0 ≤ D by linarith)
  rw [div_eq_mul_one_div D,wallReciprocal 2 (by norm_num)]
  nlinarith only [he,h,sq_nonneg (Real.sqrt D-2),mul_pos hc (show 0 < D by linarith)]

theorem scalarSOSecond :
    2/wall 2+1/2-2*Real.sqrt 2 < 3 ∧ 3 < 2/wall 2+1/2-Real.sqrt 2 := by
  obtain ⟨hc,he⟩ := wallRoot 2 (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have ht := Real.sqrt_nonneg 2
  rw [div_eq_mul_one_div 2,wallReciprocal 2 (by norm_num)]
  constructor <;> nlinarith only [hc,he,hs,ht]

theorem scalarUSp (D : ℝ) (h : 2 ≤ D) :
    2 < D/wall (5/2) - 1/2 - 2*Real.sqrt D := by
  obtain ⟨hc,he⟩ := wallRoot (5/2) (by norm_num)
  have low : 9/25 < wall (5/2) := by nlinarith only [hc,he]
  have hs := Real.sq_sqrt (show 0 ≤ D by linarith)
  rw [div_eq_mul_one_div D,wallReciprocal (5/2) (by norm_num)]
  linarith only [hs,sq_nonneg (Real.sqrt D-7/5),h,
    mul_lt_mul_of_pos_right low (show 0 < D by linarith)]

theorem pairedTest (a M k integralSq : ℝ) (h : integralSq ≤ a*M^2)
    (regime : (k=2 ∧ a ≤ 9/40) ∨ (k=5/2 ∧ a ≤ 3/16)) :
    (1-2*a)*M^2-2*k*M+k^2+2*k ≤ (M-k)^2+2*k-2*integralSq ∧
    0 < (1-2*a)*M^2-2*k*M+k^2+2*k := by
  refine ⟨by linarith,?_⟩
  rcases regime with ⟨rfl,ha⟩|⟨rfl,ha⟩
  · linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg M), sq_nonneg (11*M-40)]
  · linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg M), sq_nonneg (M-4)]

end
end PoissonMaster
