import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

open Matrix Module
variable {K I J : Type} [Field K] [Fintype J]

/-- A single rectangular rank-one direction. -/
def slide (A : Matrix I J K) (u : I → K) (v : J → K) (t : K) :=
  A + t • vecMulVec u v

theorem slide_apply (A : Matrix I J K) (u : I → K) (v x : J → K) (t : K) :
    (slide A u v t).mulVecLin x = A.mulVecLin x + (t * dotProduct v x) • u := by
  rw [slide, mulVecLin_add, LinearMap.add_apply, mulVecLin_apply (t • _),
    smul_mulVec, vecMulVec_mulVec, mul_smul]
  congr 2
  ext i
  exact mul_comm _ _

theorem slide_range (A : Matrix I J K) (u : I → K) (v : J → K) (t : K) :
    (slide A u v t).mulVecLin.range ≤
      A.mulVecLin.range ⊔ Submodule.span K {u} := by
  rintro _ ⟨x, rfl⟩
  rw [slide_apply]
  exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_singleton _)), rfl⟩

theorem slide_inside (A : Matrix I J K) (u : I → K) (v : J → K) (t : K)
    (hu : u ∈ A.mulVecLin.range) : (slide A u v t).rank ≤ A.rank := by
  exact Submodule.finrank_mono ((slide_range A u v t).trans
    (sup_le le_rfl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))))

theorem slide_kernel (A : Matrix I J K) (u : I → K) (v x : J → K) {t : K}
    (hu : u ∉ A.mulVecLin.range) (ht : t ≠ 0) :
    x ∈ (slide A u v t).mulVecLin.ker ↔ x ∈ A.mulVecLin.ker ∧ dotProduct v x = 0 := by
  rw [LinearMap.mem_ker, slide_apply, LinearMap.mem_ker]
  constructor
  · intro h
    have he : dotProduct v x = 0 := by
      by_contra hd
      apply hu
      apply (A.mulVecLin.range.smul_mem_iff (mul_ne_zero ht hd)).mp
      rw [eq_neg_of_add_eq_zero_right h]
      exact Submodule.neg_mem _ ⟨x, rfl⟩
    simpa [he] using h
  · rintro ⟨h, e⟩
    simp [h, e]

theorem rank_anti_kernel {A B : Matrix I J K}
    (h : B.mulVecLin.ker ≤ A.mulVecLin.ker) : A.rank ≤ B.rank := by
  have ha := A.mulVecLin.finrank_range_add_finrank_ker
  have hb := B.mulVecLin.finrank_range_add_finrank_ker
  have hk := Submodule.finrank_mono h
  unfold Matrix.rank
  omega

/-- Exact pivot criterion, including both zero-size boundaries. -/
theorem rank_jump_iff [Fintype I] (A : Matrix I J K) (u : I → K) (v : J → K) (t : K) :
    (slide A u v t).rank = A.rank + 1 ↔
      t ≠ 0 ∧ u ∉ A.mulVecLin.range ∧
      ∃ x ∈ A.mulVecLin.ker, dotProduct v x ≠ 0 := by
  constructor
  · intro hj
    have ht : t ≠ 0 := by
      rintro rfl
      simp [slide] at hj
    have hu : u ∉ A.mulVecLin.range := fun h =>
      Nat.not_succ_le_self _ (hj ▸ slide_inside A u v t h)
    refine ⟨ht, hu, ?_⟩
    by_contra! hn
    have hle : (slide A u v t).rank ≤ A.rank :=
      rank_anti_kernel fun x hx => (slide_kernel A u v x hu ht).mpr ⟨hx, hn x hx⟩
    omega
  · rintro ⟨ht, hu, x, hx, hv⟩
    have hlt : (slide A u v t).mulVecLin.ker < A.mulVecLin.ker :=
      lt_of_le_not_ge (fun y hy => ((slide_kernel A u v y hu ht).mp hy).1)
        (fun h => hv ((slide_kernel A u v x hu ht).mp (h hx)).2)
    have hlo := Submodule.finrank_lt_finrank_of_lt hlt
    have hhi := Submodule.finrank_mono (slide_range A u v t)
    rw [Submodule.finrank_sup_span_singleton hu] at hhi
    have ha := A.mulVecLin.finrank_range_add_finrank_ker
    have hb := (slide A u v t).mulVecLin.finrank_range_add_finrank_ker
    unfold Matrix.rank
    omega

omit [Fintype J] in
theorem slide_shift (A : Matrix I J K) (u : I → K) (v : J → K) (x y : K) :
    slide (slide A u v x) u v (y - x) = slide A u v y := by
  simp only [slide, add_assoc, ← add_smul, add_sub_cancel]

/-- Every two distinct specializations dominate every extension-field value. -/
theorem two_values (A : Matrix I J K) (u : I → K) (v : J → K)
    {x y : K} (hxy : x ≠ y) (z : K) :
    (slide A u v z).rank ≤ max (slide A u v x).rank (slide A u v y).rank := by
  by_cases hu : u ∈ (slide A u v x).mulVecLin.range
  · have h := slide_inside _ u v (z-x) hu
    rw [slide_shift] at h
    exact h.trans (le_max_left _ _)
  · apply le_max_of_le_right
    rw [← slide_shift A u v x z, ← slide_shift A u v x y]
    apply rank_anti_kernel
    intro w hw
    obtain ⟨ha,hv⟩ := (slide_kernel _ u v w hu (sub_ne_zero.mpr hxy.symm)).mp hw
    rw [LinearMap.mem_ker, slide_apply, LinearMap.mem_ker.mp ha, hv]
    simp

end OddPrimeSelmerLifting
