import AlgebraicLifting.HStar.CapRows

/-! Bounds and supporting functionals for the unperturbed cap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar.Cap

open Finset Filter Topology Function AlgebraicLifting.Convex AlgebraicLifting.LogConcave AlgebraicLifting.LogConcave.Fan
open scoped Pointwise

variable {d : ℕ} {α : Type} {v : α → Fin d → ℝ} {o : α}

theorem cross_inside (ho : v o ∈ interior (convexHull ℝ (Set.range v))) (j : Fin d) :
    ∃ t : ℝ, 0 < t ∧
      v o + t • Pi.single j 1 ∈ convexHull ℝ (Set.range v) ∧
      v o - t • Pi.single j 1 ∈ convexHull ℝ (Set.range v) := by
  have hp : Continuous (fun t : ℝ => v o + t • Pi.single j (1 : ℝ)) := by fun_prop
  have hn : Continuous (fun t : ℝ => v o - t • Pi.single j (1 : ℝ)) := by fun_prop
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), v o + t • Pi.single j 1 ∈ convexHull ℝ (Set.range v) :=
    hp.continuousWithinAt.preimage_mem_nhdsWithin (mem_interior_iff_mem_nhds.mp (by simpa))
  have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), v o - t • Pi.single j 1 ∈ convexHull ℝ (Set.range v) :=
    hn.continuousWithinAt.preimage_mem_nhdsWithin (mem_interior_iff_mem_nhds.mp (by simpa))
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (h₁.and h₂)).exists

/-- Testing an affine minorant at opposite neighbours of the centre bounds its slopes. -/
theorem flat_compact (ho : v o ∈ interior (convexHull ℝ (Set.range v))) :
    IsCompact (region (capRows v o) 1) := by
  choose t ht hp hn using cross_inside ho
  let u := pack 1 (fun j => 2 / t j)
  apply (isCompact_Icc (a := -u) (b := u)).of_isClosed_subset (region_closed _ _)
  intro x hx
  have hu (i) : normal (v o) (v i) x ≤ 1 := hx (some i)
  have hx0 : -x 0 ≤ 1 := hx none
  have hm : x 0 ≤ 1 := by simpa [normal_self] using hu o
  have h (k : Fin (d+1)) : -u k ≤ x k ∧ x k ≤ u k := by
    cases k using Fin.cases with
    | zero =>
      simp only [u,pack,Fin.cons_zero]
      exact ⟨neg_le.mp hx0,hm⟩
    | succ j =>
      have h₁ := upper_hull hu _ (hp j)
      have h₂ := upper_hull hu _ (hn j)
      rw [eval_normal,add_sub_cancel_left,smul_dotProduct,smul_eq_mul,
        single_one_dotProduct,Fin.tail] at h₁
      rw [eval_normal,sub_right_comm,sub_self,zero_sub,neg_dotProduct,
        smul_dotProduct,smul_eq_mul,single_one_dotProduct,Fin.tail] at h₂
      simp only [u,pack,Fin.cons_succ,← neg_div]
      constructor
      · rw [div_le_iff₀ (ht j)]
        linarith
      rw [le_div_iff₀ (ht j)]
      linarith
  exact ⟨fun k => (h k).1,fun k => (h k).2⟩

/-- A boundary point has an affine minorant at height one, strict at every
interior point, whose value at the centre is zero. -/
theorem boundary_support (ho : v o ∈ interior (convexHull ℝ (Set.range v)))
    {i : α} (hi : v i ∉ interior (convexHull ℝ (Set.range v))) :
    ∃ x : V d, x 0 = 0 ∧ capRows v o (some i) x = 1 ∧
      (∀ j, capRows v o (some j) x ≤ 1) ∧
      ∀ j, v j ∈ interior (convexHull ℝ (Set.range v)) → capRows v o (some j) x < 1 := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ _).interior
    isOpen_interior hi
  have hp := sub_pos.mpr (hf _ ho)
  let t := (f (v i) - f (v o))⁻¹
  have ht : 0 < t := inv_pos.mpr hp
  obtain ⟨x,hx⟩ := affine_functional (v o) (t • f) (-(t * f (v o)))
  have he (w) : normal (v o) w x = t * (f w - f (v o)) := by
    rw [hx,smul_apply,smul_eq_mul,mul_sub,sub_eq_add_neg]
  have h1 : t * (f (v i) - f (v o)) = 1 := inv_mul_cancel₀ hp.ne'
  refine ⟨x,by simpa [normal_self] using he (v o),(he _).trans h1,?_,?_⟩
  · intro j
    rw [normal_some,he,← h1]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (upper_closed ho hf _ (subset_convexHull ℝ _ (Set.mem_range_self j))) _) ht.le
  intro j hj
  rw [normal_some,he,← h1]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (hf _ hj) _) ht

end AlgebraicLifting.HStar.Cap
