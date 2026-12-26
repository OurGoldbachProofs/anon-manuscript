import AlgebraicLifting.LogConcave.FanEdges

/-! Positive eigenvectors of the support matrix and connectivity of the facet graph. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave.Fan

open Finset Filter Topology Function AlgebraicLifting.Convex
open scoped Pointwise

variable {n : ℕ} {ρ : Type}

open Matrix MixedVolume Facet

variable [Fintype ρ] {D : Chamber 2 ρ} {r : ρ → ℝ} {A : Matrix ρ ρ ℝ}

theorem eigen_positive {x : ρ → ℝ} {a : ℝ} (hx : x ≠ 0) (ha : 0 < a)
    (he : A *ᵥ x = a • x) : 0 < bilinear A x x := by
  rw [bilinear,he,dotProduct_smul,smul_eq_mul]
  apply mul_pos ha
  exact lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm fun h => hx (dotProduct_self_eq_zero.mp h))

/-- All real eigenvectors belonging to positive eigenvalues span at most a line. -/
theorem SupportMatrix.positive_eigenvectors (ha : SupportMatrix D r A) (hr : r ∈ D.C)
    {x y : ρ → ℝ} {a b : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h₁ : 0 < a) (h₂ : 0 < b)
    (h₃ : A *ᵥ x = a • x) (h₄ : A *ᵥ y = b • y) :
    a = b ∧ ∃ t : ℝ, x = t • y := by
  have px := eigen_positive hx h₁ h₃
  have py := eigen_positive hy h₂ h₄
  have hxy := (mul_pos px py).trans_le (ha.reverse_cs hr x px y)
  have he : a = b := by
    have hs := bilinear_symm ha.symmetric x y
    rw [bilinear,bilinear,h₃,h₄,dotProduct_smul,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,dotProduct_comm y x] at hs
    apply mul_right_cancel₀ _ hs.symm
    intro h
    rw [bilinear,h₄,dotProduct_smul,h,smul_zero] at hxy
    norm_num at hxy
  refine ⟨he,?_⟩
  subst b
  have hn : bilinear A r y ≠ 0 := fun h => py.not_ge (ha.hyperplane hr y h)
  let t := bilinear A r x / bilinear A r y
  refine ⟨t,sub_eq_zero.mp ?_⟩
  by_contra hz
  have hv : A *ᵥ (x - t • y) = a • (x - t • y) := by
    rw [mulVec_sub,mulVec_smul,h₃,h₄,smul_sub,smul_comm t a]
  exact (eigen_positive hz h₁ hv).not_ge (ha.hyperplane hr _ (by
    rw [bilinear_right,div_mul_cancel₀ _ hn,sub_self]))

theorem indicator_positive (hp : ∀ i, 0 < r i) (hw : ∀ i, 0 < (A *ᵥ r) i)
    (S : Set ρ) (hs : S.Nonempty) : 0 < bilinear A (S.indicator r) r := by
  classical
  obtain ⟨i,hi⟩ := hs
  unfold bilinear dotProduct
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
  · by_cases hj : j ∈ S
    · rw [Set.indicator_of_mem hj]
      exact (mul_pos (hp j) (hw j)).le
    simp [hj]
  rw [Set.indicator_of_mem hi]
  exact mul_pos (hp i) (hw i)

theorem SupportMatrix.cut (ha : SupportMatrix D r A) (hr : r ∈ D.C)
    (hw : ∀ i, 0 < (A *ᵥ r) i) (S : Set ρ) (hs : S.Nonempty) (ht : Sᶜ.Nonempty) :
    ∃ i ∈ S, ∃ j ∈ Sᶜ, 0 < A i j := by
  classical
  by_contra hn
  let x := S.indicator r
  let y := Sᶜ.indicator r
  have hx : x + y = r := by
    funext i
    by_cases hi : i ∈ S <;> simp [x,y,hi]
  have he : bilinear A x y = 0 := by
    unfold bilinear dotProduct
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ S
    · apply mul_eq_zero_of_right
      rw [mulVec,dotProduct]
      apply sum_eq_zero
      intro j _
      by_cases hj : j ∈ S
      · simp [y,hj]
      have hn' : A i j ≤ 0 := le_of_not_gt fun h => hn ⟨i,hi,j,hj,h⟩
      have he := le_antisymm hn' (ha.offdiag _ _ (by rintro rfl; contradiction))
      rw [he,zero_mul]
    simp [x,hi]
  have hp : 0 < bilinear A x x := by
    have h : 0 < bilinear A x r := indicator_positive (D.pos hr) hw S hs
    rw [← hx,bilinear,mulVec_add,dotProduct_add] at h
    unfold bilinear at he
    rwa [he,add_zero] at h
  have hq : 0 < bilinear A y y := by
    have h : 0 < bilinear A y r := indicator_positive (D.pos hr) hw Sᶜ ht
    have h' := (bilinear_symm ha.symmetric y x).trans he
    rw [← hx,bilinear,mulVec_add,dotProduct_add] at h
    unfold bilinear at h'
    rwa [h',zero_add] at h
  have h := (mul_pos hp hq).trans_le (ha.reverse_cs hr x hp y)
  rw [he] at h
  norm_num at h

/-- The facet adjacency graph crosses every nontrivial partition. -/
theorem facet_connected (hr : r ∈ D.C) (S : Set ρ) (hs : S.Nonempty) (ht : Sᶜ.Nonempty) :
    ∃ i ∈ S, ∃ j ∈ Sᶜ, meet D r i j := by
  classical
  choose e he using fun i => exists_facetCoordinates (D.L i) (D.nonzero ⟨r,hr⟩ i)
  obtain ⟨t,ht',hm⟩ := move_all hr
  have ha : SupportMatrix D r (areaMatrix D e r t) :=
    ⟨areaMatrix_symm he hr ht' hm,areaMatrix_offdiag he hr ht' hm,
      fun _ hh _ hk => areaMatrix_represents he hr ht' hm hh hk⟩
  have hw (i) : 0 < (areaMatrix D e r t *ᵥ r) i := by
    rw [area_mulVec he hr ht' hm hr,areaVector]
    obtain ⟨hu,hv⟩ := (Facet.body (he i) hr)
    apply mul_pos (facetFactor_pos _)
    have hv' : ![face D (e i) i r,face D (e i) i r] =
        (fun _ => face D (e i) i r) := by funext j; fin_cases j <;> rfl
    rw [hv',mixedVolume_unmixed _ hu.convex hu.ne]
    exact mul_pos (by positivity) hv
  obtain ⟨i,hi,j,hj,hp⟩ := ha.cut hr hw S hs ht
  exact ⟨i,hi,j,hj,(areaMatrix_adjacent he hr ht' hm
    (show i ≠ j from fun h => hj (h ▸ hi))).mp hp⟩

end AlgebraicLifting.LogConcave.Fan
