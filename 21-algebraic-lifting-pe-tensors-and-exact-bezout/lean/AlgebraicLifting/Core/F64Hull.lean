import AlgebraicLifting.Core.F64Polynomial

/-! Newton polygons of the two interpolated rows. -/

noncomputable section
namespace AlgebraicLifting.Core.F64
open Set
open scoped Pointwise

def square (a b : ℝ) := Icc a b ×ˢ Icc a b

def pentagon : Set (ℝ × ℝ) := square 0 44 ∩ {p | p.1 + p.2 ≤ 86}

def newton (P : MvPolynomial (Fin 2) K) :=
  convexHull ℝ ((fun e : Fin 2 →₀ ℕ => ((e 0 : ℝ), (e 1 : ℝ))) '' (P.support : Set _))

theorem convex_pentagon : Convex ℝ pentagon := by
  have hl : IsLinearMap ℝ (fun p : ℝ × ℝ => p.1 + p.2) :=
    ((LinearMap.fst ℝ ℝ ℝ) + LinearMap.snd ℝ ℝ ℝ).isLinear
  exact ((convex_Icc _ _).prod (convex_Icc _ _)).inter (convex_halfSpace_le hl 86)

theorem pentagon_min {S : Set (ℝ × ℝ)} (h : Convex ℝ S) (h₀ : (0, 0) ∈ S)
    (h₁ : (44, 0) ∈ S) (h₂ : (44, 42) ∈ S) (h₃ : (42, 44) ∈ S) (h₄ : (0, 44) ∈ S) :
    pentagon ⊆ S := by
  rintro ⟨x,y⟩ ⟨⟨⟨hx,hx'⟩,hy,hy'⟩,hs⟩
  change x + y ≤ 86 at hs
  change 0 ≤ x at hx
  change x ≤ 44 at hx'
  change 0 ≤ y at hy
  change y ≤ 44 at hy'
  have base : (x, 0) ∈ S := by
    have hz := h.add_smul_sub_mem h₀ h₁ (t := x / 44) (by constructor <;> linarith)
    convert hz using 1
    ext <;> simp
  have slice (c : ℝ) (hc : 0 < c) (hyc : y ≤ c) (ht : (x, c) ∈ S) : (x,y) ∈ S := by
    have hz := h.add_smul_sub_mem base ht
      (t := y / c) ⟨div_nonneg hy hc.le, (div_le_one hc).mpr hyc⟩
    convert hz using 1
    ext <;> simp [div_mul_cancel₀ _ hc.ne']
  by_cases hle : x ≤ 42
  · refine slice 44 (by norm_num) hy' ?_
    have hz := h.add_smul_sub_mem h₄ h₃ (t := x / 42) (by constructor <;> linarith)
    convert hz using 1
    ext <;> simp
  refine slice (86-x) (by linarith) (by linarith) ?_
  have hz := h.add_smul_sub_mem h₃ h₂ (t := (x - 42) / 2) (by constructor <;> linarith)
  convert hz using 1
  ext <;> simp <;> ring

theorem hull_minkowski :
    pentagon = square 0 42 + {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 2} := by
  apply Subset.antisymm
  · apply pentagon_min
    · apply Convex.add ((convex_Icc _ _).prod (convex_Icc _ _))
      have hl : IsLinearMap ℝ (fun p : ℝ × ℝ => p.1 + p.2) :=
        ((LinearMap.fst ℝ ℝ ℝ) + LinearMap.snd ℝ ℝ ℝ).isLinear
      exact (convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 0).inter
        ((convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0).inter (convex_halfSpace_le hl 2))
    · exact ⟨(0,0), by norm_num [square], (0,0), by norm_num, by ext <;> norm_num⟩
    · exact ⟨(42,0), by norm_num [square], (2,0), by norm_num, by ext <;> norm_num⟩
    · exact ⟨(42,42), by norm_num [square], (2,0), by norm_num, by ext <;> norm_num⟩
    · exact ⟨(42,42), by norm_num [square], (0,2), by norm_num, by ext <;> norm_num⟩
    · exact ⟨(0,42), by norm_num [square], (0,2), by norm_num, by ext <;> norm_num⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  simp only [pentagon, square, Prod.fst_add, Prod.snd_add, mem_inter_iff, mem_prod,
    mem_ofPred, mem_Icc] at hx hy ⊢
  grind

theorem support_pair (a b : Fin 2) (hab : a ≠ b) (x y : ℕ) :
    (∃ e ∈ (poly a b).support, e 0 = x ∧ e 1 = y) ↔
    ∃ i : Terms, ex i = x ∧ ey i = y ∧ a = 0 ∨ ex i = y ∧ ey i = x ∧ a = 1 := by
  rw [poly_support _ _ hab]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
  have h : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [power, and_comm]

theorem newton_eq (a b : Fin 2) (hab : a ≠ b) : newton (poly a b) = pentagon := by
  apply Subset.antisymm
  · apply convexHull_min _ convex_pentagon
    rintro _ ⟨e, he, rfl⟩
    have hx : e 0 ≤ 44 ∧ e 1 ≤ 44 ∧ e 0 + e 1 ≤ 86 := by
      obtain ⟨i, hi⟩ := (support_pair a b hab (e 0) (e 1)).mp ⟨e,he,rfl,rfl⟩
      have := hull_bounds i
      omega
    simp only [pentagon, square, mem_inter_iff, mem_ofPred, mem_prod, mem_Icc]
    exact ⟨⟨⟨by positivity, by exact_mod_cast hx.1⟩, by positivity, by exact_mod_cast hx.2.1⟩,
      by exact_mod_cast hx.2.2⟩
  have vertex (x y : ℕ)
      (hxy : (x, y) ∈ [(0,0), (44,0), (44,42), (42,44), (0,44)])
      (hyx : (y, x) ∈ [(0,0), (44,0), (44,42), (42,44), (0,44)]) :
      ((x : ℝ), (y : ℝ)) ∈ newton (poly a b) := by
    have h : ∃ e ∈ (poly a b).support, e 0 = x ∧ e 1 = y := by
      rw [support_pair _ _ hab]
      by_cases ha : a = 0
      · obtain ⟨i,hi⟩ := hull_vertices (x,y) hxy
        exact ⟨i,Or.inl ⟨(Prod.mk.inj hi).1,(Prod.mk.inj hi).2,ha⟩⟩
      · obtain ⟨i,hi⟩ := hull_vertices (y,x) hyx
        exact ⟨i,Or.inr ⟨(Prod.mk.inj hi).1,(Prod.mk.inj hi).2,by omega⟩⟩
    obtain ⟨e,he,rfl,rfl⟩ := h
    exact subset_convexHull ℝ _ ⟨e,he,rfl⟩
  apply pentagon_min (convex_convexHull ℝ _)
  · simpa [newton] using vertex 0 0 (by decide) (by decide)
  · simpa [newton] using vertex 44 0 (by decide) (by decide)
  · simpa [newton] using vertex 44 42 (by decide) (by decide)
  · simpa [newton] using vertex 42 44 (by decide) (by decide)
  · simpa [newton] using vertex 0 44 (by decide) (by decide)

end AlgebraicLifting.Core.F64
