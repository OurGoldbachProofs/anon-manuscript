import AlgebraicLifting.HStar.TileRows

/-! Ordering the vertices by a generic functional. A prescribed set of
tight rows determines a face, with a unique highest vertex. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open AlgebraicLifting.LogConcave LogConcave.Fan

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {d : ℕ} {α : Type}

namespace Cap
variable {v : α → Fin d → ℝ} {o : α} [Fintype α] [DecidableEq α]
variable {B : Cap v o} {q : U d}


def downward (B : Cap v o) (q : U d) :=
  ∀ x ∈ (B.D.K B.h).extremePoints ℝ, B.D.L none x = B.h none → q (B.dualRow x none) < 0

theorem negative_iff (B : Cap v o) (q : U d) (x : V d) (i : Option α) :
    i ∈ B.negative q x ↔ i ∈ active B.D.L B.h x ∧ q (B.dualRow x i) < 0 := by
  classical
  simp [negative]

theorem improve {x : V d} (hx : x ∈ (B.D.K B.h).extremePoints ℝ)
    {i : Option α} (hn : q (B.dualRow x i) < 0) :
    ∃ y ∈ B.D.K B.h, q x < q y ∧
      ∀ j ∈ active B.D.L B.h x, j ≠ i → j ∈ active B.D.L B.h y := by
  let z := -B.dualRow x i
  have h (j) (hj : j ∈ active B.D.L B.h x) : B.D.L j z ≤ 0 := by
    unfold z
    rw [map_neg, B.dual_delta hx hj]
    split <;> simp
  obtain ⟨t,ht,hy⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (feasible_direction hx.1 z h)).exists
  refine ⟨_,hy,?_,?_⟩
  · rw [map_add, map_smul, smul_eq_mul]
    exact lt_add_of_pos_right _ (mul_pos ht (by unfold z; rw [map_neg]; linarith only [hn]))
  intro j hj hji
  change B.D.L j _ = _
  unfold z
  rw [map_add, map_smul, map_neg, B.dual_delta hx hj, ite_eq_right hji, neg_zero, smul_zero, add_zero]
  exact hj

theorem maximize (hd : B.downward q) (s : Finset (Option α)) (hs : none ∉ s)
    (hne : ∃ x ∈ B.D.K B.h, ∀ i ∈ s, i ∈ active B.D.L B.h x) :
    ∃ x ∈ B.roof, (∀ i ∈ s, i ∈ active B.D.L B.h x) ∧ B.negative q x ⊆ s := by
  obtain ⟨w,hw,ht⟩ := hne
  let S := {x ∈ B.D.K B.h | ∀ i ∈ s, i ∈ active B.D.L B.h x}
  have he : IsExposed ℝ (B.D.K B.h) S := by
    intro _
    refine ⟨LinearMap.toContinuousLinearMap (∑ i ∈ s, B.D.L i), ?_⟩
    ext x
    change (_ ∧ _) ↔ (_ ∧ ∀ z ∈ B.D.K B.h, (∑ i ∈ s, B.D.L i) z ≤ (∑ i ∈ s, B.D.L i) x)
    simp only [LinearMap.sum_apply]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨h, fun z hz => sum_le_sum fun i hi => (hz i).trans (Eq.ge (h' i hi))⟩
    rintro ⟨h,h'⟩
    refine ⟨h, fun i hi => ?_⟩
    have e : (∑ i ∈ s, B.D.L i x) = ∑ i ∈ s, B.D.L i w :=
      le_antisymm (sum_le_sum fun j hj => (h j).trans (Eq.ge (ht j hj))) (h' w hw)
    exact ((sum_eq_sum_iff_of_le (fun j hj => (h j).trans (Eq.ge (ht j hj)))).mp e i hi).trans
      (ht i hi)
  obtain ⟨x,hx,hq⟩ := extreme_max (he.isCompact (B.D.body B.mem).compact) ⟨w,hw,ht⟩ q
  have hx' := he.isExtreme.extremePoints_subset_extremePoints hx
  have neg (i) (hi : q (B.dualRow x i) < 0) : i ∈ s := by
    by_contra hn
    obtain ⟨y,hy,hlt,hact⟩ := improve hx' hi
    exact hlt.not_ge (hq _ ⟨hy,fun j hj =>
      hact j (hx.1.2 j hj) (by rintro rfl; contradiction)⟩)
  exact ⟨x, (B.mem_roof x).mpr ⟨hx',fun h => hs (neg _ (hd _ hx' h))⟩,hx.1.2,
    fun i hi => neg _ ((B.negative_iff _ _ _).mp hi).2⟩

theorem lower_vertex (ht : B.transverse q) {x y : V d} (hx : x ∈ B.roof)
    (hy : y ∈ B.D.K B.h) (h : ∀ i ∈ B.negative q x, i ∈ active B.D.L B.h y)
    (hne : y ≠ x) : q y < q x := by
  have hv := ((B.mem_roof _).mp hx).1
  have hs (i) (hi : i ∈ B.marks x) :
      B.D.L i y * q (B.dualRow x i) ≤ B.D.L i x * q (B.dualRow x i) ∧
      (B.D.L i y * q (B.dualRow x i) = B.D.L i x * q (B.dualRow x i) → B.D.L i y = B.D.L i x) := by
    have ha := (B.mem_marks _ _).mp hi
    refine ⟨?_, fun he => mul_right_cancel₀ (ht x hx i ha) he⟩
    rcases lt_or_ge (q (B.dualRow x i)) 0 with hq|hq
    · exact le_of_eq (congrArg (· * q (B.dualRow x i))
        (Eq.trans (h i ((B.negative_iff _ _ _).mpr ⟨ha,hq⟩)) (Eq.symm ha)))
    exact mul_le_mul_of_nonneg_right ((hy i).trans (Eq.ge ha)) hq
  rw [B.dual_sum hv q y, B.dual_sum hv q x]
  refine lt_of_le_of_ne (sum_le_sum fun i hi => (hs i hi).1) fun he => hne ?_
  have hh := (sum_eq_sum_iff_of_le (fun i hi => (hs i hi).1)).mp he
  apply (simple B.mem hv).1
  funext i
  have hi := (B.mem_marks x i).mpr i.property
  exact (hs _ hi).2 (hh _ hi)

end Cap
end AlgebraicLifting.HStar
