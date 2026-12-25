import CondensedAnalytic.LiquidTheory.RankMesh

/-! Bounded entrywise rank factorizations via an Auerbach basis
of the row space with its maximum norm. -/
noncomputable section
open Finset
open scoped Classical
namespace CondensedAnalytic.LiquidTheory.Rigidity
variable {n k e L : ℕ}
open Module CondensedAnalytic.LiquidTheory.Approx

def RowRank (a : Square n → ℝ) (k : ℕ) : Prop :=
  ∃ V : Submodule ℝ (Fin n → ℝ), finrank ℝ V ≤ k ∧ ∀ i, (fun j => a (i,j)) ∈ V

lemma rowRank_sum {I : Type} (s : Finset I) (u v : I → Fin n → ℝ) :
    RowRank (fun z => ∑ h ∈ s, u h z.1 * v h z.2) s.card := by
  let t := s.image v
  let V := Submodule.span ℝ (t : Set (Fin n → ℝ))
  refine ⟨V,(finrank_span_finset_le_card t).trans card_image_le,fun i => ?_⟩
  have he : (fun j => ∑ h ∈ s, u h i * v h j) = ∑ h ∈ s, u h i • v h := by
    funext j
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact Submodule.sum_mem V fun h hm => V.smul_mem _
    (Submodule.subset_span (mem_image_of_mem v hm))

lemma RowRank.mono {a : Square n → ℝ} (h : RowRank a e) (he : e ≤ k) : RowRank a k := by
  obtain ⟨V,hV,ha⟩ := h
  exact ⟨V,hV.trans he,ha⟩

lemma RowRank.scale {a : Square n → ℝ} (h : RowRank a k) (r : ℝ) :
    RowRank (fun z => r * a z) k := by
  obtain ⟨V,hV,ha⟩ := h
  exact ⟨V,hV,fun i => V.smul_mem r (ha i)⟩

lemma padded_bound {d : ℕ} (f : Fin d → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ i, |f i| ≤ M) (j : ℕ) : |padded f j| ≤ M := by
  by_cases hj : j < d
  · change |padded f (⟨j,hj⟩ : Fin d).val| ≤ M
    rw [padded_val]
    exact hf _
  rw [padded_zero _ (not_lt.mp hj),abs_zero]
  exact hm

lemma padded_pair {d : ℕ} (hd : d ≤ k) (f g : Fin d → ℝ) :
    ∑ i : Fin k, padded f i * padded g i = ∑ i, f i * g i := by
  let x (n) := padded f n * padded g n
  change ∑ i : Fin k, x i = _
  rw [Fin.sum_univ_eq_sum_range,← sum_subset (range_mono hd),← Fin.sum_univ_eq_sum_range]
  · simp only [x,padded_val]
  intro j _ hj
  simp only [x,padded_zero f (not_lt.mp (mem_range.not.mp hj)),zero_mul]

theorem factor {a : Square n → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (h : RowRank a k) (ha : ∀ z, |a z| ≤ M) :
    ∃ f g : Fin k → Fin n → ℝ, (∀ h i, |f h i| ≤ M) ∧ (∀ h j, |g h j| ≤ 1) ∧
      contract f g = a := by
  obtain ⟨V,hV,hv⟩ := h
  obtain ⟨b,hb,hb'⟩ := auerbach V
  let u (i : Fin n) : V := ⟨fun j => a (i,j),hv i⟩
  have hu (i) : ‖u i‖ ≤ M := by
    change ‖(u i).val‖ ≤ M
    exact (pi_norm_le_iff_of_nonneg hm).mpr fun j =>
      (Real.norm_eq_abs _).trans_le (ha _)
  let f (i : Fin n) (l) : ℝ := (b.coord l) (u i)
  let g (j : Fin n) (l) : ℝ := (b l).val j
  refine ⟨fun h i => padded (f i) h,fun h j => padded (g j) h,fun h i => ?_,
    fun h j => ?_,funext fun z => ?_⟩
  · refine padded_bound _ hm (fun l => ?_) _
    rw [← Real.norm_eq_abs]
    exact ((b.coord l).toContinuousLinearMap.le_opNorm _).trans
      ((mul_le_mul (hb' l) (hu i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  · refine padded_bound _ zero_le_one (fun l => ?_) _
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (b l).val j).trans (hb l)
  · rcases z with ⟨i,j⟩
    refine (padded_pair hV (f i) (g j)).trans ?_
    have he := congrArg V.subtype (b.sum_repr (u i))
    rw [map_sum] at he
    exact (Finset.sum_apply j _ _).symm.trans (congrFun he j)

end CondensedAnalytic.LiquidTheory.Rigidity
