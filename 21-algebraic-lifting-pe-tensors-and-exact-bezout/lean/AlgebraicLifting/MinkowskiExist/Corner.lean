import AlgebraicLifting.MixedVolume.BlockExamples
import AlgebraicLifting.LogConcave.GridPoly
import AlgebraicLifting.LogConcave.Variation

/-! Removing the all-ones vertex from a cube preserves the projections onto all coordinate walls. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MinkowskiExist
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise

namespace Corner
variable (n : ℕ)
def cube : Shape (n+3) := Set.Icc 0 1
def wall {n : ℕ} (i : Fin (n+3)) : Shape (n+3) := {x | x ∈ cube n ∧ x i = 0}
def cut : Shape (n+3) := convexHull ℝ (⋃ i : Fin (n+3), wall i)

theorem cube_poly : FinitePoly (cube n) := by
  obtain ⟨V,_,h⟩ := blockPoly_hull (id : Fin (n+3) → Fin (n+3)) 1
  rw [blockPoly_box] at h
  have e : embed (1 : Fin (n+3) → ℕ) = 1 := by ext; simp [embed]
  rw [e] at h
  exact ⟨⟨_,(V.finite_toSet.image embed),h.symm⟩,le_rfl,zero_le_one⟩

theorem wall_poly {n : ℕ} (i : Fin (n+3)) : FinitePoly (wall i) := by
  let d (j : Fin (n+3)) : ℕ := if j = i then 0 else 1
  obtain ⟨V,_,h⟩ := blockPoly_hull id d
  rw [blockPoly_box] at h
  have e : wall i = Set.Icc 0 (embed d) := by
    ext x
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      refine ⟨ha,fun j => ?_⟩
      by_cases hh : j = i
      · simp [hh,embed,d,hc]
      simpa [embed,d,hh] using (show x j ≤ 1 from hb j)
    rintro ⟨ha,hb⟩
    refine ⟨⟨ha,fun j => (hb j).trans ?_⟩,le_antisymm ?_ (ha i)⟩
    · by_cases hh : j = i <;> simp [embed,d,hh]
    simpa [embed,d] using hb i
  exact ⟨⟨_,V.finite_toSet.image embed,h.symm.trans e.symm⟩,⟨le_rfl,zero_le_one⟩,rfl⟩

theorem wall_mem {n : ℕ} {x} (hx : x ∈ (cube n)) {i : Fin (n+3)} (hi : x i = 0) : x ∈ (cut n) :=
  subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨i,hx,hi⟩)

theorem cut_poly : FinitePoly (cut n) := by
  choose S hf he using fun i => (wall_poly i).1
  refine ⟨⟨⋃ i, S i,Set.finite_iUnion hf,?_⟩,wall_mem (cube_poly n).2 (i := 0) rfl⟩
  apply le_antisymm
  · refine convexHull_mono (Set.iUnion_mono fun i => ?_)
    rw [← he]
    exact subset_convexHull ℝ _
  refine convexHull_min (Set.iUnion_subset fun i => ?_) (convex_convexHull _ _)
  rw [← he]
  exact convexHull_mono (Set.subset_iUnion S i)

theorem cut_le : (cut n) ⊆ (cube n) :=
  convexHull_min (Set.iUnion_subset fun _ _ h => h.1) (cube_poly n).body.convex


theorem missing : (1 : Fin (n+3) → ℝ) ∉ cut n := by
  let L : (Fin (n+3) → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin (n+3), LinearMap.proj i
  have he (x : Fin (n+3) → ℝ) : L x = ∑ i, x i := by simp [L,LinearMap.sum_apply]
  have h : cut n ⊆ {x | L x < (n+3 : ℕ)} := by
    apply convexHull_min _ (convex_halfSpace_lt L.isLinear _)
    refine Set.iUnion_subset fun i x hx => ?_
    change L x < (↑(n+3 : ℕ) : ℝ)
    rw [he, show ((n+3 : ℕ) : ℝ) = ∑ _ : Fin (n+3), (1 : ℝ) by simp]
    exact sum_lt_sum (fun j _ => hx.1.2 j) ⟨i,mem_univ _,by rw [show x i = 0 from hx.2]; exact zero_lt_one⟩
  intro hx
  have hh : L 1 < (↑(n+3 : ℕ) : ℝ) := h hx
  simp [he] at hh

theorem cube_volume : volume.real (cube n) = 1 := by
  rw [cube,Measure.real,Real.volume_Icc_pi_toReal (show (0 : Fin (n+3) → ℝ) ≤ 1 from zero_le_one)]
  simp

theorem cut_positive : 0 < volume.real (cut n) := by
  have h : (2:ℝ)⁻¹ • (cube n) ⊆ (cut n) := by
    rintro _ ⟨x,hx,rfl⟩
    let y (i : Fin (n+3)) := if i = 0 then 0 else x i
    let z (i : Fin (n+3)) := if i = 0 then x i else 0
    have hy : y ∈ (cut n) := by
      refine wall_mem ⟨fun i => ?_,fun i => ?_⟩ (i := 0) (by simp [y])
      · unfold y; split <;> first | exact hx.1 i | exact le_rfl
      unfold y; split <;> first | exact hx.2 i | exact zero_le_one
    have hz : z ∈ (cut n) := by
      refine wall_mem ⟨fun i => ?_,fun i => ?_⟩ (i := 1) (by simp [z])
      · unfold z; split <;> first | exact hx.1 i | exact le_rfl
      unfold z; split <;> first | exact hx.2 i | exact zero_le_one
    have e : x = y+z := by funext i; by_cases hi : i = 0 <;> simp [y,z,hi]
    change (2:ℝ)⁻¹ • x ∈ (cut n)
    rw [e,smul_add]
    exact (cut_poly n).body.convex hy hz (by norm_num) (by norm_num) (by norm_num)
  refine lt_of_lt_of_le ?_ (measureReal_mono h (cut_poly n).body.compact.measure_ne_top)
  rw [volume_dilate _ (by norm_num : (0:ℝ) ≤ 2⁻¹),cube_volume n]
  positivity

theorem not_copy : ¬ ∃ s : ℝ, 0 < s ∧ ∃ v, (cut n) = s • (cube n) + {v} := by
  rintro ⟨s,hs,v,hv⟩
  have low (i : Fin (n+3)) : v i = 0 := by
    have h : v ∈ (cut n) := by
      rw [hv]
      exact Set.mem_add.mpr ⟨_,Set.mem_smul_set.mpr ⟨0,(cube_poly n).2,rfl⟩,_,Set.mem_singleton v,
        by rw [smul_zero,zero_add]⟩
    refine le_antisymm ?_ (((cut_le n) h).1 i)
    have h0 := (cut_poly n).2
    rw [hv] at h0
    obtain ⟨_,⟨x,hx,rfl⟩,_,rfl,he⟩ := Set.mem_add.mp h0
    have e := congrFun he i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
    linarith [mul_nonneg hs.le (show 0 ≤ x i from hx.1 i)]
  rw [show v = 0 from funext low,show ({0} : Shape (n+3)) = 0 from rfl,add_zero] at hv
  have h : (fun i : Fin (n+3) => if i = 0 then (0:ℝ) else 1) ∈ (cut n) := by
    refine wall_mem ⟨fun i => ?_,fun i => ?_⟩ (i := 0) (by simp) <;> simp <;> split <;> norm_num
  rw [hv] at h
  obtain ⟨x,hx,e⟩ := h
  have h1 := congrFun e 1
  simp at h1
  have hs' : 1 ≤ s := by
    have := mul_le_mul_of_nonneg_left (show x 1 ≤ 1 from hx.2 1) hs.le
    linarith
  apply missing n
  rw [hv,Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne']
  exact ⟨fun i => by simp [hs.le],fun i => by simpa using inv_le_one_of_one_le₀ hs'⟩


end Corner

end AlgebraicLifting.MinkowskiExist
