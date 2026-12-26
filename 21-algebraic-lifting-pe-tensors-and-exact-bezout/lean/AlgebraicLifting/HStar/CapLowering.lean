import AlgebraicLifting.HStar.CapBounds
import AlgebraicLifting.HStar.CapGeneric

/-! A coarser cap with all interior heights lowered. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar.Cap

open Finset Filter Topology Function AlgebraicLifting.Convex AlgebraicLifting.LogConcave AlgebraicLifting.LogConcave.Fan
open scoped Pointwise

variable {d : ℕ} {α : Type} {v : α → Fin d → ℝ} {o : α}

/-- On the intermediate cap the boundary heights stay at one and each interior
height is strictly lower. All upper rows touch above the truncation. -/
structure Lowered (v : α → Fin d → ℝ) (o : α) (b : Option α → ℝ) : Prop where
  refines : Refines (capRows v o) 1 b
  pos : ∀ i, 0 < b i
  base : b none = 1
  bound : ∀ i, b (some i) ≤ 1
  inner : ∀ i, v i ∈ interior (convexHull ℝ (Set.range v)) → b (some i) < 1
  outer : ∀ i, v i ∉ interior (convexHull ℝ (Set.range v)) → b (some i) = 1
  touch : ∀ i, ∃ x ∈ region (capRows v o) b,
    capRows v o (some i) x = b (some i) ∧ capRows v o none x < b none

open Classical in
def level (v : α → Fin d → ℝ) (δ : ℝ) : Option α → ℝ
  | none => 1
  | some i => if v i ∈ interior (convexHull ℝ (Set.range v)) then 1 - δ else 1

theorem level_zero (v : α → Fin d → ℝ) : level v 0 = 1 := by
  funext i
  cases i <;> simp [level]

theorem level_continuous (v : α → Fin d → ℝ) : Continuous (level v) := by
  apply continuous_pi
  rintro (_|i)
  · exact continuous_const
  by_cases hi : v i ∈ interior (convexHull ℝ (Set.range v))
  · simp only [level,hi,ite_true]
    fun_prop
  simp only [level,hi,ite_false,continuous_const]

theorem level_lower (v : α → Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) (i : α) :
    1 - δ ≤ level v δ (some i) := by
  rw [level]
  split
  · exact le_rfl
  exact sub_le_self _ hδ.le

variable [Fintype α]

theorem level_touch (ho : v o ∈ interior (convexHull ℝ (Set.range v))) (i : α) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ x ∈ region (capRows v o) (level v δ),
      capRows v o (some i) x = level v δ (some i) ∧ capRows v o none x < level v δ none := by
  by_cases hi : v i ∈ interior (convexHull ℝ (Set.range v))
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with δ hδ hu
    change δ < 1 at hu
    have he : capRows v o none (pack (1-δ) 0) < level v δ none := by
      rw [normal_none,pack,Fin.cons_zero,level]
      linarith
    refine ⟨pack (1-δ) 0,?_,by simp [normal_some,eval_pack,level,hi],he⟩
    rintro (_|j)
    · exact he.le
    simpa [normal_some,eval_pack] using level_lower v (show 0 < δ from hδ) j
  obtain ⟨x,hx,he,hg,hj⟩ := boundary_support ho hi
  have hn : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j, capRows v o (some j) x ≤ level v δ (some j) := by
    rw [eventually_all]
    intro j
    by_cases hj' : v j ∈ interior (convexHull ℝ (Set.range v))
    · have hc := (continuous_apply (some j)).comp (level_continuous v)
      have h := continuousAt_const.eventually_lt hc.continuousAt (x₀ := (0 : ℝ))
        (show capRows v o (some j) x < level v 0 (some j) by
          rw [level_zero]; exact hj j hj')
      exact h.mono fun _ hu => hu.le
    exact Eventually.of_forall fun δ => by simpa [level,hj'] using hg j
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with δ hδ
  have hl : capRows v o none x < level v δ none := by simp [normal_none,hx,level]
  refine ⟨x,?_,by simpa [level,hi] using he,hl⟩
  rintro (_|j)
  · exact hl.le
  exact hδ j

theorem lowered_exists (ho : v o ∈ interior (convexHull ℝ (Set.range v))) :
    ∃ b, Lowered v o b := by
  have hr := refinement_near (capRows v o) 1
  rw [← level_zero v] at hr
  have hr' := (level_continuous v).continuousAt.eventually hr
  rw [level_zero] at hr'
  have ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ∃ x ∈ region (capRows v o) (level v δ),
      capRows v o (some i) x = level v δ (some i) ∧ capRows v o none x < level v δ none :=
    eventually_all.mpr (level_touch ho)
  have hu : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ,hδ,h1,h₂,h₃⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (hu.and (ht.and (hr'.filter_mono nhdsWithin_le_nhds)))).exists
  refine ⟨level v δ,h₃,?_,rfl,?_,?_,?_,h₂⟩
  · rintro (_|i)
    · exact zero_lt_one
    exact (sub_pos.mpr h1).trans_le (level_lower _ hδ _)
  · intro i
    rw [level]
    split
    · exact sub_le_self _ hδ.le
    exact le_rfl
  · intro i hi
    simpa [level,hi] using hδ
  intro i hi
  simp [level,hi]

end AlgebraicLifting.HStar.Cap
