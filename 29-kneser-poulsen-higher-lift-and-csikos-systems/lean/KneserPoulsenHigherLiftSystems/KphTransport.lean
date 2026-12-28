import KneserPoulsenHigherLiftSystems.KphPower
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Transport

variable {ι : Type*} [Fintype ι]

def wins (u : ι → ℝ) (i : ι) : Prop :=
  ∀ j, u j ≤ u i ∧ (Fintype.equivFin ι j < Fintype.equivFin ι i → u j < u i)

theorem select [Nonempty ι] (u : ι → ℝ) : ∃ i, wins u i := by
  classical
  obtain ⟨a,-,ha⟩ := Finset.univ.exists_max_image u Finset.univ_nonempty
  let M := Finset.univ.filter (fun i => u i = u a)
  have h : a ∈ M := by simp [M]
  obtain ⟨i,hi,hm⟩ := M.exists_min_image (Fintype.equivFin ι) ⟨a,h⟩
  have e := (Finset.mem_filter.mp hi).2
  refine ⟨i,fun j => ?_⟩
  rw [e]
  exact ⟨ha j (Finset.mem_univ _),fun hj =>
    lt_of_le_of_ne (ha j (Finset.mem_univ _)) fun he =>
      hj.not_ge (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))⟩

theorem unique {i j : ι} {u : ι → ℝ} (hi : wins u i) (hj : wins u j) : i = j := by
  apply (Fintype.equivFin ι).injective
  apply le_antisymm
  · exact le_of_not_gt fun h => (hi j).2 h |>.not_ge (hj i).1
  · exact le_of_not_gt fun h => (hj i).2 h |>.not_ge (hi j).1

theorem wins.transfer {i : ι} {u v : ι → ℝ} (h : wins u i)
    (hd : ∀ j, u i-u j ≤ v i-v j) : wins v i := by
  intro j
  exact ⟨by linarith only [(h j).1,hd j],fun hj => by linarith only [(h j).2 hj,hd j]⟩

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_win {g : E → ι → ℝ} (hg : ∀ i, Continuous (fun x => g x i)) (i : ι) :
    MeasurableSet {x | wins (g x) i} := by
  simp only [wins,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  by_cases h : Fintype.equivFin ι j < Fintype.equivFin ι i
  · simp only [h,true_implies,Set.ofPred_and]
    exact (isClosed_le (hg j) (hg i)).measurableSet.inter
      (isOpen_lt (hg j) (hg i)).measurableSet
  · simp only [h,false_implies,and_true]
    exact (isClosed_le (hg j) (hg i)).measurableSet

/-- A cover by translated preimages suffices. No regularity of the source
partition is required. -/
theorem translate_le (μ : MeasureTheory.Measure E) [μ.IsAddLeftInvariant]
    (g : E → ι → ℝ) (hg : ∀ i, Continuous (fun x => g x i))
    (c d : ι → E) (r : ι → ℝ) (S T : Set E)
    (cover : ∀ x ∈ S, ∃ i, wins (g (d i+x)) i ∧ d i+x ∈ Metric.closedBall (c i) (r i))
    (incl : ∀ i y, wins (g y) i → y ∈ Metric.closedBall (c i) (r i) → y ∈ T) :
    μ S ≤ μ T := by
  let A (i : ι) := {x | wins (g x) i} ∩ Metric.closedBall (c i) (r i)
  have disj : Pairwise (Function.onFun Disjoint A) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hx hy => h (unique hx.1 hy.1)
  have hm (i : ι) : MeasurableSet (A i) :=
    (measurable_win hg i).inter Metric.isClosed_closedBall.measurableSet
  have sub : S ⊆ ⋃ i, (fun x => d i+x) ⁻¹' A i := by
    intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  calc
    _ ≤ _ := MeasureTheory.measure_mono sub
    _ ≤ _ := MeasureTheory.measure_iUnion_le _
    _ = μ (⋃ i, A i) := by
      rw [MeasureTheory.measure_iUnion disj hm]
      simp_rw [MeasureTheory.measure_preimage_add]
    _ ≤ _ := MeasureTheory.measure_mono (Set.iUnion_subset fun i y hy => incl i y hy.1 hy.2)

variable [InnerProductSpace ℝ E]

/-- A finite system of difference constraints for an intermediate potential. -/
def Supports (p q : ι → E) (b : ι → ℝ) : Prop :=
  ∀ i j, b i-b j ≤ 2 * inner ℝ (p i-q i) (q i-q j)

def val (q : ι → E) (r : ι → ℝ) (x : E) (i : ι) := power (q i) (r i ^ 2) x

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem supports_gap {p q : ι → E} {b : ι → ℝ} (hb : Supports p q b)
    (r : ι → ℝ) (x : E) (i j : ι) :
    val q r (p i-q i+x) i + b i - (val q r (p i-q i+x) j + b j) ≤
      val q r x i - val q r x j := by
  have h := power_plane (q i) (q j) (p i-q i+x) (r i^2) (r j^2)
  rw [inner_add_left,← neg_sub (q i) (q j),inner_neg_right,inner_neg_right] at h
  have k := power_plane (q i) (q j) x (r i^2) (r j^2)
  rw [← neg_sub (q i) (q j),inner_neg_right] at k
  unfold val
  linarith only [h,k,hb i j]

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] [InnerProductSpace ℝ E] in
theorem inside {q : ι → E} {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (x : E) (i : ι) :
    x ∈ Metric.closedBall (q i) (r i) ↔ val q r x i ≤ 0 := by
  rw [Metric.mem_closedBall,dist_eq_norm,val,power,sub_nonpos,
    sq_le_sq₀ (norm_nonneg _) (hr i)]

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] [InnerProductSpace ℝ E] in
theorem move {x p q : E} {r : ℝ} :
    p-q+x ∈ Metric.closedBall p r ↔ x ∈ Metric.closedBall q r := by
  rw [Metric.mem_closedBall,Metric.mem_closedBall,dist_eq_norm,dist_eq_norm,
    show p-q+x-p=x-q by abel]

variable [Nonempty ι]

theorem comparisons (μ : MeasureTheory.Measure E) [μ.IsAddLeftInvariant]
    {p q : ι → E} {b r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hb : Supports p q b) :
    μ (⋃ i, Metric.closedBall (q i) (r i)) ≤ μ (⋃ i, Metric.closedBall (p i) (r i)) ∧
    μ (⋂ i, Metric.closedBall (p i) (r i)) ≤ μ (⋂ i, Metric.closedBall (q i) (r i)) := by
  constructor
  · apply translate_le μ (fun x i => -(val q r x i+b i))
      (by intro i; unfold val power; fun_prop) p (fun i => p i-q i) r
    · intro x hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
      obtain ⟨i,hi⟩ := select (fun i => -val q r x i)
      refine ⟨i,hi.transfer (fun k => ?_),move.mpr ((inside hr x i).mpr ?_)⟩
      · linarith only [supports_gap hb r x i k]
      · linarith only [(hi j).1,(inside hr x j).mp hj]
    · exact fun i _ _ h => Set.mem_iUnion.mpr ⟨i,h⟩
  · apply translate_le μ (val q r) (by intro i; unfold val power; fun_prop)
      q (fun i => q i-p i) r
    · intro x hx
      obtain ⟨i,hi⟩ := select (fun i => val q r x i+b i)
      refine ⟨i,hi.transfer (fun k => ?_),move.mpr (Set.mem_iInter.mp hx i)⟩
      have h := supports_gap hb r (q i-p i+x) i k
      rw [show p i-q i+(q i-p i+x)=x by abel] at h
      exact h
    · intro i x hi hx
      exact Set.mem_iInter.mpr fun j => (inside hr x j).mpr
        ((hi j).1.trans ((inside hr x i).mp hx))

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Nonempty ι] in
theorem homothety (p : ι → E) {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1) :
    Supports p (fun i => c • p i) (fun i => c*(1-c)*‖p i‖^2) := by
  intro i j
  rw [← smul_sub,real_inner_smul_right,inner_sub_left,real_inner_smul_left,
    inner_sub_right,real_inner_self_eq_norm_sq]
  have h := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hu)) (sq_nonneg ‖p i-p j‖)
  rw [norm_sub_sq_real] at h
  linarith only [h]

end Transport

end KneserPoulsenHigherLiftSystems
