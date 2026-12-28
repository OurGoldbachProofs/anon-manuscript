import KneserPoulsenHigherLiftSystems.KphEnvelope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Soft

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {a : ℝ} {z : ℝ → ι → E} (w : ι → ℝ)

def speed (z : ℝ → ι → E) (t : ℝ) (i : ι) := deriv (fun r => z r i) t
def mass (a : ℝ) (w : ι → ℝ) (p : ι → E) := ∫ x, shell a w p x

theorem differentiate_one (ha : a ≠ 0) (hz : ∀ i, ContDiff ℝ 1 (fun r => z r i)) (t : ℝ) (i : ι) :
    MeasureTheory.Integrable (rate a w (z t) (speed z t) i) MeasureTheory.volume ∧
    HasDerivAt (fun r => ∫ x, part a w (z r) i x)
      (∫ x, rate a w (z t) (speed z t) i x) t := by
  let F (r : ℝ) (x : E) := part a w (z r) i (x+z r i)
  let G (r : ℝ) (x : E) := rate a w (z r) (speed z r) i (x+z r i)
  obtain ⟨P,hP⟩ := local_bound (z := z) (fun j => (hz j).continuous) t
  obtain ⟨V,hV⟩ := local_bound (z := speed z) (fun j => (hz j).continuous_deriv le_rfl) t
  let B := max P V
  let H (x : E) := ∑ _j : ι, guard a (w i) B x
  have hi : MeasureTheory.Integrable H MeasureTheory.volume :=
    MeasureTheory.integrable_finsetSum _ (fun _ _ => guard_int ha _ _)
  have ht : Set.Icc (t-1) (t+1) ∈ nhds t := Icc_mem_nhds (by linarith) (by linarith)
  have hf (r : ℝ) : MeasureTheory.Integrable (F r) MeasureTheory.volume :=
    (part_int ha w (z r) i).comp_add_right (z r i)
  have hg : Continuous (G t) := (rate_cont _ _ _ _ _).comp (continuous_id.add continuous_const)
  have hb (x : E) (u : ℝ) (hu : u ∈ Set.Icc (t-1) (t+1)) : ‖G u x‖ ≤ H x :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => term_bound a w x i j
      ((hP u hu i j).trans (le_max_left P V)) ((hV u hu i j).trans (le_max_right P V)))
  have hd (u : ℝ) (j : ι) : HasDerivAt (fun r => z r j) (speed z u j) u :=
    ((hz j).differentiable (by norm_num) u).hasDerivAt
  obtain ⟨hG,he⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) ht (Filter.Eventually.of_forall fun r => (hf r).aestronglyMeasurable)
    (hf t) hg.aestronglyMeasurable (MeasureTheory.ae_of_all _ hb) hi
    (MeasureTheory.ae_of_all _ fun x u _ => part_deriv a w (speed z u) (hd u) i x)
  refine ⟨integrable_shift (z t i) hG,?_⟩
  simpa only [F,G,MeasureTheory.integral_add_right_eq_self] using he

theorem differentiate (ha : a ≠ 0) (hz : ∀ i, ContDiff ℝ 1 (fun r => z r i)) (t : ℝ) :
    MeasureTheory.Integrable (fun x => ∑ i, rate a w (z t) (speed z t) i x) MeasureTheory.volume ∧
    HasDerivAt (fun r => mass a w (z r))
      (∫ x, ∑ i, rate a w (z t) (speed z t) i x) t := by
  have hf (r : ℝ) : mass a w (z r) = ∑ i, ∫ x, part a w (z r) i x := by
    unfold mass
    simp_rw [← parts]
    exact MeasureTheory.integral_finsetSum _ (fun i _ => part_int ha w (z r) i)
  have hg := differentiate_one w ha hz t
  refine ⟨MeasureTheory.integrable_finsetSum _ (fun i _ => (hg i).1),?_⟩
  simp_rw [hf]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => (hg i).1)]
  exact HasDerivAt.fun_sum (fun i _ => (hg i).2)

theorem ordered (ha : a ≠ 0) (hz : ∀ i, ContDiff ℝ 1 (fun r => z r i))
    {u v : ℝ} (hu : u ≤ v)
    (hc : ∀ i j, AntitoneOn (fun r => dist (z r i) (z r j)) (Set.Icc u v)) :
    a * mass a w (z u) ≤ a * mass a w (z v) := by
  let F (r : ℝ) := a * mass a w (z r)
  have hd := fun t => ((differentiate w ha hz t).2).const_mul a
  have hD : Differentiable ℝ F := fun t => (hd t).differentiableAt
  suffices h : MonotoneOn F (Set.Icc u v) from h ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu
  apply monotoneOn_of_deriv_nonneg (convex_Icc u v) hD.continuous.continuousOn hD.differentiableOn
  intro t ht
  have hne : Set.Icc u v ∈ nhds t := mem_interior_iff_mem_nhds.mp ht
  have hs (i : ι) : HasDerivAt (fun r => z r i) (speed z t i) t :=
    ((hz i).differentiable (by norm_num) t).hasDerivAt
  have hinner (i j : ι) : inner ℝ (z t i-z t j) (speed z t i-speed z t j) ≤ 0 := by
    have hanti : AntitoneOn (fun r => ‖z r i-z r j‖^2) (Set.Icc u v) := by
      intro x hx y hy hxy
      simpa only [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg (hc i j hx hy hxy) 2
    have hn := hanti.derivWithin_nonpos (x := t)
    rw [derivWithin_of_mem_nhds hne,((hs i).fun_sub (hs j)).norm_sq.deriv] at hn
    linarith
  unfold F
  rw [(hd t).deriv,← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_nonneg fun x => signed _ _ _ _ _ hinner

end Soft

end KneserPoulsenHigherLiftSystems
