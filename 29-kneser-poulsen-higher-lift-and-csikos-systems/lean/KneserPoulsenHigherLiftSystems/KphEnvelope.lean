import KneserPoulsenHigherLiftSystems.KphLogistic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Soft

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def guard (a b B : ℝ) (x : E) :=
  ‖-4*a‖ * (Real.exp (|a| *b) * Real.exp (-|a| *‖x‖^2)) * ((‖x‖+B)*B)

theorem term_bound {B : ℝ} {p v : ι → E} (a : ℝ) (w : ι → ℝ) (x : E) (i j : ι)
    (hp : ‖p i-p j‖ ≤ B) (hv : ‖v i-v j‖ ≤ B) :
    ‖term a w p v i j (x+p i)‖ ≤ guard a (w i) B x := by
  have h₁ : ‖weight a w p (x+p i) j / den a w p (x+p i)‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (div_pos (weight_pos _ _ _ _ _) (den_pos _ _ _ _))]
    exact (div_le_one (den_pos _ _ _ _)).mpr (weight_le _ _ _ _ _)
  have h₂ : ‖inner ℝ (x+p i-p j) (v i-v j)‖ ≤ (‖x‖+B)*B := by
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ hv (norm_nonneg _)
      (add_nonneg (norm_nonneg _) ((norm_nonneg _).trans hp)))
    rw [add_sub_assoc]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hp)
  unfold term guard
  rw [norm_mul,norm_mul,norm_mul]
  apply mul_le_mul _ h₂ (norm_nonneg _) (by positivity)
  refine (mul_le_of_le_one_right (by positivity) h₁).trans ?_
  exact mul_le_mul_of_nonneg_left (part_limit _ _ _ _ _) (norm_nonneg _)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem integrable_shift {f : E → ℝ} (c : E)
    (hf : MeasureTheory.Integrable (fun x => f (x+c)) MeasureTheory.volume) :
    MeasureTheory.Integrable f MeasureTheory.volume := by
  simpa only [neg_add_cancel_right,neg_add_cancel,add_assoc,add_zero] using hf.comp_add_right (-c)

theorem gauss {b : ℝ} (hb : 0 < b) :
    MeasureTheory.Integrable (fun x : E => Real.exp (-b*‖x‖^2)) MeasureTheory.volume := by
  by_contra h
  have he := (MeasureTheory.integral_undef h).symm.trans
    (GaussianFourier.integral_rexp_neg_mul_sq_norm hb)
  exact (ne_of_lt (by positivity)) he

theorem part_int {a : ℝ} (ha : a ≠ 0) (w : ι → ℝ) (p : ι → E) (i : ι) :
    MeasureTheory.Integrable (part a w p i) MeasureTheory.volume := by
  apply integrable_shift (p i)
  exact ((gauss (abs_pos.mpr ha)).const_mul _).mono'
    ((part_cont a w p i).comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (MeasureTheory.ae_of_all _ (part_limit _ _ _ _))

theorem shell_int {a : ℝ} (ha : a ≠ 0) (w : ι → ℝ) (p : ι → E) :
    MeasureTheory.Integrable (shell a w p) MeasureTheory.volume := by
  have he : shell a w p = fun y => ∑ i, part a w p i y := funext (fun y => (parts a w p y).symm)
  rw [he]
  exact MeasureTheory.integrable_finsetSum _ (fun i _ => part_int ha w p i)

variable [Nontrivial E]

theorem guard_int {a : ℝ} (ha : a ≠ 0) (b B : ℝ) :
    MeasureTheory.Integrable (guard a b B : E → ℝ) MeasureTheory.volume := by
  have h := abs_pos.mpr ha
  have hi : MeasureTheory.Integrable
      (fun x : E => ‖x‖ * Real.exp (-|a| *‖x‖^2)) MeasureTheory.volume := by
    apply (MeasureTheory.integrable_fun_norm_addHaar _
      (f := fun y => y * Real.exp (-|a| *y^2))).mpr
    let n := Module.finrank ℝ E - 1
    have hh := integrableOn_rpow_mul_exp_neg_mul_sq h
      (show (-1:ℝ) < ↑(n+1:ℕ) by have := Nat.cast_nonneg (α := ℝ) (n+1); linarith)
    simp only [Real.rpow_natCast,pow_succ _ n,mul_assoc] at hh
    simp only [smul_eq_mul]
    exact hh
  have hg := hi.add ((gauss h).const_mul B)
  have eq : (guard a b B : E → ℝ) = fun x : E =>
      (‖-4*a‖ * Real.exp (|a| *b)*B) * (‖x‖ * Real.exp (-|a| *‖x‖^2) +
      B*Real.exp (-|a| *‖x‖^2)) := by
    funext x
    unfold guard
    ring
  rw [eq]
  exact hg.const_mul _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [InnerProductSpace ℝ E] in
theorem local_bound {z : ℝ → ι → E} (hz : ∀ i, Continuous (fun t => z t i)) (t : ℝ) :
    ∃ B : ℝ, ∀ u ∈ Set.Icc (t-1) (t+1), ∀ i j, ‖z u i-z u j‖ ≤ B := by
  classical
  choose b hb using fun ij : ι × ι =>
    (isCompact_Icc (a := t-1) (b := t+1)).exists_bound_of_continuousOn
      (((hz ij.1).sub (hz ij.2)).continuousOn)
  obtain ⟨B,hB⟩ := Set.finite_range b |>.bddAbove
  exact ⟨B,fun u hu i j => (hb (i,j) u hu).trans (hB (Set.mem_range_self _))⟩

end Soft

end KneserPoulsenHigherLiftSystems
