import FranklUnionClosedEntropy.FucConcavity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 850000

namespace FranklUnionClosedEntropy

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem binary_jensen (w : FinDist ι) (p : ι → ℝ)
    (h : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, w.p i * binEnt (p i) ≤ binEnt (∑ i, w.p i * p i) := by
  simpa only [smul_eq_mul] using binEnt_concaveOn.le_map_sum
    (fun i _ => w.nonneg i) w.sum_eq_one (fun i _ => h i)

noncomputable def mixture (w : FinDist ι) (μ : ι → FinDist Ω) : FinDist Ω where
  p a := ∑ i, w.p i * (μ i).p a
  nonneg a := Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) ((μ i).nonneg a)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, FinDist.sum_eq_one, mul_one]

theorem ent_jensen (w : FinDist ι) (μ : ι → FinDist Ω) :
    ∑ i, w.p i * (μ i).ent ≤ (mixture w μ).ent := by
  simp only [FinDist.ent, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa only [smul_eq_mul,mixture] using Real.concaveOn_negMulLog.le_map_sum
    (p := fun i => (μ i).p a) (fun i _ => w.nonneg i) w.sum_eq_one
    (fun i _ => Set.mem_Ici.mpr ((μ i).nonneg a))

noncomputable def relativeEntropy (μ ν : FinDist Ω) : ℝ :=
  ∑ x, μ.p x * Real.log (μ.p x / ν.p x)

theorem gibbs (μ ν : FinDist Ω) (h : ∀ x, 0 < μ.p x → 0 < ν.p x) :
    0 ≤ relativeEntropy μ ν := by
  have ht : ∀ x, μ.p x - ν.p x ≤ μ.p x * Real.log (μ.p x / ν.p x) := by
    intro x
    rcases (μ.nonneg x).eq_or_lt with he|hp
    · rw [← he,zero_mul]; linarith [ν.nonneg x]
    have hq := h x hp
    have hl := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hl
    rw [Real.log_div hp.ne' hq.ne']
    have hm := mul_le_mul_of_nonneg_left hl hp.le
    rw [mul_sub (μ.p x) (ν.p x / μ.p x), mul_div_cancel₀ _ hp.ne', mul_one] at hm
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => ht x)
  rw [Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one, sub_self] at hh
  exact hh

theorem entropy_chain (μ : FinDist Ω) {β : Type*} [Fintype β] [DecidableEq β]
    [DecidableEq ι] (f : Ω → ι) (g : Ω → β) :
    μ.H (fun x => (f x, g x)) = μ.H g + μ.Hcond f g := by
  unfold FinDist.Hcond
  ring

end FranklUnionClosedEntropy
