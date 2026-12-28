import CaccettaHaggkvistFlagAlgebraSystems.ChcShenLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Source and target double counts. Expanding the nonnegative sum of
squares around d gives exactly the in-degree second moment bound. -/

namespace Shen

variable {V : Type} (A : V → V → Prop) (s : Finset V)

noncomputable def arcSum (f : V → V → ℝ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ localOut A s x, f x y

noncomputable def indeg (x : V) : ℝ := (incoming A s x).card

theorem reverse_sum (f : V → V → ℝ) :
    arcSum A s f = ∑ y ∈ s, ∑ x ∈ incoming A s y, f x y := by
  classical
  simp only [arcSum, incoming, localOut, Finset.sum_filter]
  exact Finset.sum_comm

theorem arcSum_add (f g : V → V → ℝ) :
    arcSum A s (fun x y => f x y + g x y) = arcSum A s f + arcSum A s g := by
  simp only [arcSum, Finset.sum_add_distrib]

theorem arcSum_mul (a : ℝ) (f : V → V → ℝ) :
    arcSum A s (fun x y => a * f x y) = a * arcSum A s f := by
  simp only [arcSum, Finset.mul_sum]

variable {A s} {d : ℕ}

theorem arcSum_le {f g : V → V → ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ localOut A s x, f x y ≤ g x y) :
    arcSum A s f ≤ arcSum A s g :=
  Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => h x hx y hy

theorem sum_source (hu : Uniform A s d) (f : V → ℝ) :
    arcSum A s (fun x _ => f x) = (d : ℝ) * ∑ x ∈ s, f x := by
  rw [arcSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_const, nsmul_eq_mul, hu x hx]

theorem sum_target (A : V → V → Prop) (s : Finset V) (f : V → ℝ) :
    arcSum A s (fun _ y => f y) = ∑ y ∈ s, indeg A s y * f y := by
  rw [reverse_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, indeg]

theorem arcSum_const (hu : Uniform A s d) (a : ℝ) :
    arcSum A s (fun _ _ => a) = (s.card : ℝ) * d * a := by
  rw [sum_source hu (fun _ => a), Finset.sum_const, nsmul_eq_mul]
  ring

theorem first_moment (hu : Uniform A s d) :
    ∑ y ∈ s, indeg A s y = (s.card : ℝ) * d := by
  have he := arcSum_const hu 1
  rw [sum_target A s (fun _ => 1)] at he
  simpa only [mul_one] using he

theorem source_total (hu : Uniform A s d) :
    arcSum A s (fun x _ => indeg A s x) = (s.card : ℝ) * d ^ 2 := by
  rw [sum_source hu, first_moment hu]
  ring

theorem second_moment (hu : Uniform A s d) :
    (s.card : ℝ) * d ^ 2 ≤ ∑ y ∈ s, (indeg A s y) ^ 2 := by
  have h : 0 ≤ ∑ y ∈ s,
      ((indeg A s y) ^ 2 - (2 * d : ℝ) * indeg A s y + (d : ℝ) ^ 2) := by
    refine Finset.sum_nonneg fun y _ => ?_
    nlinarith only [sq_nonneg (indeg A s y - d)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    first_moment hu, Finset.sum_const, nsmul_eq_mul] at h
  linarith only [h]

theorem target_total (hu : Uniform A s d) :
    (s.card : ℝ) * d ^ 2 ≤ arcSum A s (fun _ y => indeg A s y) := by
  rw [sum_target]
  simpa only [pow_two] using second_moment hu

end Shen

end Chc
