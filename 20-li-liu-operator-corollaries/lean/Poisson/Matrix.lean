import Poisson.Completion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
namespace Poisson.Matrix
open Poisson.Completion
variable {ι μ : Type} [Fintype ι] [Fintype μ]

noncomputable def diff (Y R : μ → ι → ℝ) (m : μ) (i : ι) := Y m i - R m i

/-- The products of two reversed rows have a positive coefficient.
    Each product with just one reversed row has a negative coefficient. -/
noncomputable def gram (p : ι → ℝ) (Y R : μ → ι → ℝ) (m n : μ) :=
  form p (Y m) (Y n) - form p (Y m) (R n) -
  form p (R m) (Y n) + form p (R m) (R n)

omit [Fintype μ] in
theorem cross (p : ι → ℝ) (Y R : μ → ι → ℝ) (m n : μ) :
    form p (diff Y R m) (diff Y R n) = gram p Y R m n := by
  simp only [gram, diff, form, ev, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

noncomputable def mix (z : μ → ℝ) (D : μ → ι → ℝ) (i : ι) := ∑ m, z m * D m i

theorem expandRight (p a : ι → ℝ) (z : μ → ℝ) (D : μ → ι → ℝ) :
    form p a (mix z D) = ∑ m, z m * form p a (D m) := by
  simp only [mix, form, ev, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem expandLeft (p a : ι → ℝ) (z : μ → ℝ) (D : μ → ι → ℝ) :
    form p (mix z D) a = ∑ m, z m * form p (D m) a := by
  simp only [mix, form, ev, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem complete (p D : ι → ℝ) (z : μ → ℝ) (Y R : μ → ι → ℝ) :
    let u := mix z (diff Y R)
    form p (fun i => D i-u i) (fun i => D i-u i) =
    form p D D - 2*(∑ m, z m * form p D (diff Y R m)) +
    ∑ m, z m * ∑ n, z n * gram p Y R m n := by
  intro u
  have h : form p u u = ∑ m, z m * ∑ n, z n * gram p Y R m n := by
    unfold u
    rw [expandLeft]
    simp only [expandRight, cross]
  rw [← h, ← expandRight]
  change _ = form p D D - 2*form p D u + form p u u
  simp only [form, ev, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gain (p D : ι → ℝ) (z : μ → ℝ) (Y R : μ → ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    2*(∑ m, z m * form p D (diff Y R m)) -
    (∑ m, z m * ∑ n, z n * gram p Y R m n) ≤ form p D D := by
  have e := complete p D z Y R
  dsimp only at e
  have h : ∀ f : ι → ℝ, 0 ≤ form p f f := fun f =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (mul_self_nonneg _)
  linarith only [e,h (fun i => D i-mix z (diff Y R) i)]

theorem correlated (q l h x y w : ℝ) (hw : w^2=1) (h0 : l*h = 0) :
    (l*x+w*h*y)*(l*q+w*h*x) = l^2*x*q+h^2*y*x := by
  linear_combination h^2*y*x*hw + (w*x^2+w*y*q)*h0

#print axioms cross
#print axioms expandRight
#print axioms expandLeft
#print axioms complete
#print axioms gain
#print axioms correlated
end Poisson.Matrix
