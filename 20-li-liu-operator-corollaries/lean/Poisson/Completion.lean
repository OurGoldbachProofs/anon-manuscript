import Poisson.Hankel
import Poisson.Joint
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace Poisson.Completion
variable {ι : Type} [Fintype ι]

noncomputable def ev (p a : ι → ℝ) : ℝ := ∑ i, p i * a i
noncomputable def form (p a b : ι → ℝ) : ℝ := ev p (fun i => a i * b i)
noncomputable def rows (p h a : ι → ℝ) : ℝ := ev p (fun i => h i * a i)

/-- Exact finite square completion, without a contraction hypothesis.
The two test profiles can be any disjoint rows of the factorization. -/
theorem insert (p a b f g : ι → ℝ) (w x : ℝ) (hw : w^2 = 1)
    (h : ∀ i, f i * g i = 0) :
    let r := fun i => a i - w*b i
    let y := fun i => f i*x*rows p g a + w*g i*x*rows p f b
    form p r y = x*(rows p f a * rows p g a - rows p f b * rows p g b) ∧
    form p y y = x^2*(form p f f*(rows p g a)^2 + form p g g*(rows p f b)^2) := by
  dsimp
  constructor
  · have expand (u v : ℝ) :
        form p (fun i => a i-w*b i) (fun i => f i*x*u+w*g i*x*v) =
        (rows p f a-w*rows p f b)*x*u+(rows p g a-w*rows p g b)*w*x*v := by
      simp only [form, rows, ev, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [expand]
    exact Hankel.commute w x _ _ _ _ hw
  · simp only [form,ev,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination p i * (g i*x*rows p f b)^2 * hw +
      2*p i*w*x^2*rows p g a*rows p f b*h i

theorem completed (p a b y : ι → ℝ) (w z : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : w^2 = 1) :
    2*w*form p a b + 2*z*form p (fun i => a i-w*b i) y ≤
      form p a a + form p b b + z^2*form p y y := by
  simp only [form,ev,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have e := Hankel.squareRow (a i) (b i) z (y i) w hw
  nlinarith only [mul_nonneg (hp i) (sq_nonneg (a i-w*b i-z*y i)),
    congrArg (fun u => p i*u) e]

/-- Evaluate the discrepancy in a moment functional at a fixed support. -/
theorem pay (c m : ι → ℝ) (hm : ∀ i, |m i| ≤ 7) :
    form (fun _ => 1) c m ≤ 7 * ∑ i, |c i| := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ |1*(c i*m i)| := le_abs_self _
    _ = |m i| * |c i| := by rw [one_mul,abs_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hm i) (abs_nonneg _)

/-- The signed and unsigned decompositions of the two bad-event polynomials. -/
theorem separate (a b u w : ℝ) (hw : w = 1 ∨ w = -1) :
    (if w = 1 then a else b) + w*u^2/2 =
      (a+b)/2+w*((a-b+u^2)/2) := by
  rcases hw with rfl|rfl <;> norm_num <;> ring

#print axioms insert
#print axioms completed
#print axioms pay
#print axioms separate
end Poisson.Completion
