import ExactOddAsymptotic.Averaging.Projection
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Averaging.Accounting

open ExactOddAsymptotic.Averaging.Projection

/-- Disjoint supports after the residue projection pay for the original
second moment. Here the mass cap times the loss can be exactly one. -/
theorem restore {ι α : Type*} (cosets : Finset ι) (points : Finset α)
    (p : ι → ℝ) (f : ι → α → ℝ) (loss saving : ℝ)
    (hp : ∀ i ∈ cosets, 0 ≤ p i) (hs : 0 ≤ saving)
    (mass : ∑ i ∈ cosets, p i ≤ 1) (cap : ∀ i ∈ cosets, p i * loss ≤ 1)
    (norm : ∀ i ∈ cosets, (∑ x ∈ points, (f i x)^2) ≤ loss * saving)
    (disjoint : ∀ x ∈ points, ∀ i ∈ cosets, ∀ j ∈ cosets, i ≠ j → f i x * f j x = 0) :
    (∑ x ∈ points, (∑ i ∈ cosets, p i * f i x)^2) ≤ saving := by
  have square (x : α) (hx : x ∈ points) :
      (∑ i ∈ cosets, p i * f i x)^2 = ∑ i ∈ cosets, (p i * f i x)^2 := by
    apply disjoint_square
    intro i hi j hj h
    rw [mul_mul_mul_comm, disjoint x hx i hi j hj h, mul_zero]
  rw [Finset.sum_congr rfl square, Finset.sum_comm]
  calc
    _ ≤ ∑ i ∈ cosets, p i * saving := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp_rw [mul_pow, ← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (norm i hi) (sq_nonneg (p i))).trans
      rw [show p i ^ 2 * (loss * saving) = p i * saving * (p i * loss) by ring]
      exact (mul_le_mul_of_nonneg_left (cap i hi) (mul_nonneg (hp i hi) hs)).trans
        (by rw [mul_one])
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right mass hs).trans (by rw [one_mul])

theorem lowTransfer (m s c e r : Int)
    (len : s+5*(c-1) < m) (top : m ≤ s+5*c) (wide : 2*s ≥ m)
    (tiny : 2*r < c) (hr : 1 ≤ r) (slot : 20*r ≤ e) :
    r < c ∧ 2*s-5*r ≥ m-5*r ∧ 2*(r+1)+(10*r+5)-2*e ≤ -e ∧
      0 ≤ m-(s+5*(c-1)) ∧ m-(s+5*(c-1)) ≤ 5 := by omega

/-- Cube density after four squarings. -/
theorem cube (x y z t u : ℝ) (h₁ : x^2 ≤ y) (h₂ : y^2 ≤ z)
    (h₃ : z^2 ≤ t) (h₄ : t^2 ≤ u) : x^16 ≤ u := by
  have h (a b : ℝ) (he : 0 ≤ a) (hle : a ≤ b) : a^2 ≤ b^2 :=
    by rw [sq, sq]; exact mul_self_le_mul_self he hle
  have h₅ := (h _ _ (sq_nonneg _) h₁).trans h₂
  have h₆ := (h _ _ (sq_nonneg _) h₅).trans h₃
  have h₇ := (h _ _ (sq_nonneg _) h₆).trans h₄
  convert h₇ using 1
  ring

theorem bilinear (u v r d o : ℝ) :
    (u-1/3)*(v-1/3) - (u-r)*(d-1/3) - ((r-1/3)*(v-1/3)+o)
      = (u-r)*(v-d)-o := by ring

theorem low (u v c b z g : ℝ)
    (h : g*(z-1/3) = u*z-c*(u+z)+b) :
    (u*v-c*(u+v)+b-g*(v-1/3))*(z-1/3) =
      (u*(1/3)-c*(u+1/3)+b)*(z-v) := by
  have ht := congrArg (fun a : ℝ => a*(v-1/3)) h
  linarith only [ht]

end ExactOddAsymptotic.Averaging.Accounting
