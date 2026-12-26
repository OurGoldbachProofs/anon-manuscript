import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OverweightSieve

variable {ι κ : Type*}

/-- Diagonalization of a finite weighted incidence kernel. -/
theorem diagonal (s : Finset ι) (t : Finset κ) (w : ι → ℝ) (f : κ → ι → ℝ)
    (g : κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (∑ r ∈ t, g r * f r i * f r j)) =
    ∑ r ∈ t, g r * (∑ i ∈ s, w i * f r i)^2 := by
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The divisor coordinates of a Selberg weight give the reciprocal cost. -/
theorem cost (s : Finset ι) (w h μ : ι → ℝ) (f K : ι → ι → ℝ)
    {H : ℝ} (hp : H ≠ 0) (total : ∑ r ∈ s, h r = H)
    (pos : ∀ r ∈ s, h r ≠ 0) (sign : ∀ r ∈ s, μ r ^ 2 = 1)
    (coord : ∀ r ∈ s, (∑ i ∈ s, w i * f r i) = μ r * h r / H)
    (gram : ∀ i ∈ s, ∀ j ∈ s, K i j =
      ∑ r ∈ s, (h r)⁻¹ * f r i * f r j) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j) = H⁻¹ := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, w i * w j *
        (∑ r ∈ s, (h r)⁻¹ * f r i * f r j) :=
      Finset.sum_congr rfl fun i hi =>
        Finset.sum_congr rfl fun j hj => by rw [gram i hi j hj]
    _ = ∑ r ∈ s, (h r)⁻¹ * (∑ i ∈ s, w i * f r i)^2 :=
      diagonal s s w f (fun r => (h r)⁻¹)
    _ = ∑ r ∈ s, h r * (H⁻¹)^2 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [coord r hr, div_pow, mul_pow, sign r hr]
      have ht := pos r hr
      rw [one_mul, div_eq_mul_inv, ← mul_assoc, sq (h r), ← mul_assoc, inv_mul_cancel₀ ht, one_mul, inv_pow]
    _ = H⁻¹ := by rw [← Finset.sum_mul, total, sq, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

/-- Upper bound with an error term for the total mass on surviving points. -/
theorem sieve (s : Finset ι) (t : Finset κ) (w : ι → ℝ)
    (f : κ → ι → ℝ) (B P : κ → ℝ) (K E : ι → ι → ℝ)
    {A H : ℝ} (mass : ∀ x ∈ t, 0 ≤ B x)
    (cover : ∀ x ∈ t, P x ≤ (∑ i ∈ s, w i * f x i)^2)
    (distribution : ∀ i ∈ s, ∀ j ∈ s,
        (∑ x ∈ t, B x * f x i * f x j) = A * K i j + E i j)
    (evaluation : (∑ i ∈ s, ∑ j ∈ s, w i * w j * K i j) = H⁻¹) :
    (∑ x ∈ t, B x * P x) ≤ A * H⁻¹ +
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * E i j := by
  refine (Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (cover x hx) (mass x hx)).trans_eq ?_
  rw [← diagonal s t w f B, ← evaluation, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => by rw [distribution i hi j hj]; ring

theorem separation {main pos err cross sieveBound : ℝ}
    (hc : 4 * pos + 2 * err < main)
    (h : main - err ≤ cross) (hs : sieveBound ≤ 4 * pos + err) :
    0 < cross - sieveBound := by
  linarith

end OverweightSieve
#print axioms OverweightSieve.diagonal
#print axioms OverweightSieve.cost
#print axioms OverweightSieve.sieve
#print axioms OverweightSieve.separation
