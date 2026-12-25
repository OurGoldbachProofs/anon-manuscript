import TwistCompatibility.Elliptic.Character.Expansion

noncomputable section
namespace TwistCompatibility.Elliptic.Phase.System
open Matrix Finset TwistCompatibility.Upstream.Frequency
open scoped Classical

variable {ι ο K : Type} [Fintype ι] [Fintype ο] [Field K] [Fintype K] [CharP K 2]
variable (D : System ι ο K)

/-- Remove simultaneous zeros one at a time by character inversion.
Both constant terms are absorbed into the unrestricted function of the first variable. -/
theorem select_bound (M : Matrix ι ι K) (S : Finset ι)
    (f g : (ι → K) → K) (hg : ∀ x y, g (x+y) = g x + g y) :
    |gated M D.R D.a D.b f g (D.select S)| ≤ 2^S.card * gated M D.R 0 0 0 0 1 := by
  induction S using Finset.induction_on generalizing f g with
  | empty =>
    rw [show D.select ∅ = 1 by ext; simp [select], card_empty, pow_zero, one_mul]
    exact gated_bound M D.R D.a D.b f g hg
  | @insert j S hj ih =>
    let L := fun z w x => f x + z * ((D.W *ᵥ x) j + D.c j) + w * D.d j
    let R := fun w y => g y + w * (D.W *ᵥ y) j
    let H := fun z w => gated M D.R D.a D.b (L z w) (R w) (D.select S)
    let q : ℤ := Fintype.card K
    have identity (x y : ι → K) (z w : K) :
        y ⬝ᵥ (M *ᵥ x) + L z w x + R w y =
          y ⬝ᵥ (M *ᵥ x) + f x + g y +
          z * ((D.W *ᵥ x) j + D.c j) + w * ((D.W *ᵥ y) j + D.d j) := by
      unfold L R
      ring
    have he : (∑ z, ∑ w, H z w) = q*q *
        (gated M D.R D.a D.b f g (D.select S) - gated M D.R D.a D.b f g (D.select (insert j S))) := by
      unfold H gated
      simp_rw [← sum_sub_distrib, mul_sum]
      conv_lhs =>
        arg 2; ext
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      conv_lhs =>
        arg 2; ext
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      by_cases hc : D.R *ᵥ x = D.a ∧ D.R *ᵥ y = D.b
      · simp only [ite_eq_left hc, identity, χ_add, ← mul_sum, ← sum_mul, orth1]
        simp only [select, forall_mem_insert, q]
        by_cases hx : (D.W *ᵥ x) j + D.c j = 0 <;> by_cases hy : (D.W *ᵥ y) j + D.d j = 0 <;>
          simp [hx, hy]
        ring_nf
      · simp [hc]
    have h0 := ih f g hg
    have h : |∑ z, ∑ w, H z w| ≤ q*q * (2^S.card * gated M D.R 0 0 0 0 1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_assoc]
      refine (sum_le_card_nsmul _ _ (q * (2^S.card * gated M D.R 0 0 0 0 1)) ?_).trans
        (by simp [q])
      intro z _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply le_trans (sum_le_sum fun w _ => ih (L z w) (R w) (by
        intro x y
        simp [R, hg, mulVec_add, mul_add]
        ring))
      simp [q]
    have hp : 0 < q*q := by unfold q; positivity
    rw [he, abs_mul, abs_of_pos hp] at h
    have h' := le_of_mul_le_mul_left h hp
    rw [card_insert_of_notMem hj, pow_succ]
    rw [abs_le] at h0 h' ⊢
    constructor <;> linarith

theorem scaled_bound (t : ι → K) :
    (Fintype.card K : ℤ) ^ (2 * Fintype.card ο) * D.contribution t ≤
      2 ^ Fintype.card ι * (Fintype.card K : ℤ) ^
        (2*(Fintype.card ι + Fintype.card ο) - (D.border t).rank) := by
  obtain ⟨s,hs⟩ := roots t
  rw [D.contribution_eq t s hs]
  have h := D.select_bound (D.M t) D.low (D.fx t s) (D.gy t s) (D.gy_add t s)
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by positivity)).trans ?_
  rw [mul_left_comm, border_value]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by decide) (card_le_univ D.low)) (by positivity)

end TwistCompatibility.Elliptic.Phase.System
