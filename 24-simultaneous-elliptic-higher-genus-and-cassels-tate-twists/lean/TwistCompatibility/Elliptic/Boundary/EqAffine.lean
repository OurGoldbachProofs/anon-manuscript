import TwistCompatibility.Upstream.FourierTrace

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency

variable {K : Type} [Field K] [Fintype K] [CharP K 2]
  {I J W : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def affineMask (B : Matrix W I K) (b c : W → K) (s : Finset W) (x y : I → K) : ℤ :=
  if ∀ j ∈ s, (B *ᵥ x) j ≠ b j ∨ (B *ᵥ y) j ≠ c j then 1 else 0

/-- Inclusion and exclusion on affine restrictions. The indicator that both
coordinates vanish is expanded in two further frequencies, leaving the
quadratic matrix unchanged. -/
theorem affine_bound (M : Matrix I I K) (C : Matrix J I K) (a b : J → K)
    (B : Matrix W I K) (c d : W → K) (s : Finset W)
    (f g : (I → K) → K) (hg : ∀ x y, g (x+y) = g x + g y) :
    |gated M C a b f g (affineMask B c d s)| ≤ 2^s.card * gated M C 0 0 0 0 1 := by
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    rw [show affineMask B c d ∅ = 1 by ext; simp [affineMask],card_empty,pow_zero,one_mul]
    exact gated_bound M C a b f g hg
  | @insert j s hj ih =>
    let T := fun (z w : K) x => f x + z * ((B *ᵥ x) j - c j) - w * d j
    let V := fun (w : K) y => g y + w * (B *ᵥ y) j
    let H := fun z w => gated M C a b (T z w) (V w) (affineMask B c d s)
    let q : ℤ := Fintype.card K
    have hχ (z w : K) (x y : I → K) :
        χ (y ⬝ᵥ (M *ᵥ x) + T z w x + V w y) =
        χ (y ⬝ᵥ (M *ᵥ x) + f x + g y) * χ (z * ((B *ᵥ x) j - c j)) *
          χ (w * ((B *ᵥ y) j - d j)) := by
      rw [← χ_add,← χ_add]
      congr 1
      unfold T V
      ring
    have E : (∑ z, ∑ w, H z w) = q*q *
        (gated M C a b f g (affineMask B c d s) -
          gated M C a b f g (affineMask B c d (insert j s))) := by
      unfold H gated
      simp_rw [← sum_sub_distrib,mul_sum]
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
      by_cases hc : C *ᵥ x = a ∧ C *ᵥ y = b
      · simp only [ite_eq_left hc,hχ,← mul_sum,← sum_mul,orth1,sub_eq_zero]
        simp only [affineMask,forall_mem_insert,q]
        by_cases hx : (B *ᵥ x) j = c j <;> by_cases hy : (B *ᵥ y) j = d j <;>
          simp [hx,hy]
        ring_nf
      · simp [hc]
    have bound := ih f g hg
    have h : |∑ z, ∑ w, H z w| ≤ q*q * (2^s.card * gated M C 0 0 0 0 1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_assoc]
      refine (sum_le_card_nsmul _ _ (q * (2^s.card * gated M C 0 0 0 0 1)) ?_).trans (by simp [q])
      intro z _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply le_trans (sum_le_sum fun w _ => ih (T z w) (V w) (by
        intro x y; simp [V,hg,mulVec_add,mul_add]; ring))
      simp [q]
    have hp : 0 < q*q := by unfold q; positivity
    rw [E,abs_mul,abs_of_pos hp] at h
    have h' := le_of_mul_le_mul_left h hp
    rw [card_insert_of_notMem hj,pow_succ]
    rw [abs_le] at bound h' ⊢
    constructor <;> linarith

end TwistCompatibility.Elliptic.Boundary.EqNine
