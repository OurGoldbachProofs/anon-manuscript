import ZariskiCancellationCharZeroDimThree.ZczCEquation
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

def v (a d h : R) := a^2*h-d^2
def cap (b c h : R) := c^2-b^2*h
def alpha (a b d : R) := a^2*(1-2*b*d)
def beta (a b d h : R) := d^2*(3+2*b*d)+alpha a b d*h
def centerF (a b c d h : R) := h-(d*c-a*b*h)^2
def centerJ (a b c d h : R) := d*b-(d*c-a*b*h)*(a*b)

theorem baseRelation (a b c d : R) (det : a*c-b*d = 1) :
    (a*b)*(d*c) = d*b*(d*b+1) := by
  linear_combination b*d*det

theorem principalFirst (a b c d h : R) (det : a*c-b*d = 1) :
    centerF a b c d h = cap b c h * v a d h := by
  unfold centerF cap v
  linear_combination -h*(a*c-b*d+1)*det

theorem principalSecond (a b c d h : R) (det : a*c-b*d = 1) :
    centerJ a b c d h = b^2 * v a d h := by
  unfold centerJ v
  linear_combination -d*b*det

theorem bezoutCenter (a b c d h : R) (det : a*c-b*d = 1) :
    alpha a b d * cap b c h + beta a b d h * b^2 = 1 := by
  unfold beta alpha cap
  linear_combination (1-2*b*d)*(a*c+1+b*d)*det

theorem principalReverse (a b c d h : R) (det : a*c-b*d = 1) :
    alpha a b d * centerF a b c d h + beta a b d h * centerJ a b c d h = v a d h := by
  rw [principalFirst _ _ _ _ _ det, principalSecond _ _ _ _ _ det, ← mul_assoc, ← mul_assoc,
    ← add_mul, bezoutCenter _ _ _ _ _ det, one_mul]

theorem principalIdeal (a b c d h : R) (det : a*c-b*d = 1) :
    Ideal.span {centerF a b c d h,centerJ a b c d h} = Ideal.span {v a d h} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases hx with rfl|hx
    · exact Ideal.mem_span_singleton.mpr ⟨cap b c h, by rw [principalFirst _ _ _ _ _ det, mul_comm]⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact Ideal.mem_span_singleton.mpr ⟨b^2, by rw [principalSecond _ _ _ _ _ det, mul_comm]⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [← principalReverse _ _ _ _ _ det]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

end ZariskiCancellationCharZeroDimThree.Stable
