import AffineShiftedStrip.CartierDeletion.Frobenius
import AffineShiftedStrip.CartierDeletion.EulerLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

namespace AffineShiftedStrip.CartierDeletion
open Finset
noncomputable section

/-- A finite depth in the quadratic interval. The diagonal,
deep and shallow estimates use the same logarithmic normalization. -/
def Depth (h i e : ℝ) : Prop :=
  ∃ j a n t : ℝ, 0 ≤ j ∧ j ≤ i ∧ 3*a ≤ i-j+3 ∧ n = i-j+1-2*a ∧
    (e ≤ i-2*h ∨
      (t = i-j-a-h ∧ 2*e ≤ 2*(i-2*j+2-a)-7*n+6*t+4*j) ∨
      2*e ≤ 2*(i-2*j+2-a)-7*n+4*(i-a-h) ∨
      2*e ≤ 2*(i-2*j+2-a)-7*n)

theorem depth_bound (h i e : ℝ) (lo : 3*h ≤ 2*i) (hi : i ≤ 2*h)
    (depth : Depth h i e) : 2*e ≤ 2*i-4*h+9 := by
  obtain ⟨j,a,n,t,hj,hji,ha,hn,hd⟩ := depth
  refine CartierWindow.geometric h i j e hi hj ?_
  rcases hd with direct|⟨ht,deep⟩|shallow
  · exact .inr (.inr direct)
  · exact .inl (CartierWindow.deep _ _ _ _ _ _ _ ha hn ht deep)
  · exact .inr (.inl (CartierWindow.shallow _ _ _ _ _ _ hji hj ha hn lo shallow))

/-- Arbitrarily large lengths remove the additive constant nine. -/
theorem limiting_geometry (s K : ℝ) (hs : 3/2 ≤ s) (hi : s < 2)
    (occurs : ∀ B : ℝ, ∃ h e : ℝ, B < h ∧ 0 < h ∧ K*h ≤ e ∧ Depth h (s*h) e) :
    Geometry s K := by
  refine .inr (.inr ⟨hs,?_⟩)
  by_contra! h
  have hp : 0 < 2*K-2*s+4 := by linarith
  obtain ⟨u,e,hu,pu,ke,d⟩ := occurs (9/(2*K-2*s+4))
  have a := depth_bound _ _ _ (by nlinarith : 3*u ≤ 2*(s*u)) (by nlinarith) d
  linarith only [a,ke,(div_lt_iff₀ hp).mp hu]

def topRate (s : ℝ) := if s < 1 then ThreeStep.saving (1/7) else 3*(2-s)/4

theorem all_top (s K u : ℝ) (hi : s < 2)
    (input : (s < 1 ∧ ThreeStep.Block (1/7) u) ∨
      (1 ≤ s ∧ Geometry s K ∧ MaskPair s K 0 u)) :
    0 < topRate s ∧ u ≤ -topRate s := by
  rcases input with ⟨lo,b⟩ | ⟨lo,g,p⟩
  · rw [topRate,ite_eq_left lo]
    exact ⟨by norm_num [ThreeStep.saving], ThreeStep.block_bound _ _ le_rfl (by norm_num) b⟩
  · rw [topRate,ite_eq_right (not_lt.mpr lo)]
    exact ⟨by linarith, (top_saving s K u lo hi g (by simpa using pair s K 0 u lo p)).1⟩

theorem all_masks {ι : Type*} (I : Finset ι) (s Q : ℝ) (K w u : ι → ℝ)
    (A : ι → ℂ) (hi : s < 2) (hQ : 1 ≤ Q) (hw : ∀ i ∈ I, 0 ≤ w i)
    (ha : ∀ i ∈ I, ‖A i‖ ≤ w i * Q ^ (u i))
    (input : ∀ i ∈ I, (s < 1 ∧ ThreeStep.Block (1/7) (u i)) ∨
      (1 ≤ s ∧ Geometry s (K i) ∧ MaskPair s (K i) 0 (u i))) :
    (∑ i ∈ I, ‖A i‖) ≤ (∑ i ∈ I, w i) * Q ^ (-topRate s) := by
  rw [sum_mul]
  exact sum_le_sum fun i hi' => (ha i hi').trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hQ (all_top _ _ _ hi (input i hi')).2) (hw i hi'))

theorem endpoints : topRate (11/6) = 1/8 ∧ topRate (199/100) = 3/400 ∧ topRate 2 = 0 := by
  norm_num [topRate]

end
end AffineShiftedStrip.CartierDeletion
