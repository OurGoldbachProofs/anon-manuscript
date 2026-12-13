import Reciprocity
import Coordinates
import Product

open Polynomial Finset
noncomputable section
namespace Top3
local notation "R" => Polynomial (ZMod 3)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
  [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  {D B C β b : R} {M : ℕ}

namespace Coordinates

variable (c : Coordinates D F)

/-- The product quadratic character of the shifted discriminant. -/
def weight (β d x : R) : ℂ :=
  ∏ i, (quadraticChar (F i) (c.reduce (x - β) i ^ 2 - c.reduce d i ^ 2) : ℂ)

/-- Translate by β after completion. The CRT twists are absorbed in component. -/
theorem completeSum (hd : D ≠ 0) (h2 : ∀ i, (2 : F i) ≠ 0)
    (β d h : R) (hu : ∀ i, c.reduce d i ≠ 0) :
    (∑ x : Box D.natDegree, c.weight β d x.val * psi D (h * x.val)) =
    psi D (h * β) * ∏ i, klFactor (c.component i) (c.reduce h i * c.reduce d i) := by
  rw [← productCollapse c.component (c.componentNontrivial hd) h2 (c.reduce h) (c.reduce d) hu,
    mul_sum]
  apply Fintype.sum_equiv (c.reps.trans (Equiv.subRight (c.reduce β)))
  intro x
  have he : (c.reps.trans (Equiv.subRight (c.reduce β))) x = c.reduce (x.val - β) :=
    (map_sub c.reduce x.val β).symm
  rw [he, show h * x.val = h * β + h * (x.val - β) by ring, psiAdd,
    c.splitPhase (h * (x.val - β)), map_mul]
  unfold weight
  simp only [Pi.mul_apply]
  ring

end Coordinates

/-- Signed top-edge character sum. The normalization is 3^(M-r) with r = 3M-2. -/
theorem poissonKloosterman (c : Coordinates (P B C) F)
    (h0 : B.eval 0 ≠ 0)
    (hm : 1 ≤ M) (hb : B.natDegree ≤ M - 1) (hc : C.natDegree = M - 1)
    (hc0 : C ≠ 0) (hbc : IsCoprime B C)
    (hβ : P B C ∣ C * β - B ^ 2) (hi : C ∣ B * b - 1) :
    (-1 : ℂ) ^ (M + (P B C).natDegree) * (∑ x : Box M, c.weight β (X ^ M) x.val) =
      (-1 : ℂ) ^ (M + (P B C).natDegree) * ((3 : ℂ) ^ (2 * M - 2))⁻¹ *
      ∑ h : Box (2 * M - 2), psi C (-h.val * b) *
        ∏ i, klFactor (c.component i) (c.reduce h.val i * c.reduce (X ^ M) i) := by
  have hr := topDegree hm hb hc hc0
  have hd : P B C ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hr
    omega
  have hp := poisson hd (show M ≤ (P B C).natDegree by omega) (c.weight β (X ^ M))
  rw [show (P B C).natDegree - M = 2 * M - 2 by omega] at hp
  rw [mul_assoc]
  congr 1
  have hn := pow_ne_zero (2 * M - 2) (by norm_num : (3 : ℂ) ≠ 0)
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn, hp]
  refine sum_congr rfl fun h _ => ?_
  have hu := c.unitShift (by simp [P, h0]) M
  rw [c.completeSum hd c.oddCoordinate β _ _ hu,
    topReciprocity hm hb hc hc0 hbc hβ hi (mem_degreeLT.mp h.property)]

end Top3
