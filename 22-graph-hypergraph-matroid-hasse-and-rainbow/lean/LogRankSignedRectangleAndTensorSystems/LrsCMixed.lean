import LogRankSignedRectangleAndTensorSystems.LrsBase
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type}

def SignTable (S : Matrix X Y ℝ) : Prop := ∀ x y, S x y ^ 2 = 1

theorem signTable_of_binary {M : Matrix X Y ℝ} (h : Binary M) :
    SignTable (Matrix.of fun i j => 1 - 2 * M i j) := by
  intro i j
  change (1 - 2 * M i j) ^ 2 = 1
  rcases h i j with e | e <;> rw [e] <;> norm_num

-- Song–Zhang, Lemma 3.4. The sign constraint on all four corners is essential.
theorem mixedFourCorner {s h l w : ℝ} (h₀ : s ^ 2 = 1)
    (h₁ : (s - 2 * h) ^ 2 = 1) (h₂ : (s - 2 * l) ^ 2 = 1)
    (h₃ : (s - 2 * h - 2 * l + 4 * w) ^ 2 = 1) :
    h * l + s * w + 2 * w ^ 2 = 2 * h * w + 2 * l * w := by
  linarith only [h₀, h₁, h₂, h₃]

noncomputable def anchorPair [Fintype X] [Fintype Y]
    (c : X → ℝ) (d : Y → ℝ) (f : X → Y → ℝ) : ℝ :=
  ∑ t, ∑ z, c t * d z * f t z

-- Inverse-coordinate contractions are evaluated before summing the lists.
theorem mixedListIdentity [Fintype X] [Fintype Y] (s : ℝ)
    (h c : X → ℝ) (l d : Y → ℝ) (w : X → Y → ℝ)
    (h₀ : s ^ 2 = 1) (h₁ : ∀ t, (s - 2 * h t) ^ 2 = 1)
    (h₂ : ∀ z, (s - 2 * l z) ^ 2 = 1)
    (h₃ : ∀ t z, (s - 2 * h t - 2 * l z + 4 * w t z) ^ 2 = 1) :
    (∑ t, c t * h t) * (∑ z, d z * l z) + s * anchorPair c d w +
      2 * anchorPair c d (fun t z => w t z ^ 2) =
    2 * anchorPair c d (fun t z => h t * w t z) +
      2 * anchorPair c d (fun t z => l z * w t z) := by
  unfold anchorPair
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => ?_
  have key := mixedFourCorner h₀ (h₁ t) (h₂ z) (h₃ t z)
  linarith only [congrArg (fun a : ℝ => c t * d z * a) key]

theorem signTableMixed [Fintype X] [Fintype Y]
    {S : Matrix X Y ℝ} (hS : SignTable S) (x : X) (y : Y) (c : X → ℝ) (d : Y → ℝ) :
    let h := fun t => (S x y - S t y) / 2
    let l := fun z => (S x y - S x z) / 2
    let w := fun t z => (S x y - S t y - S x z + S t z) / 4
    (∑ t, c t * h t) * (∑ z, d z * l z) + S x y * anchorPair c d w +
      2 * anchorPair c d (fun t z => w t z ^ 2) =
    2 * anchorPair c d (fun t z => h t * w t z) +
      2 * anchorPair c d (fun t z => l z * w t z) := by
  intro h l w
  refine mixedListIdentity _ _ _ _ _ _ (hS x y) ?_ ?_ ?_
  · intro t
    rw [show S x y - 2 * h t = S t y by unfold h; ring]
    exact hS t y
  · intro z
    rw [show S x y - 2 * l z = S x z by unfold l; ring]
    exact hS x z
  · intro t z
    rw [show S x y - 2 * h t - 2 * l z + 4 * w t z = S t z by unfold h l w; ring]
    exact hS t z

end LogRankSignedRectangleAndTensorSystems
