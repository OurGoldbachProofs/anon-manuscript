module

public import InterlacingAndEntropy.SpectralNilli
public import InterlacingAndEntropy.SpectralCycles

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {A : Matrix V V ℝ}

open SimpleGraph

omit [Fintype V] [DecidableEq V] in
theorem length_by_height {G : SimpleGraph V} (p : V → ℕ)
    (hp : ∀ i j, G.Adj i j → p i ≤ p j + 1)
    {x y : V} (w : G.Walk x y) : p x ≤ p y + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rw [Walk.length_cons]
    have := hp _ _ h
    omega

theorem opposite_twelve : 6 ≤ (cycleGraph 12).dist 0 6 := by
  let p : Fin 12 → ℕ := fun i => max (6 - i.val) (i.val - 6)
  have hp : ∀ i j, (cycleGraph 12).Adj i j → p i ≤ p j + 1 := by
    unfold p
    decide +kernel
  have hc := connected_cycleGraph_add_one (n := 11)
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist 0 6
  have h := length_by_height p hp w
  rw [hw] at h
  change 6 ≤ 0 + (cycleGraph 12).dist 0 6 at h
  rwa [zero_add] at h

def left12 (i : Fin 12) : ℝ := if i.val ≤ 2 ∨ 10 ≤ i.val then 1 else 0
def right12 (i : Fin 12) : ℝ := if 4 ≤ i.val ∧ i.val ≤ 8 then 1 else 0

theorem row_twelve (f : Fin 12 → ℝ) (i : Fin 12) :
    ((cycleGraph 12).adjMatrix ℝ *ᵥ f) i = f (i-1) + f (i+1) := by
  rw [adjMatrix_mulVec_apply, cycleGraph_neighborFinset (n := 10)]
  exact sum_pair (by revert i; decide +kernel)

set_option maxHeartbeats 1000000 in
theorem twelve_pair :
    left12 ⬝ᵥ left12 = 5 ∧ right12 ⬝ᵥ right12 = 5 ∧ left12 ⬝ᵥ right12 = 0 ∧
    left12 ⬝ᵥ (cycleGraph 12).adjMatrix ℝ *ᵥ right12 = 0 ∧
    left12 ⬝ᵥ (cycleGraph 12).adjMatrix ℝ *ᵥ left12 = 8 ∧
    right12 ⬝ᵥ (cycleGraph 12).adjMatrix ℝ *ᵥ right12 = 8 := by
  simp only [dotProduct, row_twelve]
  simp +decide [Fin.sum_univ_succ, left12, right12]
  norm_num

theorem twelve_nilli :
    let l := ((cycleGraph 12).isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, by simp⟩
    2 * Real.sqrt ((2 : ℝ) - 1) - (2 * Real.sqrt ((2 : ℝ) - 1) - 1) / 2 = 3/2 ∧
      (3:ℝ)/2 < 8/5 ∧ 8/5 ≤ l := by
  intro l
  obtain ⟨hx, hy, ho, ha, hu, hv⟩ := twelve_pair
  refine ⟨by norm_num, by norm_num, ?_⟩
  apply second_two_vectors _ _ left12 right12 _ _ ho ha
  · rw [hx, hu]; norm_num
  · rw [hy, hv]; norm_num
  · exact fun h => by simp [h] at hx
  · exact fun h => by simp [h] at hy

end InterlacingAndEntropy.Spectral
