import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeFanSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

theorem edgeFan_exponential {k : ℕ} (hk : 8 ≤ k) :
    k + (k ^ 2 + 1) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith only [ih, Nat.mul_le_mul_right k hk, hk]

theorem edgeFactorial_cut {k b m : ℕ}
    (hk : 0 < k) (hn : k + b < 2 ^ k) (hm : k ^ 2 < m) :
    (k + b).factorial < 2 ^ (m - 1) * b.factorial := by
  have hf := Nat.factorial_mul_descFactorial (Nat.le_add_right k b)
  rw [Nat.add_sub_cancel_left] at hf
  rw [← hf, Nat.mul_comm]
  apply Nat.mul_lt_mul_of_pos_right _ (Nat.factorial_pos _)
  calc
    _ ≤ (k + b) ^ k := Nat.descFactorial_le_pow _ _
    _ < (2 ^ k) ^ k := Nat.pow_lt_pow_left hn hk.ne'
    _ = 2 ^ (k ^ 2) := by rw [← pow_mul, sq]
    _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)

theorem edgeBaseline_factorial {n m : ℕ} (hn : 4 ≤ n) (hm : m - 1 ≤ 2 * (n - 4)) :
    2 ^ (m - 1) ≤ n.factorial := by
  calc
    _ ≤ 2 ^ (2 * (n - 4)) := Nat.pow_le_pow_right (by decide) hm
    _ = 4 ^ (n - 4) := by rw [pow_mul]; rfl
    _ ≤ (4 : ℕ).factorial * 4 ^ (n - 4) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ n.factorial := Nat.factorial_mul_pow_sub_le_factorial hn

theorem edgeBaseline_density {n m : ℕ} (hn : 9 ≤ n) (hm : m ≤ 2 * n) :
    2 * m ≤ n.choose 2 := by
  rw [Nat.choose_two_right]
  have H := Nat.mul_le_mul_left n (show 8 ≤ n - 1 by omega)
  omega

theorem edgeFan_low_budget {k m : ℕ} (hk : 8 ≤ k) (hm : m ≤ k.choose 2 + (k ^ 2 + 1)) :
    2 ^ (m - 1) ≤ (k + (k ^ 2 + 1)).factorial ∧
    2 * m ≤ (k + (k ^ 2 + 1)).choose 2 := by
  have hh : k.choose 2 ≤ k ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact ⟨edgeBaseline_factorial (by omega) (by omega), edgeBaseline_density (by omega) (by omega)⟩

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem edgeLeafFan_threshold (G : SimpleGraph V) (x : V)
    (hk : 8 ≤ Fintype.card V) (hw : Fintype.card W = Fintype.card V ^ 2 + 1) :
    (Fintype.card (V ⊕ W)).factorial <
      2 ^ ((edgeFamily (edgeLeafFan G x W)).card - 1) *
      Nat.card (edgeLeafFan G x W ≃g edgeLeafFan G x W) := by
  rw [Fintype.card_sum, ← edgeAutCount_eq]
  refine lt_of_lt_of_le (edgeFactorial_cut (by omega) ?_ ?_)
    (Nat.mul_le_mul_left _ (edgeLeafFan_aut G x))
  · rw [hw]
    exact edgeFan_exponential hk
  · exact (show Fintype.card V ^ 2 < Fintype.card W by omega).trans_le (edgeLeafFan_lower G x)

theorem edgeLeafFan_baselines (G : SimpleGraph V) (x : V)
    (hk : 8 ≤ Fintype.card V) (hw : Fintype.card W = Fintype.card V ^ 2 + 1) :
    2 ^ ((edgeFamily (edgeLeafFan G x W)).card - 1) ≤ (Fintype.card (V ⊕ W)).factorial ∧
    2 * (edgeFamily (edgeLeafFan G x W)).card ≤ (Fintype.card (V ⊕ W)).choose 2 := by
  rw [Fintype.card_sum, edgeLeafFan_count, hw]
  exact edgeFan_low_budget hk (Nat.add_le_add_right (edgeFamily_bound G) _)

-- For every k-point core and every attachment point, the symmetry threshold
-- certifies the fan even though neither unweighted inequality can fire.
theorem edgeLeafFan_reconstruction (G : SimpleGraph V) (x : V)
    (hk : 8 ≤ Fintype.card V) (hw : Fintype.card W = Fintype.card V ^ 2 + 1) :
    EdgeReconstructible (edgeLeafFan G x W) :=
  edgeMuller_refined _ (edgeLeafFan_threshold G x hk hw)

end GraphReconstructionDeckAndAlgebraicSystems
