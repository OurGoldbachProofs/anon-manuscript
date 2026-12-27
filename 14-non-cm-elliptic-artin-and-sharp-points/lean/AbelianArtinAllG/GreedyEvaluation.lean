import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.GreedyEvaluation

/-- Cumulative rank up to each prefix of the height order. -/
def jumps (r : ℕ → ℕ) (n : ℕ) :=
  (Finset.range n).filter fun i => r i < r (i+1)

theorem achieved (r : ℕ → ℕ) (start : r 0 = 0) (mono : Monotone r)
    (step : ∀ i, r (i+1) ≤ r i+1) (n : ℕ) :
    (jumps r n).card = r n := by
  induction n with
  | zero => simp [jumps,start]
  | succ n h =>
    unfold jumps at h ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    have hn : n ∉ (Finset.range n).filter fun i => r i < r (i+1) := by simp
    have a := step n
    have b : r n ≤ r (n+1) := mono (Nat.le_succ n)
    split
    · rw [Finset.card_insert_of_notMem hn,h]
      omega
    · omega

theorem quantile (r : ℕ → ℕ) (start : r 0 = 0) (mono : Monotone r)
    (step : ∀ i, r (i+1) ≤ r i+1) (k N : ℕ) (h : k ≤ r N) :
    k ≤ (jumps r N).card := by rw [achieved r start mono step]; exact h

theorem prefix_subset (r : ℕ → ℕ) (i j : ℕ) (h : i ≤ j) : jumps r i ⊆ jumps r j := by
  unfold jumps
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.range_mono h (Finset.mem_filter.mp hv).1,
    (Finset.mem_filter.mp hv).2⟩

theorem strictly_cheaper {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    1/(1+a) < b*(1-(1-1/b)^(1+a))/(1+a) := by
  have bp : 0 < b := by linarith
  have xp : 0 < 1-1/b := sub_pos.mpr ((div_lt_iff₀ bp).mpr (by linarith))
  have xu : 1-1/b < 1 := sub_lt_self _ (by positivity)
  have lt := Real.rpow_lt_rpow_of_exponent_gt xp xu (show (1:ℝ) < 1+a by linarith)
  rw [Real.rpow_one] at lt
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < 1+a)).mpr
  have eq : b*(1/b) = 1 := by field_simp
  nlinarith [mul_lt_mul_of_pos_left lt bp]

theorem scale_gap {g : ℝ} (h : 1 < g) (a : ℝ) (ha : 0 < a) :
    0 < g^(1+a)-g := by
  have hv := Real.rpow_lt_rpow_of_exponent_lt h (show (1:ℝ) < 1+a by linarith)
  rw [Real.rpow_one] at hv
  exact sub_pos.mpr hv

end AbelianArtinAllG.GreedyEvaluation

#print axioms AbelianArtinAllG.GreedyEvaluation.achieved
#print axioms AbelianArtinAllG.GreedyEvaluation.quantile
#print axioms AbelianArtinAllG.GreedyEvaluation.prefix_subset
#print axioms AbelianArtinAllG.GreedyEvaluation.strictly_cheaper
#print axioms AbelianArtinAllG.GreedyEvaluation.scale_gap
