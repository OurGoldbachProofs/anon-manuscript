import Mathlib
import DiagonalRamseyBookDescent.DrbSmallBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

/-- The witness for the additive recurrence, indexed by actual positive targets. -/
def smallGreedy (k l : ℕ) : ℕ := (k + l - 2).choose (k - 1)

theorem smallGreedyIndex (k l : ℕ) :
    smallGreedy (k+1) (l+1) = (k+l).choose k := by
  simp only [smallGreedy, Nat.add_sub_cancel]
  rw [show k + 1 + (l+1) - 2 = k+l by omega]

theorem smallGreedyStart (k : ℕ) :
    smallGreedy (k+1) 1 = 1 ∧ smallGreedy 1 (k+1) = 1 := by
  rw [smallGreedyIndex k 0, smallGreedyIndex 0 k]
  simp

theorem smallGreedyStep (k l : ℕ) :
    smallGreedy (k+2) (l+2) = smallGreedy (k+1) (l+2) + smallGreedy (k+2) (l+1) := by
  rw [smallGreedyIndex, smallGreedyIndex, smallGreedyIndex, Nat.succ_add,
    Nat.choose_succ_succ, Nat.succ_add, Nat.add_succ]

theorem smallGreedyExact (f : ℕ → ℕ → ℕ)
    (hf : ∀ k, f (k+1) 1 = 1 ∧ f 1 (k+1) = 1)
    (hs : ∀ k l, f (k+2) (l+2) = f (k+1) (l+2) + f (k+2) (l+1))
    (k l : ℕ) : f (k+1) (l+1) = smallGreedy (k+1) (l+1) := by
  induction k generalizing l with
  | zero => rw [(hf l).2, (smallGreedyStart l).2]
  | succ k hk =>
    induction l with
    | zero => rw [(hf (k+1)).1, (smallGreedyStart (k+1)).1]
    | succ l hl => rw [hs, smallGreedyStep, hk, hl]

theorem smallGreedyForces (k l : ℕ) :
    smallForces (smallGreedy (k+1) (l+1)) (k+1) (l+1) := by
  rw [smallGreedyIndex]
  exact smallClassical k l

theorem smallRamseyMinimal (k l n : ℕ) :
    smallForces n (k+1) (l+1) ↔ smallRamsey (k+1) (l+1) ≤ n := by
  constructor
  · exact fun h => Nat.sInf_le (s := {m | smallForces m (k+1) (l+1)}) h
  intro h g hg s hs
  have h' : smallForces (smallRamsey (k+1) (l+1)) (k+1) (l+1) :=
    Nat.sInf_mem (show {m | smallForces m (k+1) (l+1)}.Nonempty from ⟨_, smallClassical _ _⟩)
  exact h' g hg s (h.trans hs)

theorem smallRamseyPositive (k l : ℕ) : 0 < smallRamsey (k+1) (l+1) := by
  by_contra! h
  have e := (smallRamseyMinimal k l 0).2 h (fun _ _ => false) (fun _ _ => rfl) ∅ (Nat.zero_le _)
  simp [smallGood, smallClique] at e

theorem smallRamseyRecurrence (k l : ℕ) :
    smallRamsey (k + 2) (l + 2) ≤ smallRamsey (k+1) (l+2) + smallRamsey (k+2) (l+1) :=
  (smallRamseyMinimal _ _ _).1 (smallSplit (smallRamseyPositive k (l+1))
    ((smallRamseyMinimal _ _ _).2 le_rfl) ((smallRamseyMinimal _ _ _).2 le_rfl))

theorem smallGreedyDiagonal (n : ℕ) :
    4^n ≤ (2*n+1) * smallGreedy (n+1) (n+1) ∧ smallGreedy (n+1) (n+1) ≤ 4^n := by
  rw [smallGreedyIndex, ← two_mul, show 4 = 2^2 by rfl, ← pow_mul]
  refine ⟨?_, Nat.choose_le_two_pow _ _⟩
  rw [← Nat.sum_range_choose]
  have h := Finset.sum_le_card_nsmul (Finset.range (2*n+1)) (Nat.choose (2*n))
    (Nat.centralBinom n) (fun i _ => Nat.choose_le_centralBinom i n)
  rw [Finset.card_range, smul_eq_mul] at h
  exact h

theorem smallGreedySquareRoot (n : ℕ) :
    (4^n)^2 ≤ (4*(n+1)) * (smallGreedy (n+1) (n+1))^2 := by
  rw [smallGreedyIndex, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose]
  suffices h : ∀ m : ℕ, 0 < m → (4^m)^2 ≤ (4*m) * (Nat.centralBinom m)^2 by
    by_cases h0 : n = 0
    · simp [h0]
    exact (h n (by omega)).trans (by gcongr; omega)
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h0 : m = 0
    · subst m; decide
    have haux : 4 * m * (m + 1) ≤ (2*m+1)^2 := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (m + 1)^2 by positivity)
    calc
      _ = (16 * (m+1)^2) * (4^m)^2 := by ring
      _ ≤ (16 * (m+1)^2) * ((4*m) * (Nat.centralBinom m)^2) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = (16 * (m+1) * (Nat.centralBinom m)^2) * (4*m*(m+1)) := by ring
      _ ≤ (16 * (m+1) * (Nat.centralBinom m)^2) * ((2*m+1)^2) :=
        Nat.mul_le_mul_left _ haux
      _ = 4 * (m+1) * (2*(2*m+1)*Nat.centralBinom m)^2 := by ring
      _ = _ := by rw [← Nat.succ_mul_centralBinom_succ]; ring

theorem smallGreedyWall {c M : ℝ} (hc : 0 ≤ c) (hc4 : c < 4) (hM : 0 < M) :
    ∀ᶠ k : ℕ in Filter.atTop, M*c^k < (smallGreedy k k : ℝ) := by
  have limit := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (show 0 ≤ c/4 by positivity) (by linarith)
  filter_upwards [Filter.eventually_ge_atTop 1,
    limit.eventually_lt_const (show (0 : ℝ) < 1 / (8*M) by positivity)] with k hk h
  rw [pow_one, div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)] at h
  have p : (0 : ℝ) < k := by exact_mod_cast hk
  apply (mul_lt_mul_iff_of_pos_left (show (0 : ℝ) < 8*k by positivity)).mp
  calc
    _ = (k*c^k)*(8*M) := by ring
    _ < 1*4^k := h
    _ ≤ _ := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have z : 4^(n+1) ≤ 8*(n+1)*smallGreedy (n+1) (n+1) := by
        rw [pow_succ, mul_comm _ 4]
        have e := Nat.mul_le_mul_left 4 (smallGreedyDiagonal n).1
        rw [← mul_assoc] at e
        exact e.trans (Nat.mul_le_mul_right _ (by omega))
      rw [one_mul]
      exact_mod_cast z


theorem smallGreedySymmetric (k l : ℕ) :
    smallGreedy (k+1) (l+1) = smallGreedy (l+1) (k+1) := by
  rw [smallGreedyIndex, smallGreedyIndex, Nat.add_comm l k,
      ← Nat.choose_symm (show k ≤ k+l by omega), Nat.add_sub_cancel_left]

theorem smallGreedyBoundary (k : ℕ) : smallGreedy (k+1) 2 = k+1 := by
  rw [smallGreedySymmetric k 1, smallGreedyIndex]
  simp [Nat.add_comm]

theorem smallGreedySqrtBound (n : ℕ) :
    (4:ℝ)^n / Real.sqrt (4*(n+1)) ≤ (smallGreedy (n+1) (n+1) : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm _ (4 * ((n:ℝ)+1))]
  exact_mod_cast smallGreedySquareRoot n

theorem smallGreedyNoImprovement {c M : ℝ} (hc : 0 ≤ c) (hc4 : c < 4) (hM : 0 < M) :
    ¬ ∀ᶠ k : ℕ in Filter.atTop, (smallGreedy k k : ℝ) ≤ M*c^k := by
  intro h
  obtain ⟨_, hlt, hle⟩ := ((smallGreedyWall hc hc4 hM).and h).exists
  exact (not_lt.mpr hle) hlt

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.smallGreedyIndex
#print axioms DiagonalRamseyBookDescent.smallGreedyStart
#print axioms DiagonalRamseyBookDescent.smallGreedyStep
#print axioms DiagonalRamseyBookDescent.smallGreedyExact
#print axioms DiagonalRamseyBookDescent.smallGreedyForces
#print axioms DiagonalRamseyBookDescent.smallRamseyMinimal
#print axioms DiagonalRamseyBookDescent.smallRamseyPositive
#print axioms DiagonalRamseyBookDescent.smallRamseyRecurrence
#print axioms DiagonalRamseyBookDescent.smallGreedyDiagonal
#print axioms DiagonalRamseyBookDescent.smallGreedySquareRoot
#print axioms DiagonalRamseyBookDescent.smallGreedyWall
#print axioms DiagonalRamseyBookDescent.smallGreedySymmetric
#print axioms DiagonalRamseyBookDescent.smallGreedyBoundary
#print axioms DiagonalRamseyBookDescent.smallGreedySqrtBound
#print axioms DiagonalRamseyBookDescent.smallGreedyNoImprovement
