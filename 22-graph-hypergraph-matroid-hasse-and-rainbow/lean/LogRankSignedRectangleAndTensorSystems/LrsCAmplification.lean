import LogRankSignedRectangleAndTensorSystems.LrsBase
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

-- A direct potential proof of the amplification step. It does not require
-- drawing a list of independent rectangles or invoking minimax.
theorem survivalPower {a b : ℝ} (hb : 0 ≤ b) {m : ℕ} (h : 1 ≤ (m : ℝ) * (a - b)) :
    b ^ m ≤ a ^ (m + 1) := by
  have hab : b < a := sub_pos.mp (pos_of_mul_pos_right (by linarith only [h]) (Nat.cast_nonneg m))
  have ha := hb.trans hab.le
  have bound (n : ℕ) : b ^ n * (b + n * (a - b)) ≤ a ^ n * b := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : b * (b + ((n : ℝ) + 1) * (a - b)) ≤ (b + n * (a - b)) * a := by
        linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (a - b))]
      rw [pow_succ, pow_succ, Nat.cast_succ]
      linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg hb n),
        mul_le_mul_of_nonneg_right ih ha]
  rw [pow_succ]
  calc
    _ ≤ b ^ m * (b + m * (a - b)) := le_mul_of_one_le_right (pow_nonneg hb _) (by linarith)
    _ ≤ _ := bound m
    _ ≤ _ := mul_le_mul_of_nonneg_left hab.le (pow_nonneg ha _)

theorem finiteAmplification {I : Type} [Fintype I] (P N : I → ℝ) (s : I)
    (hP : 0 < P s) (hN : ∀ i, 0 ≤ N i) (hs : N s ≤ P s)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) {m : ℕ} (hm : 1 ≤ (m : ℝ))
    (step : ∀ i, 0 < P i → 0 < N i → ∃ j, 1 ≤ (m : ℝ) * (P j / P i - N j / N i)) :
    ∃ i, 0 < P i ∧ η ^ m * P s ≤ m * P i ∧ N i ≤ η * P i := by
  classical
  let A := Finset.univ.filter (fun i => 0 < P i ∧
    (N i / P i) ^ m * P s ≤ P i ∧ η ^ m * P s ≤ m * P i)
  have start : s ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hP, ?_, ?_⟩
    · exact mul_le_of_le_one_left hP.le
        (pow_le_one₀ (div_nonneg (hN s) hP.le) ((div_le_one hP).mpr hs))
    · exact (mul_le_of_le_one_left hP.le (pow_le_one₀ hη.le hη')).trans
        (le_mul_of_one_le_left hP.le hm)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image A (fun i => N i / P i) ⟨s, start⟩
  obtain ⟨hp, hpow, hmass⟩ := (Finset.mem_filter.mp hi).2
  refine ⟨i, hp, hmass, ?_⟩
  by_contra! bad
  have hn : 0 < N i := (mul_pos hη hp).trans bad
  obtain ⟨j, hj⟩ := step i hp hn
  let a := P j / P i
  let b := N j / N i
  have hb : 0 ≤ b := div_nonneg (hN j) hn.le
  have hab : b < a := sub_pos.mp (pos_of_mul_pos_right (by linarith only [hj]) (Nat.cast_nonneg m))
  have ha := hb.trans_lt hab
  have ep : a * P i = P j := div_mul_cancel₀ _ hp.ne'
  have en : b * N i = N j := div_mul_cancel₀ _ hn.ne'
  have hpj : 0 < P j := ep ▸ mul_pos ha hp
  have hratio : N j / P j = b / a * (N i / P i) := by
    rw [div_mul_div_comm, ep, en]
  have ht : (b / a) ^ m ≤ a := by
    rw [div_pow, div_le_iff₀ (pow_pos ha m), ← pow_succ']
    exact survivalPower hb hj
  have hpowj : (N j / P j) ^ m * P s ≤ P j := by
    rw [hratio, mul_pow, mul_assoc]
    exact (mul_le_mul ht hpow (by positivity) ha.le).trans_eq ep
  have hmassj : η ^ m * P s ≤ m * P j := by
    have hq := pow_le_pow_left₀ hη.le ((lt_div_iff₀ hp).mpr bad).le m
    have hx := (mul_le_mul_of_nonneg_right hq hP.le).trans hpow
    have hu : 1 ≤ (m : ℝ) * a := by
      change 1 ≤ (m : ℝ) * (a - b) at hj
      linarith only [hj, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hb]
    rw [← ep, ← mul_assoc]
    exact hx.trans (le_mul_of_one_le_left hp.le hu)
  have hji := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj, hpowj, hmassj⟩)
  rw [hratio] at hji
  exact (not_lt_of_ge hji) (mul_lt_of_lt_one_left (div_pos hn hp) ((div_lt_one ha).mpr hab))

end LogRankSignedRectangleAndTensorSystems
