import CondensedDeep.IdentityCubic

noncomputable section
open Module Finset
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
open CondensedDeep CondensedDeep.Grass
namespace CondensedDeepExt.C3Tail

/-- One bin covers entries of magnitude between b/H and 2b/H.
The identity block has at least b³ rows. -/
def mask {ι : Type} [DecidableEq ι] (C : ι → ι → ℕ) (H t : ℕ) (i j : ι) : ℝ :=
  if i ≠ j ∧ C i j ≠ 0 ∧ Nat.log 2 (C i j) = t then (C i j : ℝ) / H else 0

lemma cubic_block (b : ℕ) :
    (((b^3 : ℕ) : ℝ)) ^ (2 - (1:ℝ)/3) = (b:ℝ)^5 := by
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    show ((3:ℕ):ℝ)*(2-1/3) = (↑(5:ℕ):ℝ) by norm_num, Real.rpow_natCast]

lemma cut_budget {b g m L H : ℕ} {a K : ℝ} (hg : g * b^3 ≤ 2*m)
    (hK : 0 ≤ K) (hk : a ≤ K*(b:ℝ)^5) :
    (2*(g:ℝ))^2 * (((L:ℝ)+1)*(2*b/H)) * a ≤
      32*(m:ℝ)^2 * ((L:ℝ)+1) * K / H := by
  have he : (g:ℝ)*b^3 ≤ 2*m := by exact_mod_cast hg
  calc
    _ ≤ (2*(g:ℝ))^2 * (((L:ℝ)+1)*(2*b/H)) * (K*(b:ℝ)^5) := by gcongr
    _ = 8*((g:ℝ)*b^3)^2 * ((L:ℝ)+1) * K / H := by ring
    _ ≤ 8*(2*(m:ℝ))^2 * ((L:ℝ)+1) * K / H := by gcongr
    _ = _ := by ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → ι → ℕ}
  {M H L : ℕ} {K : ℝ}

omit [Fintype ι] in
lemma mask_bound (C : ι → ι → ℕ) (H t : ℕ) (i j : ι) :
    |mask C H t i j| ≤ 2*((2^t : ℕ):ℝ)/H := by
  unfold mask
  split
  · rename_i e
    have h : C i j ≤ 2 * 2^t := by
      rw [← e.2.2,← pow_succ']
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (C i j:ℝ)/H)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · rw [abs_zero]; positivity

lemma mask_support (C : ι → ι → ℕ) (H t : ℕ) (i j : ι)
    (h : i ∉ (univ.erase j).filter (fun k => 2^t ≤ C k j)) : mask C H t i j = 0 := by
  unfold mask
  rw [ite_eq_right]
  rintro ⟨hne,hc,rfl⟩
  exact h (mem_filter.mpr ⟨mem_erase.mpr ⟨hne,mem_univ _⟩,Nat.pow_log_le_self _ hc⟩)

/-- A weak cubic moment suffices for this bound at every dyadic height. -/
theorem mask_cost (hK : 0 ≤ K) (h : Feedback.supply (1/3) K)
    (hM : 0 < M) (hL : Fintype.card ι ^ 2 * 3^64 < 2^L)
    (hs : ∀ j b, ((univ.erase j).filter (fun i => b ≤ C i j)).card * b^3 ≤
      M * Fintype.card ι) (H t : ℕ) :
    HalfCost (mask C H t)
      (32*((↑(M * Fintype.card ι):ℝ))^2 * ((L:ℝ)+1) * K / H) := by
  let b : ℕ := 2^t
  let n := Fintype.card ι
  let m := M*n
  let S := fun j => (univ.erase j).filter (fun i => b ≤ C i j)
  have hp : 0 < b^3 := by unfold b; positivity
  have ht (j) : (S j).card * b^3 ≤ m := hs j b
  by_cases hc : b^3 ≤ m
  · let g := m / b^3 + 1
    have hg : 0 < g := Nat.succ_pos _
    have hg' : g * b^3 ≤ 2*m := by
      unfold g
      rw [add_mul,one_mul,two_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) hc
    have hS (j) : (S j).card ≤ 64*g := by
      have e := (Nat.le_div_iff_mul_le hp).mpr (ht j)
      unfold g
      omega
    obtain ⟨D,fd,de,a,hD,ha,he,hc'⟩ := h (b^3) hp
    have hn : n ≤ g * Fintype.card D := by
      apply (Nat.le_mul_of_pos_left n hM).trans
      exact (Nat.lt_mul_div_succ m hp).le.trans
        ((mul_comm _ _).le.trans (Nat.mul_le_mul_left g hD))
    rw [cubic_block] at hc'
    exact (Sparse.sparse_cost hg hL S hS (hp.trans_le hD) hn (mask C H t)
      (by positivity) (mask_bound _ _ _) (mask_support _ _ _) ha he).mono
      (cut_budget hg' hK hc')
  · have hz (i j) : |mask C H t i j| ≤ 0 := by
      rw [mask_support C H t i j (by
        intro hi
        exact hc ((Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨i,hi⟩)).trans (ht j))),abs_zero]
    exact (direct_cost _ le_rfl hz).mono (by rw [mul_zero]; positivity)

def correction {ι : Type} [DecidableEq ι] (C : ι → ι → ℕ) (H : ℕ) (i j : ι) : ℝ :=
  if i = j then 0 else (C i j:ℝ) / H

theorem correction_cost (hK : 0 ≤ K) (h : Feedback.supply (1/3) K)
    (hM : 0 < M) (hL : Fintype.card ι ^ 2 * 3^64 < 2^L)
    (hs : ∀ j b, ((univ.erase j).filter (fun i => b ≤ C i j)).card * b^3 ≤
      M * Fintype.card ι) (hc : ∀ i j, C i j < 2^L) (H : ℕ) :
    HalfCost (correction C H)
      (32*((↑(M * Fintype.card ι):ℝ))^2 * ((L:ℝ)+1)^3 * K / H) := by
  have hu : correction C H = fun i j => ∑ k ∈ range L, mask C H k i j := by
    funext i j
    by_cases e : i = j
    · subst j; simp [mask,correction]
    by_cases hz : C i j = 0
    · simp [mask,correction,hz,e]
    have ht := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hz).mpr (hc i j)
    rw [sum_eq_single_of_mem _ (mem_range.mpr ht) (by
      intro k _ hk
      simp [mask,Ne.symm hk])]
    simp [mask,correction,hz,e]
  rw [hu]
  have hc' := Descent.range_cost L (mask C H)
    (by positivity : 0 ≤ 32*((↑(M * Fintype.card ι):ℝ))^2 * ((L:ℝ)+1) * K / H)
    (fun t _ => mask_cost hK h hM hL hs H t)
  refine hc'.mono ?_
  calc
    _ ≤ ((L:ℝ)+1)^2 * (32*((↑(M * Fintype.card ι):ℝ))^2 * ((L:ℝ)+1) * K / H) := by gcongr; linarith
    _ = _ := by ring

end CondensedDeepExt.C3Tail
