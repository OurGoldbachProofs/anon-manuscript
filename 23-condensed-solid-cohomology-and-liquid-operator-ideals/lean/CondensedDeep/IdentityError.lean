import CondensedDeep.IdentityDescent
import CondensedAnalytic.OperatorIdeals.C3Assemble

noncomputable section
open Finset CondensedAnalytic.OperatorIdeals.C3
namespace CondensedDeep.Grass

theorem correct_error {ι : Type} [Fintype ι] [DecidableEq ι] {r q H : ℕ}
    {C : ι → ι → ℕ} {A B : ℝ} (hq : 11 ≤ q) (hH : q^(r^2) ≤ H)
    (hH' : H ≤ 2*q^(r^2)) (hdiag : ∀ i, C i i = H) (hc : ∀ i j, C i j ≤ H)
    (hM : HalfCost (fun i j => (C i j : ℝ)/H) A)
    (h : ∀ t ≤ r^2, HalfCost (fun i j =>
      if i ≠ j ∧ C i j ≠ 0 ∧ Nat.log q (C i j) = t then (C i j : ℝ)/H else 0) B) :
    HalfCost (eye (ι:=ι)) (2*(A+((r:ℝ)^2+1)^2*B)) := by
  have hq' : 1 < q := by omega
  have hp : 0 < q^(r^2) := pow_pos (by omega) _
  have hh : (H : ℝ) ≠ 0 := by exact_mod_cast (hp.trans_le hH).ne'
  let M (t : ℕ) (i j : ι) :=
    if i ≠ j ∧ C i j ≠ 0 ∧ Nat.log q (C i j) = t then (C i j : ℝ)/H else 0
  have hn : 0 ≤ B := by
    obtain ⟨_,_,_,_,_,hb⟩ := h 0 (Nat.zero_le _)
    exact (sq_nonneg _).trans hb
  have he := Descent.range_cost (r^2+1) M hn (fun k hk => h k (Nat.lt_succ_iff.mp hk))
  have hb := Descent.append_cost hM he.neg
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hb
  suffices eye (ι:=ι) = (fun i j => (C i j:ℝ)/H + -(∑ k ∈ range (r^2+1), M k i j)) by
    rw [this]
    exact hb
  funext i j
  by_cases hij : i = j
  · subst j; simp [eye,M,hdiag,hh]
  by_cases hz : C i j = 0
  · simp [eye,hij,M,hz]
  have hl : Nat.log q (C i j) < r^2+1 := by
    apply (Nat.log_lt_iff_lt_pow hq' hz).mpr
    rw [pow_succ, mul_comm]
    exact lt_of_le_of_lt ((hc _ _).trans hH') (Nat.mul_lt_mul_of_pos_right (by omega) hp)
  rw [sum_eq_single_of_mem (Nat.log q (C i j)) (mem_range.mpr hl) (by
    intro k _ hk
    simp [M,Ne.symm hk])]
  simp [eye,hij,M,hz]

end CondensedDeep.Grass
