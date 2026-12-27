import PosetBalanceOneThird.PboMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]

variable [Fintype α] {z : α} {s : Finset α} {i j : Move α}

theorem diag_zero (hi : ready z s i) (hj : ready z s j)
    (e : i.2 = j.2) (ne : i ≠ j) : chart z s 1 1 i i = 0 := by
  rw [chart, ite_eq_left hi]
  apply Finset.sum_eq_zero
  intro k _
  split
  next hk =>
    have hn : k ≠ i := fun h => cut_ne hk (congrArg Prod.snd h)
    simp [proj, isolated hi hj e ne hk, hn]
  rfl

theorem diag_bound (hi : ready z s i) (hc : s.card = 2) : chart z s 1 1 i i ≤ 1 := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (cut s i).card = 1 by
    rw [cut_len hi,hc])
  rw [chart, ite_eq_left hi, Finset.sum_eq_single (i.1,a)]
  · split_ifs <;> simp
  · intro k _ hn
    split
    next hk =>
      by_cases h : ready z s k
      · have hne : k ≠ i := fun e => cut_ne hk (congrArg Prod.snd e)
        simp [proj,h,hne]
      have he : k.2 = a := Finset.mem_singleton.mp (ha ▸ hk.1 : k.2 ∈ ({a} : Finset α))
      exact (hn (Prod.ext (same_side hi hk h).symm he)).elim
    rfl
  simp

def awake (z : α) (s : Finset α) (i : Move α) : ℝ := if ready z s i then 1 else 0

theorem base_entry (z : α) (s : Finset α) (i j : Move α) :
    chart z s 1 1 i j = awake z s i * awake z s j -
      (if i.2 = j.2 then (1 - chart z s 1 1 i i) * awake z s i * awake z s j else 0) := by
  by_cases hi : ready z s i
  · by_cases hj : ready z s j
    · by_cases e : i = j
      · subst j
        simp [awake,hi]
      rw [chart_off _ _ _ _ i j e]
      by_cases h : i.2 = j.2
      · simp [both,awake,h,hi,hj,diag_zero hi hj h e]
      simp [both,awake,h,hi,hj]
    have e : i ≠ j := fun h => hj (h ▸ hi)
    rw [chart_off _ _ _ _ i j e]
    simp [awake,hj,both]
  simp [chart,awake,hi]

theorem base_loss (z : α) (s : Finset α) (hc : s.card = 2) (x : Move α → ℝ) :
    0 ≤ ∑ i : Move α, ∑ j : Move α,
      if i.2 = j.2 then (1 - chart z s 1 1 i i) * (x i * awake z s i) *
        (x j * awake z s j) else 0 := by
  rw [← Finset.sum_fiberwise Finset.univ (fun i : Move α => i.2)]
  apply Finset.sum_nonneg
  intro a _
  have h : ∃ c : ℝ, 0 ≤ c ∧ ∀ i : Move α, i.2 = a →
      (1 - chart z s 1 1 i i) * (x i * awake z s i) = c * (x i * awake z s i) := by
    by_cases he : ∃ i : Move α, i.2 = a ∧ ready z s i
    · obtain ⟨i,hi,hr⟩ := he
      refine ⟨_,sub_nonneg.mpr (diag_bound hr hc),fun j hj => ?_⟩
      by_cases hjr : ready z s j
      · by_cases e : i = j
        · rw [e]
        rw [diag_zero hr hjr (hi.trans hj.symm) e,
          diag_zero hjr hr (hj.trans hi.symm) (Ne.symm e)]
      simp [awake,hjr]
    refine ⟨0,le_rfl,fun i hi => ?_⟩
    have hn : ¬ ready z s i := fun hr => he ⟨i,hi,hr⟩
    simp [awake,hn]
  obtain ⟨c,hc',he⟩ := h
  let t := Finset.univ.filter (fun i : Move α => i.2 = a)
  have hp := mul_nonneg hc' (sq_nonneg (∑ i ∈ t, x i * awake z s i))
  rw [sq, ← mul_assoc, Finset.mul_sum t _ c, Finset.sum_mul] at hp
  apply le_of_le_of_eq hp
  apply Finset.sum_congr rfl
  intro i hi
  have ei := (Finset.mem_filter.mp hi).2
  rw [← he i ei, Finset.mul_sum]
  unfold t
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ei, eq_comm (a := a)]

theorem base_hyp (z : α) (s : Finset α) (hc : s.card = 2) :
    hyp (chart z s 1 1) := by
  apply hyp_of_slice _ (chart_symm z s 1 1) (awake z s)
  intro x hx
  have e : form (chart z s 1 1) x x =
      (∑ i, x i * awake z s i)^2 -
      ∑ i : Move α, ∑ j : Move α, if i.2 = j.2 then
        (1 - chart z s 1 1 i i) * (x i * awake z s i) * (x j * awake z s j) else 0 := by
    rw [sq, Finset.sum_mul]
    simp only [form, row, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [base_entry]
    split <;> ring
  rw [e,hx]
  linarith only [base_loss z s hc x]

end
end PosetBalanceOneThird
