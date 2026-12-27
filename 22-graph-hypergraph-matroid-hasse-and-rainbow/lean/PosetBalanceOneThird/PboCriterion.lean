import PosetBalanceOneThird.PboTails

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird


noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

def aboveGap (s : Finset α) (x y : α) (i : ℕ) : ℝ :=
  ∑ l ∈ orders s, if l.idxOf x + i < l.idxOf y then (1 : ℝ) else 0

def excess (s : Finset α) (x y : α) (i : ℕ) : ℝ :=
  ∑ l ∈ orders s, ((l.idxOf y - (l.idxOf x + i) : ℕ) : ℝ)

variable (s : Finset α) (x y : α)

theorem above_votes : aboveGap s x y 0 = votes s x y := by
  simp [aboveGap,votes,Finset.sum_boole]

theorem above_nonneg (i : ℕ) : 0 ≤ aboveGap s x y i := by
  unfold aboveGap
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem above_atom (i : ℕ) : 0 ≤ atom (aboveGap s x y) i := by
  unfold atom aboveGap
  apply sub_nonneg.mpr
  apply Finset.sum_le_sum
  intro l _
  split_ifs <;> norm_num
  omega

theorem excess_step (i : ℕ) : excess s x y i = aboveGap s x y i + excess s x y (i+1) := by
  unfold excess aboveGap
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  split <;> norm_cast <;> omega

theorem excess_end (i : ℕ) (hi : s.card ≤ i) : excess s x y i = 0 := by
  apply Finset.sum_eq_zero
  intro l hl
  have h : l.idxOf y ≤ s.card :=
    List.idxOf_le_length.trans_eq (extension_length (mem_orders.mp hl))
  simp [Nat.sub_eq_zero_of_le (by omega : l.idxOf y ≤ l.idxOf x + i)]

theorem excess_diff : excess s x y 0 - excess s y x 0 =
    (totalRank s y : ℝ) - totalRank s x := by
  unfold excess totalRank
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rcases le_total (l.idxOf x) (l.idxOf y) with h|h <;>
    simp only [add_zero,Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h] <;> ring

theorem above_end (i : ℕ) (hi : s.card ≤ i) : aboveGap s x y i = 0 := by
  have he := excess_step s x y i
  rw [excess_end _ _ _ _ hi,excess_end _ _ _ _ (by omega),add_zero] at he
  exact he.symm

theorem first_row_test (hx : x ∈ s) (ne : x ≠ y)
    (h : shape (aboveGap s x y) (aboveGap s y x))
    (hd : totalRank s y ≤ totalRank s x + ways s) :
    3 * ways s ≤ 11 * votes s y x := by
  have he : aboveGap s x y 0 + aboveGap s y x 0 = (ways s : ℝ) := by
    rw [above_votes, above_votes,← Nat.cast_add,vote_total hx ne]
    rfl
  have hd' : excess s x y 0 - excess s y x 0 ≤ aboveGap s x y 0 + aboveGap s y x 0 := by
    rw [he,excess_diff, sub_le_iff_le_add',← Nat.cast_add]
    exact_mod_cast hd
  have h' := coefficient_test h (above_atom s x y) (above_nonneg s y x)
    (excess_step s x y) (fun i => by unfold excess; positivity)
    (excess_step s y x) ⟨s.card,excess_end _ _ _ _ le_rfl⟩ hd'
  rw [he,above_votes] at h'
  exact_mod_cast h'

/-- If the balance test fails, it already fails a concrete coefficient
comparison on an incomparable pair at mean distance at most one. -/
theorem obstruction (hn : ∃ a ∈ s, ∃ b ∈ s, ¬ a ≤ b ∧ ¬ b ≤ a) :
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ 3 * ways s ≤ 11 * minority s a b) ∨
    (∃ a ∈ s, ∃ b ∈ s, ¬ a ≤ b ∧ ¬ b ≤ a ∧
      totalRank s b ≤ totalRank s a + ways s ∧ totalRank s a ≤ totalRank s b + ways s ∧
      ¬ shape (aboveGap s a b) (aboveGap s b a)) := by
  obtain ⟨a,ha,b,hb,hab,hba,hl,hu⟩ := mean_pair hn
  have ne : a ≠ b := fun e => hab e.le
  have hv : totalRank s a ≤ totalRank s b + ways s := by omega
  by_cases h : shape (aboveGap s a b) (aboveGap s b a)
  · by_cases g : shape (aboveGap s b a) (aboveGap s a b)
    · have h₁ := first_row_test _ _ _ ha ne h hu
      have h₂ := first_row_test _ _ _ hb ne.symm g hv
      exact Or.inl ⟨a,ha,b,hb,ne,by unfold minority; omega⟩
    exact Or.inr ⟨b,hb,a,ha,hba,hab,hv,hu,g⟩
  exact Or.inr ⟨a,ha,b,hb,hab,hba,hu,hv,h⟩

end

end PosetBalanceOneThird
