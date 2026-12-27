import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.ResidueComparison

/-! Finite inequalities behind the slope argument. All the indexing data for
the effective search are fixed before evaluating the heights. -/

variable {A L I : Type*}

def FoliationComparison (positive : A → Prop) (degree : A → L → ℝ)
    (line : A → ℝ) (available : L → Prop) : Prop :=
  ∀ a, positive a → 0 < line a → ∃ l, available l ∧ line a ≤ degree a l

def Separation (positive : A → Prop) (degree : A → L → ℝ) (line : A → ℝ)
    (available : L → Prop) (witness : Prop) : Prop :=
  ¬witness → ∃ a, positive a ∧ 0 < line a ∧ ∀ l, available l → degree a l < line a

theorem existence_by_separation {positive : A → Prop} {degree : A → L → ℝ}
    {line : A → ℝ} {available : L → Prop} {witness : Prop}
    (geometry : FoliationComparison positive degree line available)
    (separate : Separation positive degree line available witness) : witness := by
  by_contra hn
  obtain ⟨a,ha,hb,hlt⟩ := separate hn
  obtain ⟨l,hl,hg⟩ := geometry a ha hb
  exact (hlt l hl).not_ge hg

theorem cancel_extra_contacts {det target count excess base err c : ℝ}
    (witness : det + excess ≤ target + err)
    (inclusion : count ≤ base + excess + c)
    (input : target ≤ count + err) :
    det ≤ base + c + 2 * err := by linarith

theorem convex_height (s : Finset I) (weight value : I → ℝ)
    {h budget slack err : ℝ} (pos : ∀ i ∈ s, 0 ≤ weight i)
    (mass : ∑ i ∈ s, weight i ≤ 1) (hb : 0 ≤ budget + err)
    (localBound : ∀ i ∈ s, value i ≤ budget + err)
    (witness : h ≤ (∑ i ∈ s, weight i * value i) + slack) :
    h ≤ budget + err + slack := by
  apply witness.trans
  apply add_le_add_left
  calc
    _ ≤ ∑ i ∈ s, weight i * (budget + err) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (localBound i hi) (pos i hi)
    _ = (∑ i ∈ s, weight i) * (budget + err) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_of_le_one_left hb mass

theorem crossing_drop (ord : ℕ → ℕ) (m : ℕ)
    (drop : ∀ i, i < m → ord (i+1) < ord i) : m + ord m ≤ ord 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun i hi => drop i (by omega))
    have h' := drop m (by omega)
    omega

theorem crossing_budget (p : Finset I) (count loss order : I → ℝ) {cost : ℝ}
    (single : ∀ v ∈ p, count v ≤ loss v ∨ count v ≤ cost * order v)
    (paid : ∀ v ∈ p, 0 ≤ loss v) (pos : ∀ v ∈ p, 0 ≤ cost * order v) :
    ∑ v ∈ p, count v ≤ (∑ v ∈ p, loss v) + cost * ∑ v ∈ p, order v := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  rcases single v hv with h | h
  · exact h.trans (le_add_of_nonneg_right (pos v hv))
  · exact h.trans (le_add_of_nonneg_left (paid v hv))

theorem eliminate_fibre {h H line loss t c a b : ℝ}
    (estimate : line ≤ loss + t * H + c)
    (ample : H ≤ a * h - line + b)
    (nonneg : 0 ≤ loss) (ht : 0 ≤ t) (hc : 0 ≤ t * (a*h+b) + c) :
    line - loss ≤ t * (a*h+b) + c := by
  by_cases hpos : 0 ≤ line
  · linarith [mul_le_mul_of_nonneg_left (show H ≤ a*h+b by linarith) ht]
  · linarith

end EffectiveSUnitAndSubspace.ResidueComparison

#print axioms EffectiveSUnitAndSubspace.ResidueComparison.existence_by_separation
#print axioms EffectiveSUnitAndSubspace.ResidueComparison.cancel_extra_contacts
#print axioms EffectiveSUnitAndSubspace.ResidueComparison.convex_height
#print axioms EffectiveSUnitAndSubspace.ResidueComparison.crossing_drop
#print axioms EffectiveSUnitAndSubspace.ResidueComparison.crossing_budget
#print axioms EffectiveSUnitAndSubspace.ResidueComparison.eliminate_fibre
