module

public import SingmasterPascalAndErdosMoserSystems.SpmEmReciprocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm.Em

def tailSet (s : Finset ℕ) (b : ℕ) : Finset ℕ := s.filter (b ≤ ·)

def smallPrimes (b : ℕ) : Finset ℕ := (Finset.range b).filter Nat.Prime

theorem weight_cut {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) {b : ℕ} (hb : 0 < b) :
    weight s ≤ weight (smallPrimes b) + ((tailSet s b).card : ℚ) / b := by
  have h1 : s ⊆ smallPrimes b ∪ tailSet s b := by
    intro p hp
    rcases lt_or_ge p b with hlt | hge
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hs _ hp⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hge⟩)
  have h2 : weight (tailSet s b) ≤ ((tailSet s b).card : ℚ) / b := by
    calc
      _ ≤ ∑ _p ∈ tailSet s b, 1 / (b : ℚ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := (Finset.mem_filter.mp hp).2
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp')
      _ = _ := by simp [div_eq_mul_inv]
  have h3 : 0 ≤ weight (smallPrimes b ∩ tailSet s b) := by
    unfold weight
    exact Finset.sum_nonneg fun p _ => by positivity
  linarith [weight_mono h1, weight_union (smallPrimes b) (tailSet s b)]

theorem product_cut {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (b : ℕ) :
    b ^ (tailSet s b).card ≤ ∏ p ∈ s, p := by
  calc
    _ = ∏ _p ∈ tailSet s b, b := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ tailSet s b, p := Finset.prod_le_prod fun _ hp => (Finset.mem_filter.mp hp).2
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      (fun p hp _ => (hs p hp).one_le)

set_option maxHeartbeats 1200000 in
theorem small_weight : weight (smallPrimes 64) < 7 / 4 := by
  norm_num [weight, smallPrimes, Finset.sum_filter, Finset.sum_range_succ]

end Spm.Em
