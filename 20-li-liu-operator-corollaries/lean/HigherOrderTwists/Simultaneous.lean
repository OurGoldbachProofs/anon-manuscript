import HigherOrderTwists.Digits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

open Finset
variable {D E : Type} [DecidableEq D]

theorem discard (s : Finset D) (J : Finset E) (bad : E → Finset D) (B : ℕ)
    (h : ∀ j ∈ J, (bad j).card ≤ B) :
    s.card - J.card*B ≤ (s \ J.biUnion bad).card := by
  have h₁ : (J.biUnion bad).card ≤ J.card*B := by
    apply le_trans card_biUnion_le
    rw [← sum_const_nat (s := J) (f := fun _ => B) (fun _ _ => rfl)]
    exact sum_le_sum h
  have h₂ := card_le_card (show s ⊆ (s \ J.biUnion bad) ∪ J.biUnion bad by
    intro i hi
    by_cases h' : i ∈ J.biUnion bad
    · exact mem_union_right _ h'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h'⟩))
  have h₃ := card_union_le (s \ J.biUnion bad) (J.biUnion bad)
  omega

/-- The exceptional cuts are indexed in order of the detecting pivots. -/
theorem simultaneous_step (s : Finset D) (r B : ℕ) (J : Finset E)
    (bad : E → Finset D) (h : ∀ j ∈ J, (bad j).card ≤ B)
    (levels : ℕ → ℕ) (cap : ∀ i < J.card, levels i < r)
    (gaps : ∀ i, i+1 < J.card → levels i + 2 ≤ levels (i+1)) :
    s.card - (r+1)/2*B ≤ (s \ J.biUnion bad).card :=
  le_trans (Nat.sub_le_sub_left (Nat.mul_le_mul_right B (Smith.gap_bound r levels _ cap gaps))
    s.card) (discard s J bad B h)

omit [DecidableEq D] in
/-- A finite branch may use different exceptional sets on different tails. -/
theorem combine_steps {k m : ℕ} (g : Finset D) (hg : m ≤ g.card)
    (goal : List D → Prop)
    (step : ∀ i ∈ g, ∃ L : Finset (List D), m^k ≤ L.card ∧
      ∀ w ∈ L, goal (i::w)) :
    ∃ L : Finset (List D), m^(k+1) ≤ L.card ∧ ∀ w ∈ L, goal w := by
  obtain ⟨L,hL,h⟩ := branch (P := fun i w => goal (i::w)) step
  refine ⟨L,?_,?_⟩
  · rw [pow_succ']
    exact le_trans (Nat.mul_le_mul_right _ hg) hL
  · intro w hw
    obtain ⟨i,_,v,rfl,hg'⟩ := h w hw
    exact hg'

end HigherOrderTwists
