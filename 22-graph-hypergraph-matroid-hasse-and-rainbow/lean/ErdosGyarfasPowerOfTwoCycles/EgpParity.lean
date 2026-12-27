import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpStars

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def excess : ℕ := volume G (low G) (high G) - 4 * (high G).card

theorem evenDifference (h : MinThree G) :
    ∃ z : ℕ, 3 * (low G).card = volume G (low G) (high G) + 2*z := by
  have a := Finset.sum_congr (s₁ := low G) rfl (splitDegree G h)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at a
  change volume G (low G) (low G) + volume G (low G) (high G) = _ at a
  obtain ⟨z,hz⟩ := volumeEven G (low G)
  exact ⟨z,by omega⟩

theorem evenTail (h : Minimal G) (hh : 6 ≤ (high G).card) :
    2 * Fintype.card V + 6 + excess G ≤ 3 * (low G).card := by
  have a := weightedFraction G h hh
  have b := incidence G h.2
  obtain ⟨z,hz⟩ := evenDifference G h.1.1.1
  unfold excess
  omega

theorem evenGlobal (h : Minimal G) :
    2 * Fintype.card V + 4 + excess G ≤ 3 * (low G).card := by
  have tot := totalCount G h.1.1.1
  have p := linkBudget G h
  have i := incidence G h.2
  obtain ⟨z,hz⟩ := evenDifference G h.1.1.1
  unfold excess
  by_cases hh : 4 ≤ (high G).card
  · have q := peelBound _ _ (fun c => noEight G h.1.1 (linkLift G (high G) c))
      (linkPeels G h) hh
    omega
  by_cases small : (high G).card ≤ 1
  · have d (x : V) (hx : x ∈ high G) :
        2 * (nbr G (low G) x).card + 1 ≤ Fintype.card V := by
      rw [highNeighbors G h.2 x hx]
      exact localOrder G h.1.1 x
    have sum := Finset.sum_le_sum (s := high G) d
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.sum_const,
      smul_eq_mul,smul_eq_mul] at sum
    change 2 * volume G (high G) (low G) + _ ≤ _ at sum
    rw [exchange] at sum
    obtain ⟨x,hx⟩ := lowExists G h.2
    rw [memLow] at hx
    have u := localOrder G h.1.1 x
    interval_cases (high G).card <;> simp only [zero_mul, one_mul] at sum <;> omega
  have q := volMax (link G (high G)) (high G) (high G) ((high G).card - 1)
    (fun y hy => Nat.le_sub_one_of_lt (nbrSmall _ _ y hy))
  interval_cases (high G).card <;> omega

omit [Fintype V] in
theorem parityRelaxation (a b : ℕ) (better : 2*b < 3*a) :
    ∃ h l1 l2 : ℕ, 6 ≤ h ∧ l1 + 2*l2 = 4*h ∧ l2 + 5 ≤ 2*h ∧
      Even (l1+l2) ∧ b * (l1+l2) < a * (l1+l2+h) := by
  refine ⟨6*b+6,12,12*b+6,by omega,by omega,by omega,⟨6*b+9,by omega⟩,?_⟩
  have z : 2*b+1 ≤ 3*a := better
  have q := Nat.mul_le_mul_right (6*b+6) z
  nlinarith only [q,Nat.zero_le a]

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.evenDifference
#print axioms ErdosGyarfasPowerOfTwoCycles.evenTail
#print axioms ErdosGyarfasPowerOfTwoCycles.evenGlobal
#print axioms ErdosGyarfasPowerOfTwoCycles.parityRelaxation
