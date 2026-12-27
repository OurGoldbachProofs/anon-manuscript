import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpDouble

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def isolatedLow : Finset V := by
  classical
  exact (low G).filter (fun x => (nbr G (high G) x).card = 0)

theorem incidenceIdentity (h : Minimal G) :
    volume G (low G) (high G) + (isolatedLow G).card =
    (low G).card + (ports G (high G) (low G)).card := by
  classical
  unfold volume isolatedLow ports
  rw [Finset.card_eq_sum_ones ((low G).filter _), Finset.card_eq_sum_ones (low G),
    Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have := twoHigh G h.1 x hx
  split_ifs <;> omega

theorem linkPeels (h : Minimal G) (s : Finset V) (hs : s ⊆ high G) (ne : s.Nonempty) :
    ∃ v ∈ s, (nbr (link G (high G)) s v).card ≤ 2 := by
  have pos := Finset.card_pos.mpr (lowExists G h.2)
  have tot := totalCount G h.1.1.1
  have sm := Finset.card_le_card hs
  exact smallerCore G h.1 _ (linkBad G _ h.1.1.2) s (by omega) ne

theorem linkBudget (h : Minimal G) :
    2 * volume G (low G) (high G) + 2 * (isolatedLow G).card ≤
    2 * (low G).card + volume (link G (high G)) (high G) (high G) := by
  classical
  have p := linkCount G _ _ (partitionDegrees G h.1.1.1).2 (noFour G h.1.1)
  have e := incidenceIdentity G h
  omega

theorem weightedFraction (h : Minimal G) (hh : 6 ≤ (high G).card) :
    2 * Fintype.card V + 5 + (isolatedLow G).card +
      (volume G (low G) (high G) - 4 * (high G).card) ≤ 3 * (low G).card := by
  have p := linkBudget G h
  have q := sixPeel _ _ (fun c => noEight G h.1.1 (linkLift G (high G) c))
    (linkPeels G h) hh
  have tot := totalCount G h.1.1.1
  have i := incidence G h.2
  omega

theorem fourthDefect (h : Minimal G) (hh : 4 ≤ (high G).card) :
    2 * Fintype.card V + 4 + (isolatedLow G).card ≤ 3 * (low G).card := by
  have p := linkBudget G h
  have q := peelBound _ _ (fun c => noEight G h.1.1 (linkLift G (high G) c))
    (linkPeels G h) hh
  have tot := totalCount G h.1.1.1
  have i := incidence G h.2
  omega

theorem localOrder (h : Counter G) (x : V) :
    2 * (nbr G Finset.univ x).card + 1 ≤ Fintype.card V := by
  classical
  have a := localWedges G Finset.univ (noFour G h) x (Finset.mem_univ _)
  rw [Finset.card_univ] at a
  have b := volMin G (nbr G Finset.univ x) Finset.univ 3 (fun y _ => h.1.2 y)
  omega

theorem fullFraction (h : Minimal G) :
    2 * Fintype.card V + 3 ≤ 3 * (low G).card := by
  by_cases hh : 4 ≤ (high G).card
  · have := fourthDefect G h hh
    omega
  have tot := totalCount G h.1.1.1
  have p := linkBudget G h
  have i := incidence G h.2
  have q := volMax (link G (high G)) (high G) (high G) ((high G).card - 1)
    (fun y hy => Nat.le_sub_one_of_lt (nbrSmall _ _ y hy))
  obtain ⟨x,hx⟩ := lowExists G h.2
  rw [memLow] at hx
  have o := localOrder G h.1.1 x
  interval_cases (high G).card <;> omega

end ErdosGyarfasPowerOfTwoCycles

namespace ErdosGyarfasPowerOfTwoCycles

theorem localEqualityWall (l0 l1 l2 excess h : ℕ)
    (eq : l1 + 2*l2 = 4*h + excess) (sat : l0 + l1 + l2 = 2*h) :
    l0 = 0 ∧ l1 = 0 ∧ excess = 0 ∧ l2 = 2*h := by omega

theorem noUniformGain (a b : ℕ) (better : 2*b < 3*a) :
    ∃ h l1 l2 : ℕ, 6 ≤ h ∧ l1 + 2*l2 = 4*h ∧ l2 + 5 = 2*h ∧
      b * (l1+l2) < a * (l1+l2+h) := by
  refine ⟨5*b+6,10,10*b+7,by omega,by omega,by omega,?_⟩
  have z : 2*b+1 ≤ 3*a := better
  have q := Nat.mul_le_mul_right (5*b+6) z
  nlinarith only [q,Nat.zero_le a]

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.incidenceIdentity
#print axioms ErdosGyarfasPowerOfTwoCycles.linkPeels
#print axioms ErdosGyarfasPowerOfTwoCycles.linkBudget
#print axioms ErdosGyarfasPowerOfTwoCycles.weightedFraction
#print axioms ErdosGyarfasPowerOfTwoCycles.fourthDefect
#print axioms ErdosGyarfasPowerOfTwoCycles.localOrder
#print axioms ErdosGyarfasPowerOfTwoCycles.fullFraction
#print axioms ErdosGyarfasPowerOfTwoCycles.localEqualityWall
#print axioms ErdosGyarfasPowerOfTwoCycles.noUniformGain
