import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {V : Type*} (G : SimpleGraph V) (s t : Finset V)

noncomputable def nbr (x : V) : Finset V := by
  classical
  exact s.filter (G.Adj x)

theorem memNbr (x y : V) : y ∈ nbr G s x ↔ y ∈ s ∧ G.Adj x y := by
  classical
  exact Finset.mem_filter

theorem nbrSub (x : V) : nbr G s x ⊆ s := fun y hy => ((memNbr G s x y).mp hy).1

noncomputable def volume : ℕ := ∑ x ∈ s, (nbr G t x).card

theorem exchange : volume G s t = volume G t s := by
  classical
  unfold volume nbr
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp [SimpleGraph.adj_comm]

theorem volumeSplit [DecidableEq V] (u : Finset V) (h : Disjoint s t) :
    volume G (s ∪ t) u = volume G s u + volume G t u :=
  Finset.sum_union h

theorem volSelf [DecidableEq V] {x : V} (hx : x ∈ s) :
    volume G s s = volume G (s.erase x) (s.erase x) + 2 * (nbr G s x).card := by
  let r := s.erase x
  have he : {x} ∪ r = s := by simp [r,hx]
  have hd : Disjoint ({x} : Finset V) r := by simp [r]
  have a (u : Finset V) : volume G s u = (nbr G u x).card + volume G r u := by
    have hh := volumeSplit G {x} r u hd
    rw [he] at hh
    simpa [volume] using hh
  have hn : nbr G r x = nbr G s x := by
    ext y
    simp only [memNbr, r, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  rw [a, exchange G r s, a, hn]
  change _ = volume G r r + _
  omega

theorem volMax (r : ℕ) (h : ∀ x ∈ s, (nbr G t x).card ≤ r) :
    volume G s t ≤ r * s.card := by
  simpa [volume, mul_comm] using Finset.sum_le_sum (s := s) h

theorem volMin (r : ℕ) (h : ∀ x ∈ s, r ≤ (nbr G t x).card) :
    r * s.card ≤ volume G s t := by
  simpa [volume, mul_comm] using Finset.sum_le_sum (s := s) h

theorem neighborhoodMatching (bad : ¬ HasCycle G 4) (v : V) (x : V) :
    (nbr G (nbr G s v) x).card ≤ 1 ∨ x = v := by
  by_cases h : x = v
  · exact Or.inr h
  left
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [memNbr] at ha hb
  exact oneCommon bad h ha.2 ha.1.2 hb.2 hb.1.2

theorem triangleIncidences (bad : ¬ HasCycle G 4) (v : V) :
    volume G (nbr G s v) (nbr G s v) ≤ (nbr G s v).card := by
  simpa using volMax G (nbr G s v) (nbr G s v) 1 (fun x hx =>
    (neighborhoodMatching G s bad v x).resolve_right ((memNbr G s v x).mp hx).2.ne.symm)

theorem localWedges [DecidableEq V] (bad : ¬ HasCycle G 4) (v : V) (hv : v ∈ s) :
    volume G (nbr G s v) s + 1 ≤ s.card + (nbr G s v).card := by
  rw [exchange, volume, ← Finset.add_sum_erase s _ hv]
  have a : nbr G (nbr G s v) v = nbr G s v := by ext; simp [memNbr]
  rw [a]
  have b := volMax G (s.erase v) (nbr G s v) 1 (fun x hx =>
    (neighborhoodMatching G s bad v x).resolve_right (Finset.mem_erase.mp hx).1)
  unfold volume at b
  have d := Finset.card_erase_add_one hv
  omega

theorem squareBudget (bad : ¬ HasCycle G 4) :
    (∑ x ∈ s, (nbr G s x).card ^ 2) + s.card ≤ s.card^2 + volume G s s := by
  classical
  have h := Finset.sum_le_sum (s := s) (localWedges G s bad)
  have e : ∑ x ∈ s, volume G (nbr G s x) s = ∑ x ∈ s, (nbr G s x).card ^ 2 := by
    unfold volume
    simp only [nbr, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
    congr 2
    ext y
    simp [SimpleGraph.adj_comm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e] at h
  simpa [sq, volume] using h

theorem reiman (bad : ¬ HasCycle G 4) :
    (volume G s s)^2 + s.card^2 ≤ s.card^3 + s.card * volume G s s := by
  have cs : (volume G s s)^2 ≤ s.card * (∑ x ∈ s, (nbr G s x).card ^ 2) := by
    simpa [volume] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℕ))
      (fun x => (nbr G s x).card)
  have h := Nat.mul_le_mul_left s.card (squareBudget G s bad)
  nlinarith only [cs,h]

theorem volumeEven : Even (volume G s s) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp [h,volume]
    rw [volSelf G s hx]
    exact (ih _ (Finset.erase_ssubset hx)).add (even_two_mul _)

theorem fourTail (bad : ¬ HasCycle G 4) (hs : s.card = 4) :
    volume G s s ≤ 8 := by
  have h := reiman G s bad
  rw [hs] at h
  by_contra! z
  obtain ⟨u,hu⟩ := volumeEven G s
  have b : 10 ≤ volume G s s := by omega
  nlinarith only [b,h]

theorem peelBound (bad : ¬ HasCycle G 4)
    (peel : ∀ t ⊆ s, t.Nonempty → ∃ v ∈ t, (nbr G t v).card ≤ 2) (hs : 4 ≤ s.card) :
    volume G s s + 8 ≤ 4 * s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.card = 4
    · have := fourTail G s bad he
      omega
    obtain ⟨x,hx,hd⟩ := peel s (Finset.Subset.refl _) (Finset.card_pos.mp (by omega))
    have e := Finset.card_erase_add_one hx
    have u := ih _ (Finset.erase_ssubset hx)
      (fun t ht => peel t (ht.trans (Finset.erase_subset _ _))) (by omega)
    rw [volSelf G s hx]
    omega

variable [Fintype V]

theorem degreeNbr [DecidableRel G.Adj] (x : V) :
    (nbr G Finset.univ x).card = G.degree x := by
  have e : nbr G Finset.univ x = G.neighborFinset x := by ext; simp [memNbr]
  rw [e, SimpleGraph.card_neighborFinset_eq_degree]

theorem extremal [DecidableRel G.Adj] (bad : ¬ HasCycle G 4) :
    (2*G.edgeFinset.card)^2 + (Fintype.card V)^2 ≤
    (Fintype.card V)^3 + Fintype.card V * (2*G.edgeFinset.card) := by
  simpa only [volume, degreeNbr, SimpleGraph.sum_degrees_eq_twice_card_edges,
    Finset.card_univ] using reiman G Finset.univ bad

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.memNbr
#print axioms ErdosGyarfasPowerOfTwoCycles.nbrSub
#print axioms ErdosGyarfasPowerOfTwoCycles.exchange
#print axioms ErdosGyarfasPowerOfTwoCycles.volumeSplit
#print axioms ErdosGyarfasPowerOfTwoCycles.volSelf
#print axioms ErdosGyarfasPowerOfTwoCycles.volMax
#print axioms ErdosGyarfasPowerOfTwoCycles.volMin
#print axioms ErdosGyarfasPowerOfTwoCycles.neighborhoodMatching
#print axioms ErdosGyarfasPowerOfTwoCycles.triangleIncidences
#print axioms ErdosGyarfasPowerOfTwoCycles.localWedges
#print axioms ErdosGyarfasPowerOfTwoCycles.squareBudget
#print axioms ErdosGyarfasPowerOfTwoCycles.reiman
#print axioms ErdosGyarfasPowerOfTwoCycles.volumeEven
#print axioms ErdosGyarfasPowerOfTwoCycles.fourTail
#print axioms ErdosGyarfasPowerOfTwoCycles.peelBound
#print axioms ErdosGyarfasPowerOfTwoCycles.degreeNbr
#print axioms ErdosGyarfasPowerOfTwoCycles.extremal
