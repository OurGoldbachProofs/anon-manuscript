import Mathlib
import ErdosGyarfasPowerOfTwoCycles.EgpCounts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ErdosGyarfasPowerOfTwoCycles

variable {V : Type*} (G : SimpleGraph V) (s : Finset V)

theorem nbrSmall (x : V) (hx : x ∈ s) : (nbr G s x).card < s.card :=
  Finset.card_lt_card ⟨nbrSub G s x, fun h => ((memNbr G s x x).mp (h hx)).2.ne rfl⟩

theorem splitSquare [DecidableEq V] (t : Finset V) (h : Disjoint s t) :
    volume G (s ∪ t) (s ∪ t) = volume G s s + volume G t t + 2 * volume G s t := by
  rw [volumeSplit G s t _ h, exchange G s, exchange G t, volumeSplit G s t s h,
    volumeSplit G s t t h, exchange G t s]
  omega

theorem sixTail (bad : ¬ HasCycle G 4) (hs : s.card = 6) :
    volume G s s ≤ 14 := by
  classical
  by_cases low : ∀ x ∈ s, (nbr G s x).card ≤ 2
  · have := volMax G s s 2 low
    omega
  push Not at low
  obtain ⟨x,hx,hd⟩ := low
  let a := nbr G s x
  let b := s.erase x \ a
  have sub : a ⊆ s.erase x := by
    intro y hy
    obtain ⟨h,he⟩ := (memNbr G s x y).mp hy
    exact Finset.mem_erase.mpr ⟨he.ne.symm,h⟩
  have hu : a ∪ b = s.erase x := Finset.union_sdiff_of_subset sub
  have dis : Disjoint a b := Finset.disjoint_sdiff
  have sizes := Finset.card_union_of_disjoint dis
  rw [hu, Finset.card_erase_of_mem hx, hs] at sizes
  change 2 < a.card at hd
  have ha : volume G a a ≤ a.card := triangleIncidences G s bad x
  have cross : volume G a b ≤ b.card := by
    rw [exchange]
    simpa using volMax G b a 1 (fun y hy =>
      (neighborhoodMatching G s bad x y).resolve_right
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1)
  have hb := volMax G b b (b.card - 1) (fun y hy => Nat.le_sub_one_of_lt (nbrSmall G b y hy))
  have ev := volumeEven G a
  obtain ⟨k,hk⟩ := ev
  have e := splitSquare G a b dis
  rw [hu] at e
  rw [volSelf G s hx,e]
  change _ + 2 * a.card ≤ _
  have ble : b.card ≤ 2 := by omega
  interval_cases b.card <;> omega

theorem sixPeel (bad : ¬ HasCycle G 4)
    (peel : ∀ t ⊆ s, t.Nonempty → ∃ v ∈ t, (nbr G t v).card ≤ 2) (hs : 6 ≤ s.card) :
    volume G s s + 10 ≤ 4 * s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.card = 6
    · have := sixTail G s bad he
      omega
    obtain ⟨x,hx,hd⟩ := peel s (Finset.Subset.refl _) (Finset.card_pos.mp (by omega))
    have e := Finset.card_erase_add_one hx
    have u := ih _ (Finset.erase_ssubset hx)
      (fun t ht => peel t (ht.trans (Finset.erase_subset _ _))) (by omega)
    rw [volSelf G s hx]
    omega

end ErdosGyarfasPowerOfTwoCycles

#print axioms ErdosGyarfasPowerOfTwoCycles.nbrSmall
#print axioms ErdosGyarfasPowerOfTwoCycles.splitSquare
#print axioms ErdosGyarfasPowerOfTwoCycles.sixTail
#print axioms ErdosGyarfasPowerOfTwoCycles.sixPeel
