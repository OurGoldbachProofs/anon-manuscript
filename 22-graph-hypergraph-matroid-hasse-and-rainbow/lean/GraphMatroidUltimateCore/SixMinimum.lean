import GraphMatroidUltimateCore.SixDet

/-!
A lower bound restricted to selections that are unions of the same cosets.
Each input triple has two equal images, so can affect at most six output parities.
-/

namespace GraphMatroidUltimate

open Equiv Finset

def sixOddImages (Y : Finset (Fin 6)) : Finset (Finset (Fin 6)) :=
  sixTriples.filter fun X => (sixPatterns.filter fun s => X.image s.symm = Y).card % 2 = 1

set_option maxHeartbeats 1200000 in
theorem sixCollision : ∀ Y ∈ sixTriples, ∃ a ∈ sixPatterns, ∃ b ∈ sixPatterns,
    a ≠ b ∧ Y.image a = Y.image b := by
  decide +kernel

theorem sixImage_iff (s : Perm (Fin 6)) (X Y : Finset (Fin 6)) :
    X.image s.symm = Y ↔ Y.image s = X := by
  constructor
  · rintro rfl
    rw [image_image, Equiv.self_comp_symm, image_id]
  · rintro rfl
    rw [image_image, Equiv.symm_comp_self, image_id]

theorem sixOddImages_bound {Y : Finset (Fin 6)} (hy : Y ∈ sixTriples) :
    (sixOddImages Y).card ≤ 6 := by
  obtain ⟨a, ha, b, hb, hn, he⟩ := sixCollision Y hy
  let T := (sixPatterns.erase a).erase b
  have ht : T.card = 6 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hn.symm, hb⟩), card_erase_of_mem ha, sixPatterns_card]
  have hs : sixOddImages Y ⊆ T.image (fun s : Perm (Fin 6) => Y.image s) := by
    intro X hx
    have ho := (mem_filter.mp hx).2
    by_contra hm
    let U := sixPatterns.filter fun s => X.image s.symm = Y
    have hu : U ⊆ {a, b} := by
      intro s h
      obtain ⟨hts, hXs⟩ := mem_filter.mp h
      by_contra hne
      simp only [mem_insert, mem_singleton, not_or] at hne
      have hm' : s ∈ T := mem_erase.mpr ⟨hne.2, mem_erase.mpr ⟨hne.1, hts⟩⟩
      exact hm (mem_image.mpr ⟨s, hm', (sixImage_iff s X Y).mp hXs⟩)
    have hh : a ∈ U ↔ b ∈ U := by
      simp only [U, mem_filter, ha, hb, true_and, sixImage_iff, he]
    change U.card % 2 = 1 at ho
    by_cases h : a ∈ U
    · have hU : U = {a, b} :=
        Subset.antisymm hu (insert_subset h (singleton_subset_iff.mpr (hh.mp h)))
      rw [hU, card_pair hn] at ho
      contradiction
    · have hU : U = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro s hs'
        rcases mem_insert.mp (hu hs') with rfl | h'
        · exact h hs'
        · rw [mem_singleton.mp h'] at hs'
          exact h (hh.mpr hs')
      rw [hU, card_empty] at ho
      contradiction
  exact (card_le_card hs).trans (card_image_le.trans ht.le)

theorem sixCover_minimum {C : Finset (Finset (Fin 6))} (hs : C ⊆ sixTriples)
    (hc : ∀ X ∈ sixTriples, sixMultiplicity C X % 2 = 1) :
    144 ≤ (sixChoices C).card := by
  have h : sixTriples ⊆ C.biUnion sixOddImages := by
    intro X hx
    by_contra hm
    have hdiv : 2 ∣ sixMultiplicity C X := by
      rw [sixMultiplicity, ← sum_card_fiberwise_eq_card_filter]
      apply Finset.dvd_sum
      intro Y hY
      apply Nat.dvd_of_mod_eq_zero
      apply Nat.mod_two_ne_one.mp
      intro hodd
      exact hm (mem_biUnion.mpr ⟨Y, hY, mem_filter.mpr ⟨hx, hodd⟩⟩)
    exact Nat.mod_two_ne_one.mpr (Nat.mod_eq_zero_of_dvd hdiv) (hc X hx)
  have hb := (card_le_card h).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ 6 fun _ hY => sixOddImages_bound (hs hY)))
  have ht : sixTriples.card = 20 := by
    rw [sixTriples, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  rw [ht, smul_eq_mul] at hb
  rw [sixChoices_size hs]
  omega

variable {R : Type*} [CommRing R]

theorem sixCoefficients (B : Matrix (Fin 6) (Fin 6) R) (C : Finset (Finset (Fin 6))) :
    ∑ t ∈ sixChoices C, sixHamilton (sixMove B t) =
      ∑ u, (sixMultiplicity C (sixProjection u) : R) * sixMonomial B u := by
  simp only [sixHamilton, sixMonomial_move]
  rw [sum_comm]
  simp_rw [sixTranslate C (sixMonomial B)]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
  rfl

def sixProbe (R : Type*) [CommRing R] (u : Perm (Fin 6)) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j => if i = u j then 1 else 0

theorem sixProbe_value (R : Type*) [CommRing R] (u v : Perm (Fin 6)) :
    sixMonomial (sixProbe R u) v = if v = u then 1 else 0 := by
  split
  · rename_i h
    simp [h, sixMonomial, sixProbe]
  · rename_i h
    obtain ⟨i, hi⟩ := not_forall.mp (mt Perm.ext h)
    exact prod_eq_zero (mem_univ i) (by simp [sixProbe, hi])

theorem sixCoset_optimal [Nontrivial R] [CharP R 2] {C : Finset (Finset (Fin 6))}
    (hs : C ⊆ sixTriples)
    (h : ∀ B : Matrix (Fin 6) (Fin 6) R, ∑ t ∈ sixChoices C, sixHamilton (sixMove B t) = B.det) :
    144 ≤ (sixChoices C).card := by
  apply sixCover_minimum hs
  intro X hx
  have ht : sixTriple.card = X.card :=
    (show sixTriple.card = 3 by decide).trans (mem_powersetCard.mp hx).2.symm
  obtain ⟨u, hu⟩ := sixTriple_transport ht
  change sixProjection u = X at hu
  have he := h (sixProbe R u)
  rw [sixCoefficients, ← sixUnsigned_det] at he
  simp only [sixProbe_value, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', hu] at he
  by_contra hn
  rw [CharP.cast_eq_mod R 2, Nat.mod_two_ne_one.mp hn, Nat.cast_zero] at he
  exact zero_ne_one he

end GraphMatroidUltimate
