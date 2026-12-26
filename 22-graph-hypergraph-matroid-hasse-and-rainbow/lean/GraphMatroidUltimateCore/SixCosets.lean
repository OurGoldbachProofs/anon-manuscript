import GraphMatroidUltimateCore.SixData

/-!
A set of triples specifies right translates of the eight patterns. Every triple
occurs equally often as the image of the first three slots.
-/

namespace GraphMatroidUltimate

open Equiv Finset

def sixProjection (t : Perm (Fin 6)) : Finset (Fin 6) := sixTriple.image t

def sixChoices (C : Finset (Finset (Fin 6))) : Finset (Perm (Fin 6)) :=
  univ.filter fun t => sixProjection t ∈ C

theorem sixProjection_mem (t : Perm (Fin 6)) : sixProjection t ∈ sixTriples := by
  rw [sixTriples, mem_powersetCard, sixProjection, card_image_of_injective _ t.injective]
  exact ⟨subset_univ _, by decide⟩

theorem sixProjection_mul (s t : Perm (Fin 6)) :
    sixProjection (s * t) = (sixProjection t).image s := by
  rw [sixProjection, sixProjection, image_image, Perm.coe_mul]

theorem sixTriple_transport {X Y : Finset (Fin 6)} (h : X.card = Y.card) :
    ∃ s : Perm (Fin 6), X.image s = Y := by
  let f : X ≃ Y := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h])
  let s : Perm (Fin 6) := f.extendSubtype
  refine ⟨s, eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact f.extendSubtype_mem i hi
  · rw [card_image_of_injective _ s.injective, h]

theorem sixFiber_equal {X Y : Finset (Fin 6)} (h : X.card = Y.card) :
    (univ.filter fun t => sixProjection t = X).card =
      (univ.filter fun t => sixProjection t = Y).card := by
  obtain ⟨s, hs⟩ := sixTriple_transport h
  apply card_equiv (Equiv.mulLeft s)
  intro t
  change t ∈ _ ↔ s * t ∈ _
  simp only [mem_filter, mem_univ, true_and, sixProjection_mul, ← hs]
  exact (Finset.image_injective s.injective).eq_iff.symm

theorem sixFiber_size {X : Finset (Fin 6)} (h : X ∈ sixTriples) :
    (univ.filter fun t => sixProjection t = X).card = 36 := by
  have ht : (univ : Finset (Perm (Fin 6))).card = 720 := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  have hc : sixTriples.card = 20 := by
    rw [sixTriples, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  have he : (∑ _Y ∈ sixTriples, (univ.filter fun t => sixProjection t = X).card) = 720 := by
    rw [← ht, card_eq_sum_card_fiberwise (f := sixProjection) (s := univ) (t := sixTriples)
      (fun i _ => sixProjection_mem i)]
    refine sum_congr rfl fun Y hY => sixFiber_equal ?_
    exact (mem_powersetCard.mp h).2.trans (mem_powersetCard.mp hY).2.symm
  rw [sum_const, smul_eq_mul, hc] at he
  exact Nat.mul_left_cancel (by decide : 0 < 20) he

theorem sixChoices_size {C : Finset (Finset (Fin 6))} (hc : C ⊆ sixTriples) :
    (sixChoices C).card = C.card * 36 := by
  rw [sixChoices, ← sum_card_fiberwise_eq_card_filter, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun _ h => sixFiber_size (hc h)

theorem sixChoices_long : (sixChoices sixLong).card = 216 := by
  rw [sixChoices_size sixLong_size.1, sixLong_size.2]

theorem sixChoices_short : (sixChoices sixShort).card = 144 := by
  rw [sixChoices_size sixShort_size.1, sixShort_size.2]

end GraphMatroidUltimate
