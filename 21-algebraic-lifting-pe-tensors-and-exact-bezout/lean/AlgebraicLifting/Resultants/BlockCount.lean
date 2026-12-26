import AlgebraicLifting.Resultants.Partition

/-! Exact sizes of the three disjoint column sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open Finset
variable {d : Fin 3 → ℕ}

def divisibleRows (d : Fin 3 → ℕ) (i : Fin 3) : Finset (Rows d) :=
  univ.filter fun s => d i ≤ s.val i

theorem mem_divisible {s : Rows d} {i : Fin 3} : s ∈ divisibleRows d i ↔ d i ≤ s.val i := by
  simp [divisibleRows]

theorem divisible_card (d : Fin 3 → ℕ) (i : Fin 3) :
    #(divisibleRows d i) = (critical d + 2 - d i).choose 2 := by
  rw [← card_layer,← card_univ]
  apply card_bij (fun s h => removePower s i (mem_divisible.mp h))
  · intros
    exact mem_univ _
  · intro a ha b hb e
    have h := congrArg Subtype.val e
    apply Subtype.ext
    simp only [removePower] at h
    exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (mem_divisible.mp ha))).symm.trans
      ((congrArg (· + Finsupp.single i (d i)) h).trans
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (mem_divisible.mp hb))))
  intro t _
  let s : Rows d := ⟨Finsupp.single i (d i) + t.val, by
    rw [mem_layers,map_add,Finsupp.degree_single,add_zero,add_comm,layer_degree]⟩
  have hs : s ∈ divisibleRows d i := mem_divisible.mpr (Finsupp.single_le_iff.mp le_self_add)
  exact ⟨s,hs,Subtype.ext (add_tsub_cancel_left _ _)⟩

theorem intersection_card {i j : Fin 3} (h : i ≠ j) (d : Fin 3 → ℕ) :
    #(divisibleRows d i ∩ divisibleRows d j) = (critical d + 2 - (d i + d j)).choose 2 := by
  have he : divisibleRows d i ∩ divisibleRows d j = univ.image (pairRow (d := d) i j) := by
    ext s
    simp only [mem_inter,mem_divisible,mem_image,mem_univ,true_and]
    exact ⟨fun hs => exists_pair h hs.1 hs.2,
      by rintro ⟨t,rfl⟩; exact ⟨pair_left _ _ _,pair_right _ _ _⟩⟩
  rw [he,card_image_of_injective _ (pairRow_injective d i j),card_univ,card_layer]

theorem block_total (d : Fin 3 → ℕ) :
    #(block d 0) + (#(block d 1) + #(block d 2)) = (critical d+2).choose 2 := by
  have hd : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (block d) :=
    fun _ _ _ _ hij => partition_disjoint d hij
  have h := card_biUnion hd
  rw [partition_cover,card_univ,rows_card,Fin.sum_univ_three] at h
  rw [← add_assoc, h]

theorem block_sizes (hd : ∀ i, 0 < d i) :
    #(block d 0) = (d 1+d 2).choose 2 ∧
    #(block d 1) = (d 0).choose 2 + d 0*d 2 ∧
    #(block d 2) = d 0*d 1 := by
  have h₀ : block d 0 = divisibleRows d 0 := by
    ext s
    rw [mem_block,mem_divisible,tag]
    split_ifs <;> simp_all
  have h₁ : block d 1 = divisibleRows d 1 \ (divisibleRows d 0 ∩ divisibleRows d 1) := by
    ext s
    rw [mem_block,mem_sdiff,mem_inter,mem_divisible,mem_divisible,tag]
    split_ifs <;> simp_all
  have ht := block_total d
  have := hd 0
  have := hd 1
  have := hd 2
  have hc : critical d + 2 = d 0 + d 1 + d 2 := by unfold critical; omega
  have ha : #(block d 0) = (d 1 + d 2).choose 2 := by
    rw [h₀,divisible_card,show critical d + 2 - d 0 = d 1 + d 2 by omega]
  have hb : #(block d 1) = (d 0).choose 2 + d 0*d 2 := by
    rw [h₁,card_sdiff_of_subset inter_subset_right,divisible_card,
      intersection_card (by decide : (0 : Fin 3) ≠ 1),
      show critical d + 2 - d 1 = d 0 + d 2 by omega,
      show critical d + 2 - (d 0+d 1) = d 2 by omega,
      choose_two_sum,Nat.add_sub_cancel]
  refine ⟨ha,hb,?_⟩
  rw [ha,hb,hc, add_assoc (d 0) (d 1) (d 2), choose_two_sum (d 0),Nat.mul_add] at ht
  omega

end AlgebraicLifting.Resultants
