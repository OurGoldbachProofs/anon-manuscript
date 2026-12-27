import LogRankSignedRectangleAndTensorSystems.LrsPartition
import LogRankSignedRectangleAndTensorSystems.LrsSQuasi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y I : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {t : ℕ}

theorem large_of_cover [Fintype I] (a : I → Set X) (b : I → Set Y)
    (cover : ∀ x y, ∃ i, x ∈ a i ∧ y ∈ b i)
    (mono : ∀ i, ∃ v : ℝ, ∀ x ∈ a i, ∀ y ∈ b i, M x y = v)
    (cost : Fintype.card I ≤ 2 ^ t) : Large M t := by
  classical
  let A := fun i => (a i).toFinset
  let B := fun i => (b i).toFinset
  let R := fun i => A i ×ˢ B i
  have eq : Finset.univ.biUnion R = Finset.univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨x,y⟩
    obtain ⟨i,hx,hy⟩ := cover x y
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_product.mpr
      ⟨Set.mem_toFinset.mpr hx,Set.mem_toFinset.mpr hy⟩⟩
  have hc : Fintype.card X * Fintype.card Y ≤ ∑ i, (R i).card := by
    have h := Finset.card_biUnion_le (s := Finset.univ) (t := R)
    rwa [eq, Finset.card_univ, Fintype.card_prod] at h
  by_cases h : (Finset.univ : Finset I).Nonempty
  · obtain ⟨i,_,hm⟩ := Finset.exists_max_image _ (fun j => (R j).card) h
    have ht := Finset.sum_le_card_nsmul _ (fun j => (R j).card) _ hm
    rw [Finset.card_univ, smul_eq_mul] at ht
    obtain ⟨v,hv⟩ := mono i
    refine ⟨A i,B i,(hc.trans ht).trans ?_,v,fun x hx y hy =>
      hv _ (Set.mem_toFinset.mp hx) _ (Set.mem_toFinset.mp hy)⟩
    rw [← Finset.card_product]
    exact Nat.mul_le_mul_right _ cost
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hc
    exact ⟨∅,∅,hc.trans (Nat.zero_le _),0,by simp⟩

theorem chi_large (h : Binary M) (hc : chi M ≤ 2 ^ t) : Large M t := by
  obtain ⟨a,b,h1⟩ := covers_of_partition h (nrr_spec h)
  obtain ⟨u,v,h0⟩ := covers_of_partition (flip_binary h) (nrr_spec (flip_binary h))
  apply large_of_cover (M := M) (Sum.elim a u) (Sum.elim b v)
  · intro x y
    rcases h x y with e|e
    · obtain ⟨i,hi⟩ := (h0 x y).mp (by simp [flipTable,e])
      exact ⟨Sum.inr i,hi⟩
    · obtain ⟨i,hi⟩ := (h1 x y).mp e
      exact ⟨Sum.inl i,hi⟩
  · rintro (i|i)
    · exact ⟨1,fun _ hx _ hy => (h1 _ _).mpr ⟨i,hx,hy⟩⟩
    · refine ⟨0,fun x hx y hy => ?_⟩
      have e : 1 - M x y = 1 := (h0 x y).mpr ⟨i,hx,hy⟩
      linarith
  · simpa [chi] using hc

theorem protocol_large (h : Binary M) : Large M (D M) := chi_large h (chi_le_power h)

end LogRankSignedRectangleAndTensorSystems
