import RotaLorentzianAndAbsorption.RlaAbsorption

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))

def NoTwoRowLine : Prop :=
  ∀ (a b : I → I) (i j : I), i ≠ j → a i ≠ b i → a j ≠ b j →
    2 < M.r (cells a {i,j} ∪ cells b {i,j})

theorem sameRowRank (hm : Square M) (a b : I → I) (i : I) (hd : a i ≠ b i) :
    M.r (cells a {i} ∪ cells b {i}) = 2 := by
  have hs : cells a {i} ∪ cells b {i} ⊆ row i := by
    simp [cells,Finset.insert_subset_iff,rowMem]
  rw [independentSubset M hs ((hm.2 i).trans (rowCard i).symm)]
  simp [cells,hd]

theorem fiveDistinct (hm : Square M) (hn : Fintype.card I = 5) (hl : NoTwoRowLine M) :
    DistinctFlats M := by
  intro a b S hne hs hd
  obtain ⟨i,hi⟩ := hne
  by_cases he : S = {i}
  · subst S
    rw [sameRowRank M hm a b i (hd i hi)]
    simp
  have he' : (S.erase i).Nonempty := by
    by_contra! hem
    exact he (by rw [← Finset.insert_erase hi,hem]; rfl)
  obtain ⟨j,hj⟩ := he'
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
  have hpair : {j,i} = S := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,hj',hi]
    simp [hne]
    omega
  have h := hl a b j i hne (hd j hj') (hd i hi)
  rw [hpair] at h
  omega

theorem rankFiveAbsorption (hm : Square M) (hn : Fintype.card I = 5)
    (ht : ∀ b : I → I, ∀ i : I, M.r (cut b i) = 4)
    (hl : NoTwoRowLine M) (L : I → I → I) (hL : Layout L) :
    ∃ G, Relation.ReflTransGen (Repair M) L G ∧ Solved M G :=
  monotoneAbsorption M hm
    ⟨fun b i => by rw [ht,hn],fiveDistinct M hm hn hl⟩ (by omega) L hL

theorem rankFiveRota (hm : Square M) (hn : Fintype.card I = 5)
    (ht : ∀ b : I → I, ∀ i : I, M.r (cut b i) = 4)
    (hl : NoTwoRowLine M) : ∃ G, Solved M G :=
  localGirthRota M hm
    ⟨fun b i => by rw [ht,hn],fiveDistinct M hm hn hl⟩ (by omega)

end RotaLorentzianAndAbsorption
