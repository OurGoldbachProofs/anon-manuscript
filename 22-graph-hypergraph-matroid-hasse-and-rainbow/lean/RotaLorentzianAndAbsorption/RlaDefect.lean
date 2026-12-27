import RotaLorentzianAndAbsorption.RlaAbsorption
import RotaLorentzianAndAbsorption.RlaFive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))

-- At most one exceptional (n-2)-set. Larger non-rainbow defects need not be counted.
def OneDefect : Prop :=
  ∀ X Y : Finset (I × I), X.card + 2 = Fintype.card I → Y.card + 2 = Fintype.card I →
    M.r X < X.card → M.r Y < Y.card → X = Y

theorem defectDistinct (hm : Square M)
    (hg : ∀ X, X.card + 3 ≤ Fintype.card I → M.r X = X.card)
    (hd : OneDefect M) : DistinctFlats M := by
  intro a b S hs hcard hne
  by_contra! hle
  let X := fun i => insert (i,a i) (cells b S)
  have hX : ∀ i ∈ S, (X i).card = S.card + 1 ∧ M.r (X i) ≤ S.card := by
    intro i hi
    have hn : (i,a i) ∉ cells b S := fun h => hne i hi (cellsMem.mp h).2.symm
    refine ⟨(Finset.card_insert_of_notMem hn).trans (by rw [cellsCard]),?_⟩
    exact (M.mono (Finset.insert_subset
      (Finset.mem_union_left _ (cellsMem.mpr ⟨hi,rfl⟩)) Finset.subset_union_right)).trans hle
  obtain ⟨u,hu⟩ := hs
  have hex : S.card + 3 = Fintype.card I := by
    obtain ⟨hc,hr⟩ := hX u hu
    by_contra h
    have := hg (X u) (by omega)
    omega
  have hbig : 1 < S.card := by
    by_contra! hsmall
    have he : {u} = S :=
      Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu) (by simpa)
    rw [← he,sameRowRank M hm a b u (hne u hu),Finset.card_singleton] at hle
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hbig
  obtain ⟨hci,hri⟩ := hX i hi
  obtain ⟨hcj,hrj⟩ := hX j hj
  have he := hd (X i) (X j) (by omega) (by omega) (by omega) (by omega)
  have hmem : (i,a i) ∈ X j := by rw [← he]; exact Finset.mem_insert_self _ _
  have hi' := (Finset.mem_insert.mp hmem).resolve_left (fun h => hij (congrArg Prod.fst h))
  exact hne i hi (cellsMem.mp hi').2.symm

theorem oneDefectRota (hm : Square M) (hn : 3 ≤ Fintype.card I)
    (hg : ∀ X, X.card + 3 ≤ Fintype.card I → M.r X = X.card)
    (hd : OneDefect M)
    (ht : ∀ (b : I → I) i, M.r (cut b i) + 1 = Fintype.card I) :
    ∃ G, Solved M G :=
  localGirthRota M hm ⟨ht,defectDistinct M hm hg hd⟩ hn

end RotaLorentzianAndAbsorption
