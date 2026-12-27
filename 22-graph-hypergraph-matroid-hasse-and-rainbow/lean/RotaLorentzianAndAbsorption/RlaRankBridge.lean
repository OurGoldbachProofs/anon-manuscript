import RotaLorentzianAndAbsorption.RlaAbsorption
import RotaLorentzianAndAbsorption.RlaFractional
import Mathlib.Combinatorics.Matroid.Rank.ENat

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {E : Type} (N : Matroid E)

theorem finiteRankValue (S : Finset E) : N.eRk S ≠ ⊤ :=
  Matroid.eRk_ne_top_iff.mpr (N.isRkFinite_of_finite S.finite_toSet)

noncomputable def fromMatroid : RankMat E where
  r X := (N.eRk X).toNat
  bound X := by
    have h := N.eRk_le_encard X
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    simpa using ENat.toNat_le_toNat h (ENat.natCast_ne_top _)
  mono {X Y} h := ENat.toNat_le_toNat (N.eRk_mono (Finset.coe_subset.mpr h))
    (finiteRankValue N Y)
  submod X Y _ := by
    have h := N.eRk_inter_add_eRk_union_le X Y
    rw [← Finset.coe_inter,← Finset.coe_union] at h
    have h' := ENat.toNat_le_toNat h (by simp )
    rw [ENat.toNat_add (finiteRankValue N _) (finiteRankValue N _),
      ENat.toNat_add (finiteRankValue N _) (finiteRankValue N _)] at h'
    exact h'

theorem indepRank (S : Finset E) : N.Indep S ↔ (fromMatroid N).r S = S.card := by
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite S.finite_toSet,
    Set.encard_coe_eq_coe_finsetCard]
  change _ ↔ (N.eRk S).toNat = S.card
  constructor
  · intro h; rw [h,ENat.toNat_natCast]
  intro h
  rw [← h, ENat.natCast_toNat (finiteRankValue N S)]

theorem baseRank [Fintype E] (S : Finset E) (hi : (fromMatroid N).r S = S.card)
    (hr : S.card = (fromMatroid N).r Finset.univ) : N.IsBase S := by
  have hind := (indepRank N S).mpr hi
  apply hind.isBase_of_eRk_ge S.finite_toSet
  rw [hind.eRk_eq_encard,Set.encard_coe_eq_coe_finsetCard,hr]
  change N.eRank ≤ ((N.eRk (Finset.univ : Finset E)).toNat : ℕ∞)
  rw [ENat.natCast_toNat (finiteRankValue N _),
    Matroid.eRk_eq_eRank (by simp : N.E ⊆ (↑(Finset.univ : Finset E) : Set E))]

variable {I : Type} [DecidableEq I] [Fintype I] (P : Matroid (I × I))

theorem squareOfRows (h : ∀ i : I, P.IsBase (row i)) (hn : 0 < Fintype.card I) :
    Square (fromMatroid P) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
  constructor
  · change (P.eRk (Finset.univ : Finset (I × I))).toNat = _
    rw [Matroid.eRk_eq_eRank (by simp : P.E ⊆ (↑(Finset.univ : Finset (I × I)) : Set (I × I))),
      ← (h i).encard_eq_eRank,Set.encard_coe_eq_coe_finsetCard,rowCard,ENat.toNat_natCast]
  exact fun j => ((indepRank P _).mp (h j).indep).trans (rowCard j)

theorem fractionalBases (h : ∀ i : I, P.IsBase (row i)) (hn : 0 < Fintype.card I) :
    ∃ w : Finset (I × I) → ℚ, (∀ T, 0 ≤ w T) ∧
      (∀ T, w T ≠ 0 → P.IsBase T ∧ ∀ i, (row i ∩ T).card = 1) ∧
      ∑ T, w T = (Fintype.card I : ℚ) ∧ ∀ e, ∑ T, w T * bit T e = 1 := by
  obtain ⟨w,hw,hc,hs,he⟩ := fractionalRota _ (squareOfRows P h hn) hn
  refine ⟨w,hw,fun T ht => ?_,hs,he⟩
  obtain ⟨hi,hr,hrow⟩ := hc T ht
  exact ⟨baseRank P _ hi hr,fun j => by rw [← rowFibre]; exact hrow j⟩

theorem nearPavingBases (h : ∀ i : I, P.IsBase (row i)) (hn : 3 ≤ Fintype.card I)
    (hg : ∀ S : Finset (I × I), S.card + 1 < Fintype.card I → P.Indep S)
    (ht : ∀ (b : I → I) i, P.Indep (cut b i)) :
    ∃ G : I → I → I, Layout G ∧ ∀ a, P.IsBase (cells (G a) Finset.univ) := by
  have hm := squareOfRows P h (by omega)
  obtain ⟨G,hL,hG⟩ := nearPavingRota _ hm (fun S hS => (indepRank P _).mp (hg S hS))
    (fun b i => by
      rw [(indepRank P _).mp (ht b i),cut,cellsCard,
        Finset.card_erase_add_one (Finset.mem_univ i),Finset.card_univ]) hn
  refine ⟨G,hL,fun a => baseRank P _ ?_ ?_⟩
  · rw [cellsCard,Finset.card_univ]; exact hG a
  rw [cellsCard,Finset.card_univ,hm.1]

end RotaLorentzianAndAbsorption
