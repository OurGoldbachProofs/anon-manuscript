import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgEdgeCoordinates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {S T : EdgeFamily V}

theorem algShortOrbit (hs : ∀ x, s(x,x) ∉ S) (ht : ∀ x, s(x,x) ∉ T)
    (hn : S.card ≤ 2) (h : S.card = T.card) (hc : algCommon S = algCommon T) :
    edgeOrbit S = edgeOrbit T := by
  let q : S ≃ T := Fintype.equivOfCardEq (by simp [h])
  exact algOrbitSmall hs ht (by omega) q hc fun _ h' => (hn.not_gt h').elim

theorem algTinyCommon (hs : ∀ x, s(x,x) ∉ S) (ht : ∀ x, s(x,x) ∉ T)
    (hn : S.card ≤ 1) (h : S.card = T.card) : algCommon S = algCommon T := by
  by_cases hz : S.card = 0
  · rw [Finset.card_eq_zero.mp hz, Finset.card_eq_zero.mp (h.symm.trans hz)]
  obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
  rw [algCommonSingle _ hs (Finset.mem_singleton_self a),
    algCommonSingle _ ht (Finset.mem_singleton_self b)]

theorem algErasePositive {e : Sym2 V} (h : 0 < algCommon S) :
    0 < algCommon (S.erase e) := by
  obtain ⟨x,hx⟩ := (algCommonPositive _).mp h
  exact (algCommonPositive _).mpr ⟨x,fun a ha => hx a (Finset.mem_of_mem_erase ha)⟩

def AlgAllPairCards (S : EdgeFamily V) : Prop := ∀ e ∈ S, 0 < algCommon (S.erase e)

theorem algPairCardsOfStar (h : edgePile S = edgePile T) (hs : 0 < algCommon S) :
    AlgAllPairCards T := by
  obtain ⟨q,hq⟩ := algEdgeCoordinates h
  intro e he
  obtain ⟨a,ha⟩ := q.surjective ⟨e,he⟩
  have hc := algCommonOrbit (hq a)
  rw [ha] at hc
  exact (algErasePositive hs).trans_eq hc

theorem algCommonCardCut (hn : S.card ≤ 3) (hc : S.card = T.card)
    (hs : ∀ x, s(x,x) ∉ S) (ht : ∀ x, s(x,x) ∉ T)
    (hp : S.card = 3 → AlgAllPairCards S ∧ AlgAllPairCards T) :
    ∀ a ∈ S, ∀ b ∈ T, edgeOrbit (S.erase a) = edgeOrbit (T.erase b) := by
  intro a ha b hb
  have he : (S.erase a).card = (T.erase b).card := by
    rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb, hc]
  have hle : (S.erase a).card ≤ 2 := by rw [Finset.card_erase_of_mem ha]; omega
  have hsa : ∀ x, s(x,x) ∉ S.erase a := fun x h => hs x (Finset.mem_of_mem_erase h)
  have htb : ∀ x, s(x,x) ∉ T.erase b := fun x h => ht x (Finset.mem_of_mem_erase h)
  apply algShortOrbit hsa htb hle he
  by_cases h3 : S.card = 3
  · have h2 : (S.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha,h3]
    have h₁ := algCommonOne (S.erase a) (by omega)
    have h₂ := algCommonOne (T.erase b) (by omega)
    have h₃ := (hp h3).1 a ha
    have h₄ := (hp h3).2 b hb
    omega
  · exact algTinyCommon hsa htb (by rw [Finset.card_erase_of_mem ha]; omega) he

end GraphReconstructionDeckAndAlgebraicSystems
