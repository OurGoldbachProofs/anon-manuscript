import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgPairShapes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {S T : EdgeFamily V}

theorem algSmallPile (hn : S.card ≤ 3) (hc : S.card = T.card)
    (hs : ∀ x, s(x,x) ∉ S) (ht : ∀ x, s(x,x) ∉ T)
    (hp : S.card = 3 → AlgAllPairCards S ∧ AlgAllPairCards T) :
    edgePile S = edgePile T := by
  let p : S ≃ T := Fintype.equivOfCardEq (by simp [hc])
  have h : (Finset.univ : Finset T).val = Finset.univ.val.map p :=
    (congrArg Finset.val (Finset.map_univ_equiv p)).symm
  rw [algPileReindex, algPileReindex, h, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  exact algCommonCardCut hn hc hs ht hp _ e.property _ (p e).property

-- A nonisomorphic pair must switch between a star and a non-star.
-- In the three-edge case the non-star must have a common endpoint on every card.
theorem algSmallObstruction (hn : S.card ≤ 3) (hc : S.card = T.card)
    (hs : ∀ x, s(x,x) ∉ S) (ht : ∀ x, s(x,x) ∉ T) :
    edgePile S = edgePile T ∧ edgeOrbit S ≠ edgeOrbit T ↔
      2 ≤ S.card ∧
      ((0 < algCommon S ∧ algCommon T = 0) ∨ (algCommon S = 0 ∧ 0 < algCommon T)) ∧
      (S.card = 3 → AlgAllPairCards S ∧ AlgAllPairCards T) := by
  constructor
  · rintro ⟨h,hi⟩
    have hnq : algCommon S ≠ algCommon T := fun he => hi (algSmallIso hs ht hn h he)
    have hl : 2 ≤ S.card := by
      by_contra! hf
      exact hnq (algTinyCommon hs ht (by omega) hc)
    have hs' := algCommonOne S hl
    have ht' := algCommonOne T (by omega)
    refine ⟨hl, by omega, fun _ => ?_⟩
    by_cases h₁ : 0 < algCommon S
    · exact ⟨fun _ _ => algErasePositive h₁, algPairCardsOfStar h h₁⟩
    · have h₂ : 0 < algCommon T := by omega
      exact ⟨algPairCardsOfStar h.symm h₂,fun _ _ => algErasePositive h₂⟩
  · rintro ⟨_,hh,hp⟩
    refine ⟨algSmallPile hn hc hs ht hp, fun hi => ?_⟩
    have he := algCommonOrbit hi
    omega

theorem algSmallCollisionIff (G H : SimpleGraph V) (hn : (edgeFamily G).card ≤ 3) :
    SameEDeck G H ∧ ¬ Nonempty (G ≃g H) ↔
      (edgeFamily G).card = (edgeFamily H).card ∧ 2 ≤ (edgeFamily G).card ∧
      ((0 < algCommon (edgeFamily G) ∧ algCommon (edgeFamily H) = 0) ∨
       (algCommon (edgeFamily G) = 0 ∧ 0 < algCommon (edgeFamily H))) ∧
      ((edgeFamily G).card = 3 → AlgAllPairCards (edgeFamily G) ∧ AlgAllPairCards (edgeFamily H)) := by
  have hl (A : SimpleGraph V) (x : V) : s(x,x) ∉ edgeFamily A :=
    fun h => ((edgeFamily_adj A x x).mp h).ne rfl
  rw [edgeFamily_iso_iff, ← edgeOrbit_eq]
  constructor
  · intro h
    have hc := edgeDeck_size h.1
    exact ⟨hc,(algSmallObstruction hn hc (hl G) (hl H)).mp h⟩
  · rintro ⟨hc,h⟩
    exact (algSmallObstruction hn hc (hl G) (hl H)).mpr h

theorem algAtMostOne (G : SimpleGraph V) (hn : (edgeFamily G).card ≤ 1) :
    EdgeReconstructible G := by
  intro H h
  by_contra hi
  have hg := ((algSmallCollisionIff G H (by omega)).mp ⟨h,hi⟩).2.1
  omega

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {S : EdgeFamily V}

theorem algMatchingShape (hc : S.card = 2) (hn : algCommon S = 0) :
    ∃ a b, a ≠ b ∧ S = {a,b} ∧ ∀ x : V, x ∈ a → x ∉ b := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
  refine ⟨a,b,hab,rfl,?_⟩
  intro x ha hb
  have hm : 0 < algCommon {a,b} := (algCommonPositive _).mpr ⟨x,by simp [ha,hb]⟩
  exact hm.ne' hn

theorem algTriangleShape (hc : S.card = 3) (hn : algCommon S = 0) (hp : AlgAllPairCards S) :
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S = {s(x,y),s(x,z),s(y,z)} := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
  obtain ⟨x,hx⟩ := (algCommonPositive _).mp (hp c (by simp))
  obtain ⟨y,hy⟩ := (algCommonPositive _).mp (hp b (by simp))
  obtain ⟨z,hz⟩ := (algCommonPositive _).mp (hp a (by simp))
  have hxa := hx a (by simp [hac])
  have hxb := hx b (by simp [hbc])
  have hya := hy a (by simp [hab])
  have hyc := hy c (by simp [hbc.symm])
  have hzb := hz b (by simp [hab.symm])
  have hzc := hz c (by simp [hac.symm])
  have hnone (u : V) (h₁ : u ∈ a) (h₂ : u ∈ b) (h₃ : u ∈ c) : False := by
    have he : 0 < algCommon {a,b,c} := (algCommonPositive _).mpr ⟨u,by simp [h₁,h₂,h₃]⟩
    exact he.ne' hn
  have hxy : x ≠ y := fun e => hnone x hxa hxb (e.symm ▸ hyc)
  have hxz : x ≠ z := fun e => hnone x hxa hxb (e.symm ▸ hzc)
  have hyz : y ≠ z := fun e => hnone y hya (e.symm ▸ hzb) hyc
  refine ⟨x,y,z,hxy,hxz,hyz,?_⟩
  rw [(Sym2.mem_and_mem_iff hxy).mp ⟨hxa,hya⟩, (Sym2.mem_and_mem_iff hxz).mp ⟨hxb,hzb⟩,
    (Sym2.mem_and_mem_iff hyz).mp ⟨hyc,hzc⟩]

theorem algThreeEdgePair (G H : SimpleGraph V) (hc : (edgeFamily G).card = 3)
    (h : SameEDeck G H) (hi : ¬ Nonempty (G ≃g H)) (hn : algCommon (edgeFamily H) = 0) :
    (∃ x, ∀ e ∈ edgeFamily G, x ∈ e) ∧
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ edgeFamily H = {s(x,y),s(x,z),s(y,z)} := by
  obtain ⟨he,_,hd,hp⟩ := (algSmallCollisionIff G H (by omega)).mp ⟨h,hi⟩
  exact ⟨(algCommonPositive _).mp (by omega), algTriangleShape (he.symm.trans hc) hn (hp hc).2⟩

end GraphReconstructionDeckAndAlgebraicSystems
