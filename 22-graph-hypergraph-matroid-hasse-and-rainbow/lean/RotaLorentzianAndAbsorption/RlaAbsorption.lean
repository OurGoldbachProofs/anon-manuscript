import RotaLorentzianAndAbsorption.RlaSeparation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))
variable {G : I → I → I} {a b c : I}

variable {t : ℕ}

theorem thirdOffers (hm : Square M) (hp : RainbowCuts M)
    (h : Apart M G a b (t+2)) (hca : c ≠ a) (hcb : c ≠ b) :
    ∃ i, Good M (step (G a) (G c) i) := by
  by_contra! hn
  have hr := thirdReject M hm hp h hca hcb a
  have hs : InSpan M (cut (G c) a) (a,G b a) :=
    not_not.mp (mt (freeStep M hp _ _ _).mpr hr)
  have hsub : ∀ x ∈ cut (G c) a, InSpan M (cells (G a) Finset.univ) x := by
    rintro ⟨i,y⟩ hy
    obtain ⟨_,rfl⟩ := cellsMem.mp hy
    rw [badSpan M hp h.2.1 i]
    exact not_not.mp (mt (freeStep M hp _ _ _).mpr (hn i))
  exact (freeStep M hp _ _ _).mp (h.2.2 a)
    ((badSpan M hp h.2.1 a _).mp (spanOfSpanned M hsub hs))

theorem thirdApart (hm : Square M) (hp : RainbowCuts M)
    (h : Apart M G a b (t+3)) (hca : c ≠ a) (hcb : c ≠ b) : Apart M G a c (t+3) := by
  obtain ⟨i,hi⟩ := thirdOffers M hm hp h hca hcb
  obtain ⟨hc,hf,hh⟩ := transfer M h.1 h.2.1 hi
  have hn : ¬ Good M (flipRow G a c i c) := by rwa [flipRight]
  have ht : Apart M (flipRow G a c i) c a (t+2) := by
    refine ⟨hh, hn, fun j => ?_⟩
    rw [flipRight, flipLeft]
    by_cases hj : j = i
    · rwa [hj, stepBack]
    rw [freeStep M hp, stepNe _ _ hj, migrate M hp hf]
    exact otherCut M hp hc (thirdRejectBoth M hm hp h hca hcb j) (Ne.symm hj)
  have hh' := (turnPair M hp ht i).2.2
  simp only [flipLeft, flipRight, stepBack] at hh'
  exact ⟨h.1,h.2.1,hh'⟩

theorem noApart (hm : Square M) (hp : RainbowCuts M) (h : Apart M G a b 4)
    (hca : c ≠ a) (hcb : c ≠ b) : False := by
  have ht := thirdApart M hm hp h hca hcb
  have hl := thirdReject M hm hp ht (apartNe M h).symm hcb.symm a
  have hr := (thirdApart M hm hp (turnPair M hp h a) hcb hca).2.2 a
  rw [flipRight, flipOther G a hca hcb, freeStep M hp, migrate M hp
    (transfer M h.1 h.2.1 (h.2.2 a)).2.1] at hr
  exact hl ((freeStep M hp _ _ _).mpr hr)

theorem boundedImprovement (hm : Square M) (hp : LocalGirth M)
    (hn : 3 ≤ Fintype.card I) (L : I → I → I) (hL : Layout L)
    (hbad : ¬ Good M (L a)) :
    ∃ m ≤ Fintype.card I + 1, ∃ Z, Relation.ReflTransGen (counted M) (m,L) Z ∧
      (badSet M Z.2).card < (badSet M L).card := by
  by_contra! hf
  obtain ⟨G,a,b,h⟩ := pairOfFailure M hm hp hn ⟨hL,hf⟩ hbad
  have he : ¬ (Finset.univ : Finset I) ⊆ {a,b} := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    have hne := apartNe M h
    simp [hne] at hcard
    omega
  obtain ⟨c,_,hc⟩ := Finset.not_subset.mp he
  simp at hc
  exact noApart M hm hp.1 h hc.1 hc.2

theorem forgetCount {s z : ℕ × (I → I → I)}
    (h : Relation.ReflTransGen (counted M) s z) : Relation.ReflTransGen (Repair M) s.2 z.2 := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih h.2

theorem layoutReach {H : I → I → I} (hg : Layout G)
    (h : Relation.ReflTransGen (Repair M) G H) : Layout H := by
  induction h with
  | refl => exact hg
  | tail _ h ih =>
    obtain ⟨⟨a,b,i,_,_,rfl⟩,_⟩ := h
    exact layoutFlip ih a b i

-- One defect can be absorbed in at most n+1 swaps, each preserving all but one basis.
theorem lastColumn (hm : Square M) (hp : LocalGirth M) (hn : 3 ≤ Fintype.card I)
    (L : I → I → I) (hL : Layout L) (hbad : (badSet M L).card = 1) :
    ∃ m ≤ Fintype.card I + 1, ∃ Z, Relation.ReflTransGen (counted M) (m,L) Z ∧
      Solved M Z.2 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (badSet M L).card by omega)
  obtain ⟨m,hm',Z,hz,hc⟩ := boundedImprovement M hm hp hn L hL ((badMem M L x).mp hx)
  refine ⟨m,hm',Z,hz,layoutReach M hL (forgetCount M hz),fun i => ?_⟩
  by_contra hi
  have := Finset.card_pos.mpr ⟨i,(badMem M Z.2 i).mpr hi⟩
  omega

theorem monotoneAbsorption (hm : Square M) (hp : LocalGirth M)
    (hn : 3 ≤ Fintype.card I) (L : I → I → I) (hL : Layout L) :
    ∃ G, Relation.ReflTransGen (Repair M) L G ∧ Solved M G := by
  classical
  let gs := Finset.univ.filter (Relation.ReflTransGen (Repair M) L)
  have hmem : ∀ H, H ∈ gs ↔ Relation.ReflTransGen (Repair M) L H :=
    fun H => by simp [gs]
  obtain ⟨H,hH,hmin⟩ := Finset.exists_min_image gs (fun A => (badSet M A).card)
    ⟨L,(hmem L).mpr .refl⟩
  have hR := (hmem H).mp hH
  have hbest := layoutReach M hL hR
  refine ⟨H,hR,hbest,fun i => ?_⟩
  by_contra hi
  obtain ⟨m,_,Z,hz,hc⟩ := boundedImprovement M hm hp hn H hbest hi
  exact hc.not_ge (hmin _ ((hmem _).mpr (hR.trans (forgetCount M hz))))

theorem localGirthRota (hm : Square M) (hp : LocalGirth M)
    (hn : 3 ≤ Fintype.card I) : ∃ G, Solved M G := by
  obtain ⟨G,_,hG⟩ := monotoneAbsorption M hm hp hn (fun k _ => k)
    (fun _ => Function.bijective_id)
  exact ⟨G,hG⟩

theorem pavingRota (hm : Square M) (hp : Paving M)
    (hn : 3 ≤ Fintype.card I) : ∃ G, Solved M G :=
  localGirthRota M hm (pavingLocal M hp) hn

theorem nearPavingRota (hm : Square M) (hp : NearlyPaving M)
    (hr : ∀ b : I → I, ∀ i : I, M.r (cut b i) + 1 = Fintype.card I)
    (hn : 3 ≤ Fintype.card I) : ∃ G, Solved M G :=
  localGirthRota M hm (nearLocal M hp hr) hn

end RotaLorentzianAndAbsorption
