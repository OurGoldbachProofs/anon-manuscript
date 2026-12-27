import RotaLorentzianAndAbsorption.RlaGrowth
import RotaLorentzianAndAbsorption.RlaRankBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))
variable {G : I → I → I} {a b c i j : I} {Q : Finset I} {t : ℕ}

-- No restriction on non-rainbow circuits or on coincident low-rank flats.
def swapBound (n : ℕ) : ℕ := (n-3) * (if 6 ≤ n then 2*n-3 else 1) + 4

theorem rainbowImprovement (hm : Square M) (hp : RainbowCuts M) (hn : 3 ≤ Fintype.card I)
    (L : I → I → I) (hL : Layout L) (hbad : ¬ Good M (L a)) :
    ∃ m ≤ swapBound (Fintype.card I), ∃ Z, Relation.ReflTransGen (counted M) (m,L) Z ∧
      (badSet M Z.2).card < (badSet M L).card := by
  by_contra! hf
  let n := Fintype.card I
  let w := if 6 ≤ n then 2*n-3 else 1
  have hw : 1 ≤ w := by unfold w; split <;> omega
  have hw' : 6 ≤ Fintype.card I → 2*Fintype.card I-3 ≤ w := by
    intro h
    unfold w n
    rw [ite_eq_left h]
  have hg : Best M L ((n-3)*w + 4) := ⟨hL,hf⟩
  obtain ⟨b,hb⟩ := twoOffers M hm hp hL hbad
  have ht := neverTwo M hp hg hbad hb
  obtain ⟨H,x,y,h⟩ := reachRainbow M hm hp hw hw' hg hbad ht (by unfold n; omega)
  have he : ¬ (Finset.univ : Finset I) ⊆ {x,y} := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    have hne := apartNe M h
    simp [hne] at hcard
    omega
  obtain ⟨c,_,hc⟩ := Finset.not_subset.mp he
  simp at hc
  exact noApart M hm hp h hc.1 hc.2

theorem rainbowLastColumn (hm : Square M) (hp : RainbowCuts M) (hn : 3 ≤ Fintype.card I)
    (L : I → I → I) (hL : Layout L) (hbad : (badSet M L).card = 1) :
    ∃ m ≤ swapBound (Fintype.card I), ∃ Z, Relation.ReflTransGen (counted M) (m,L) Z ∧
      Solved M Z.2 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (badSet M L).card by omega)
  obtain ⟨m,hm',Z,hz,hc⟩ := rainbowImprovement M hm hp hn L hL ((badMem M L x).mp hx)
  refine ⟨m,hm',Z,hz,layoutReach M hL (forgetCount M hz),fun i => ?_⟩
  by_contra hi
  have := Finset.card_pos.mpr ⟨i,(badMem M Z.2 i).mpr hi⟩
  omega

theorem rainbowAbsorption (hm : Square M) (hp : RainbowCuts M)
    (hn : 3 ≤ Fintype.card I) (L : I → I → I) (hL : Layout L) :
    ∃ G, Relation.ReflTransGen (Repair M) L G ∧ Solved M G := by
  classical
  let gs := Finset.univ.filter (Relation.ReflTransGen (Repair M) L)
  have hmem : ∀ H, H ∈ gs ↔ Relation.ReflTransGen (Repair M) L H := by simp [gs]
  obtain ⟨H,hH,hmin⟩ := Finset.exists_min_image gs (fun A => (badSet M A).card)
    ⟨L,(hmem L).mpr .refl⟩
  have hR := (hmem H).mp hH
  refine ⟨H,hR,layoutReach M hL hR,fun i => ?_⟩
  by_contra hi
  obtain ⟨m,_,Z,hz,hc⟩ := rainbowImprovement M hm hp hn H (layoutReach M hL hR) hi
  exact hc.not_ge (hmin _ ((hmem _).mpr (hR.trans (forgetCount M hz))))

theorem rainbowRota (hm : Square M) (hp : RainbowCuts M) (hn : 3 ≤ Fintype.card I) :
    ∃ G, Solved M G := by
  obtain ⟨G,_,hG⟩ := rainbowAbsorption M hm hp hn (fun k _ => k)
    (fun _ => Function.bijective_id)
  exact ⟨G,hG⟩

theorem rainbowBases (P : Matroid (I × I)) (h : ∀ i : I, P.IsBase (row i))
    (hn : 3 ≤ Fintype.card I) (ht : ∀ (b : I → I) i, P.Indep (cut b i)) :
    ∃ G : I → I → I, Layout G ∧ ∀ a, P.IsBase (cells (G a) Finset.univ) := by
  have hm := squareOfRows P h (by omega)
  have hp : RainbowCuts (fromMatroid P) := by
    intro b i
    rw [← show (cut b i).card = (fromMatroid P).r (cut b i) from
      ((indepRank P _).mp (ht b i)).symm,cut,cellsCard,Finset.card_erase_add_one (Finset.mem_univ i),
      Finset.card_univ]
  obtain ⟨G,hL,hG⟩ := rainbowRota _ hm hp hn
  refine ⟨G,hL,fun a => baseRank P _ ?_ ?_⟩
  · rw [cellsCard,Finset.card_univ]; exact hG a
  rw [cellsCard,Finset.card_univ,hm.1]

theorem fiveLastColumn (hm : Square M) (hn : Fintype.card I = 5)
    (ht : ∀ b : I → I, ∀ i : I, M.r (cut b i) = 4)
    (L : I → I → I) (hL : Layout L) (hbad : (badSet M L).card = 1) :
    ∃ m ≤ 6, ∃ Z, Relation.ReflTransGen (counted M) (m,L) Z ∧ Solved M Z.2 := by
  have hp : RainbowCuts M := fun b i => by rw [ht,hn]
  simpa only [hn,show swapBound 5 = 6 from rfl] using
    rainbowLastColumn M hm hp (by omega) L hL hbad

end RotaLorentzianAndAbsorption
