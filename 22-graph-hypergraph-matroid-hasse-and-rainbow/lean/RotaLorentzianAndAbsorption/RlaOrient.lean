import RotaLorentzianAndAbsorption.RlaOffers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))
variable {G : I → I → I} {a b c i j : I} {Q : Finset I} {t : ℕ}

-- Two turns change exactly the chosen row and a fixed spare row.
theorem prepareRows (hp : RainbowCuts M) (p : I) (hpq : p ∈ Q)
    (hca : c ≠ a) (hcb : c ≠ b) (S : Finset I) (hs : S ⊆ Q) (hps : p ∉ S)
    (h : Active M G a b Q (t + 2*S.card))
    (hr : ∀ j ∈ S, ¬ Good M (step (G c) (G b) j) ∨ ¬ Good M (step (G c) (G a) j)) :
    ∃ H, Active M H a b Q t ∧ H c = G c ∧
      (∀ j ∈ S, ¬ Good M (step (H c) (H b) j)) ∧
      ∀ k, k ∉ S → k ≠ p → H a k = G a k ∧ H b k = G b k := by
  induction S using Finset.induction_on generalizing t with
  | empty =>
    exact ⟨G,by simpa using h,rfl,by simp,fun _ _ _ => ⟨rfl,rfl⟩⟩
  | @insert j S hj ih =>
    rw [Finset.card_insert_of_notMem hj] at h
    have hjp : j ≠ p := by rintro rfl; exact hps (Finset.mem_insert_self _ _)
    have hjq := hs (Finset.mem_insert_self _ _)
    have h' := fewerSteps M h (s := (t+2) + 2*S.card) (by omega)
    obtain ⟨H,hH,he,hS,ho⟩ := ih (t := t+2) (Finset.Subset.trans (Finset.subset_insert _ _) hs)
      (fun hk => hps (Finset.mem_insert_of_mem hk)) h'
      (fun k hk => hr k (Finset.mem_insert_of_mem hk))
    obtain ⟨ha,hb⟩ := ho j hj hjp
    rcases hr j (Finset.mem_insert_self _ _) with hl | hl
    · refine ⟨H,fewerSteps M hH (by omega),he,?_,fun k hk =>
        ho k (fun hy => hk (Finset.mem_insert_of_mem hy))⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa only [he,step,hb] using hl
      exact hS k hk
    · let L := flipRow (flipRow H a b j) b a p
      have hc : L c = G c := by
        unfold L
        rw [flipOther _ _ hcb hca,flipOther _ _ hca hcb,he]
      refine ⟨L,turnActive M hp (turnActive M hp hH hjq) hpq,hc,?_,?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · have hz : L b k = G a k := by
            unfold L
            rw [flipLeft,stepNe _ _ hjp,flipRight,stepEq,ha]
          simpa only [hc,step,hz] using hl
        have hkp : k ≠ p := fun hz => hps (hz ▸ Finset.mem_insert_of_mem hk)
        have hkj : k ≠ j := fun hz => hj (hz ▸ hk)
        have hz : L b k = H b k := by
          unfold L
          rw [flipLeft,stepNe _ _ hkp,flipRight,stepNe _ _ hkj]
        simpa only [step,hz,hc,he] using hS k hk
      · intro k hk hkp
        have hkj : k ≠ j := fun hz => hk (by simp [hz])
        unfold L
        simp only [flipRight,flipLeft,stepNe _ _ hkp,stepNe _ _ hkj]
        exact ho k (fun hy => hk (Finset.mem_insert_of_mem hy)) hkp

theorem reverseOffers (hp : RainbowCuts M) (hg : Best M G (t+1)) (ha : ¬ Good M (G a))
    (hi : Good M (step (G a) (G c) i)) (j : I) (hj : ¬ Good M (step (G c) (G a) j)) :
    j ∈ offers M (flipRow G a c i c) (flipRow G a c i a) := by
  obtain ⟨hc,hf,_⟩ := transfer M hg ha hi
  rw [offerMem,flipRight,flipLeft]
  by_cases hji : j = i
  · rwa [hji,stepBack]
  rw [freeStep M hp,stepNe _ _ hji,migrate M hp hf]
  exact otherCut M hp hc hj (Ne.symm hji)

def Larger (q t : ℕ) : Prop :=
  ∃ H x y, Best M H t ∧ ¬ Good M (H x) ∧ q < (offers M (H x) (H y)).card

theorem growThree (hm : Square M) (hp : RainbowCuts M)
    (h : Active M G a b Q (t + 2*Q.card + 3))
    (hq : 3 ≤ Q.card) (he : Q = offers M (G a) (G b)) (hca : c ≠ a) (hcb : c ≠ b)
    (D : Finset I) (hd : 3 ≤ D.card) (hu : ∀ j ∈ D, j ∉ Q)
    (hout : ∀ j ∈ D, ¬ InSpan M (cells (G b) (Finset.univ \ Q)) (j,G c j)) :
    Larger M Q.card t := by
  obtain ⟨p,hp'⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
  have hsize := Finset.card_erase_add_one hp'
  have hg := fewerSteps M h (s := t+3) (by omega)
  have hb := (transfer M h.1 h.2.1 (h.2.2 p hp')).1
  have hr : ∀ j ∈ D, ¬ Good M (step (G c) (G b) j) := by
    intro j hj
    obtain ⟨i,hi,hf⟩ := outsideCut M hm hb (hout j hj)
    exact (rejectAt M hp (fewerSteps M hg (s := t+2) (by omega)) hca hcb hi
      (fun h' : i = j => hu j hj (h' ▸ hi)) hf).2
  obtain ⟨H,hH,hc,hS,hs⟩ := prepareRows M hp p hp' hca hcb (Q.erase p)
    (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
    (fewerSteps M h (s := (t+2)+2*(Q.erase p).card) (by omega))
    (fun j hj => differentChoices M hp hq hg he hm hca hcb (Finset.mem_erase.mp hj).2)
  have hu' : ∀ k, k ∉ Q → H b k = G b k := fun k hk =>
    (hs k (fun hz => hk (Finset.mem_erase.mp hz).2) (fun hz => hk (hz ▸ hp'))).2
  have heq : cells (H b) (Finset.univ \ Q) = cells (G b) (Finset.univ \ Q) :=
    Finset.image_congr fun k hk => congrArg (Prod.mk k) (hu' k (Finset.mem_sdiff.mp hk).2)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have hf : ¬ InSpan M (cells (H b) (Finset.univ \ Q)) (j,H c j) := by
    rw [heq,hc]
    exact hout j hj
  have hb' := (transfer M hH.1 hH.2.1 (hH.2.2 p hp')).1
  obtain ⟨i,hi,hfree⟩ := outsideCut M hm hb' hf
  have ht := turnActive M hp hH hi
  let L := flipRow H a b i
  have hl : Good M (step (L b) (L c) j) := by
    unfold L
    rw [flipRight,flipOther _ _ hca hcb,freeStep M hp,
      migrate M hp (transfer M hH.1 hH.2.1 (hH.2.2 i hi)).2.1]
    exact hfree
  obtain ⟨_,hbad,hbest⟩ := transfer M ht.1 ht.2.1 hl
  refine ⟨flipRow L b c j,c,b,hbest,by rw [flipRight]; exact hbad,?_⟩
  let W := (Q.erase p).erase i
  have hw : W ⊆ Q := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hdw : Disjoint W D := Finset.disjoint_left.mpr fun k hk hd' => hu k hd' (hw hk)
  have hbig : Q.card < (W ∪ D).card := by
    rw [Finset.card_union_of_disjoint hdw]
    have hh := Finset.card_le_card (show Q.erase p ⊆ insert i W by
      intro k hk
      by_cases hki : k = i
      · exact Finset.mem_insert.mpr (.inl hki)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hki,hk⟩))
    have := Finset.card_insert_le i W
    omega
  apply hbig.trans_le
  apply Finset.card_le_card
  intro k hk
  apply reverseOffers M hp ht.1 ht.2.1 hl
  rw [flipRight,flipOther _ _ hca hcb]
  rcases Finset.mem_union.mp hk with hk | hk
  · obtain ⟨hne,hk'⟩ := Finset.mem_erase.mp hk
    simpa only [step,Function.update_of_ne hne] using hS k hk'
  have hk' := hu k hk
  have hne : k ≠ i := fun hk'' => hk' (hk'' ▸ hi)
  simpa only [step,Function.update_of_ne hne,hu' k hk',hc] using hr k hk

end RotaLorentzianAndAbsorption
