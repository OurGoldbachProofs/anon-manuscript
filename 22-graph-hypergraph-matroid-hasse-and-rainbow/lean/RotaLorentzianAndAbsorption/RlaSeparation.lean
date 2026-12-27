import RotaLorentzianAndAbsorption.RlaLayout

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))
variable {G : I → I → I} {a b c i : I}

def Apart (G : I → I → I) (a b : I) (t : ℕ) : Prop :=
  Best M G t ∧ ¬ Good M (G a) ∧ ∀ i, Good M (step (G a) (G b) i)

variable {t : ℕ}

theorem apartNe (h : Apart M G a b t) : a ≠ b := by
  rintro rfl
  exact h.2.1 (by simpa [step] using h.2.2 a)

theorem carry (hp : RainbowCuts M) (hg : Best M G (t+1)) (ha : ¬ Good M (G a))
    (hi : Good M (step (G a) (G b) i)) :
    offers M (G a) (G b) ⊆ offers M (step (G b) (G a) i) (step (G a) (G b) i) := by
  intro j hj
  rw [offerMem]
  by_cases h : j = i
  · rw [h, stepBack]
    exact (transfer M hg ha hi).1
  obtain ⟨hb, hf, _⟩ := transfer M hg ha hi
  rw [freeStep M hp, stepNe _ _ h, migrate M hp hf]
  exact otherCut M hp hb (transfer M hg ha ((offerMem M _ _ _).mp hj)).2.1 (Ne.symm h)

theorem turnPair (hp : RainbowCuts M) (h : Apart M G a b (t+1)) (i : I) :
    Apart M (flipRow G a b i) b a t := by
  obtain ⟨_,hf,hh⟩ := transfer M h.1 h.2.1 (h.2.2 i)
  refine ⟨hh, by rwa [flipRight], fun j => ?_⟩
  rw [flipLeft, flipRight]
  exact (offerMem M _ _ j).mp
    (carry M hp h.1 h.2.1 (h.2.2 i) ((offerMem M _ _ j).mpr (h.2.2 j)))

theorem grow (hm : Square M) (hp : LocalGirth M) (hg : Best M G (t+1))
    (ha : ¬ Good M (G a)) (ht : 3 ≤ (offers M (G a) (G b)).card)
    (j : I) (hj : ¬ Good M (step (G a) (G b) j)) :
    ∃ H x y, Best M H t ∧ ¬ Good M (H x) ∧
      (offers M (G a) (G b)).card < (offers M (H x) (H y)).card := by
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (offers M (G a) (G b)).card by omega)
  have hb := (transfer M hg ha ((offerMem M _ _ _).mp hk)).1
  have hab : a ≠ b := by rintro rfl; exact ha hb
  have hj' : j ∉ offers M (G a) (G b) := fun ho => hj ((offerMem M _ _ _).mp ho)
  obtain ⟨l,hl,i,hi,hfree⟩ := manyCuts M hm hp hb _ ht
    ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj'⟩⟩
    (show ∀ k, G a k ≠ G b k from fun k he => hab ((hg.1 k).1 he))
  have ho := (offerMem M _ _ _).mp hi
  have h : l ≠ i := by rintro rfl; exact hl hi
  obtain ⟨_,hf,hh⟩ := transfer M hg ha ho
  refine ⟨_,b,a,hh,by rwa [flipRight],?_⟩
  rw [flipLeft, flipRight]
  apply Finset.card_lt_card
  refine ⟨carry M hp.1 hg ha ho,fun hsub => hl (hsub ?_)⟩
  rw [offerMem, freeStep M hp.1, stepNe _ _ h, migrate M hp.1 hf]
  exact hfree

theorem reachApart (hm : Square M) (hp : LocalGirth M)
    (hg : Best M G (t+4)) (ha : ¬ Good M (G a))
    (ht : 3 ≤ (offers M (G a) (G b)).card)
    (hd : Fintype.card I ≤ (offers M (G a) (G b)).card + t) :
    ∃ H x y, Apart M H x y 4 := by
  induction t generalizing G a b with
  | zero =>
    refine ⟨G,a,b,hg,ha,fun i => ?_⟩
    have he := Finset.eq_of_subset_of_card_le (Finset.subset_univ (offers M (G a) (G b)))
      (by rw [Finset.card_univ]; omega)
    rw [← offerMem,he]
    exact Finset.mem_univ _
  | succ t ih =>
    by_cases hall : ∀ j, Good M (step (G a) (G b) j)
    · exact ⟨G,a,b,reduceBudget M hg (by omega),ha,hall⟩
    push Not at hall
    obtain ⟨j,hj⟩ := hall
    obtain ⟨H,x,y,hH,hx,hgt⟩ := grow M hm hp hg ha ht j hj
    exact ih (a := x) (b := y) hH hx (by omega) (by omega)

theorem pairOfFailure (hm : Square M) (hp : LocalGirth M) (hn : 3 ≤ Fintype.card I)
    (hg : Best M G (Fintype.card I + 1)) (ha : ¬ Good M (G a)) :
    ∃ H x y, Apart M H x y 4 := by
  obtain ⟨b,hb⟩ := twoOffers M hm hp.1 hg.1 ha
  have ht := neverTwo M hp.1 hg ha hb
  exact reachApart M hm hp (t := Fintype.card I - 3) (b := b)
    (reduceBudget M hg (by omega)) ha ht (by omega)

-- For a separated pair, the third column must reject the entry in every row of the donor.
theorem thirdReject (hm : Square M) (hp : RainbowCuts M) (h : Apart M G a b (t+2))
    (hca : c ≠ a) (hcb : c ≠ b) (j : I) : ¬ Good M (step (G c) (G b) j) := by
  have hb := (transfer M h.1 h.2.1 (h.2.2 j)).1
  obtain ⟨i,hi,hfree⟩ := offRow M hm hb (show G c j ≠ G b j from
    fun he => hcb ((h.1.1 j).1 he))
  obtain ⟨_,hf,hh⟩ := transfer M h.1 h.2.1 (h.2.2 i)
  have hn : ¬ Good M (flipRow G a b i b) := by rwa [flipRight]
  have ht : Good M (step (flipRow G a b i b) (flipRow G a b i c) j) := by
    rw [flipRight, flipOther G i hca hcb, freeStep M hp, migrate M hp hf]
    exact hfree
  have hl := (transfer M hh hn ht).2.1
  rw [flipRight, flipOther G i hca hcb] at hl
  simpa only [step, Function.update_of_ne hi.symm] using hl

theorem thirdRejectBoth (hm : Square M) (hp : RainbowCuts M) (h : Apart M G a b (t+3))
    (hca : c ≠ a) (hcb : c ≠ b) (j : I) : ¬ Good M (step (G c) (G a) j) := by
  have hab := apartNe M h
  obtain ⟨i,hi⟩ : ∃ i, i ≠ j := by
    by_cases he : a = j
    · exact ⟨b, he ▸ hab.symm⟩
    exact ⟨a,he⟩
  have hl := thirdReject M hm hp (turnPair M hp h i) hcb hca j
  rw [flipLeft, flipOther G i hca hcb] at hl
  simpa only [step, Function.update_of_ne hi.symm] using hl

end RotaLorentzianAndAbsorption
