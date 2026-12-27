import RotaLorentzianAndAbsorption.RlaOutside

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))
variable {G : I → I → I} {a b c i j : I} {Q : Finset I} {t : ℕ}

theorem rainbowGrow (hm : Square M) (hp : RainbowCuts M) (hq : 3 ≤ Q.card)
    (he : Q = offers M (G a) (G b))
    (hsmall : Q.card < Fintype.card I) {w : ℕ} (ht : 4 ≤ t) (hw : 1 ≤ w)
    (hw' : 6 ≤ Fintype.card I → 2*Fintype.card I - 3 ≤ w)
    (h : Active M G a b Q (t+w)) : Larger M Q.card t := by
  let U := Finset.univ \ Q
  let P := cells (G b) U
  have hu : Q.card + U.card = Fintype.card I := by
    unfold U
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
  have hg := fewerSteps M h (s := t+1) (by omega)
  have hb := (transfer M hg.1 hg.2.1 (hg.2.2 i hi)).1
  have hab : a ≠ b := by rintro rfl; exact h.2.1 hb
  by_cases ha : ∀ k, k ∉ Q → InSpan M P (k,G a k)
  · have hb' : ∀ k ∈ U, InSpan M P (k,G b k) := fun k hk =>
      spanSelf M (cellsMem.mpr ⟨hk,rfl⟩)
    have ha' : ∀ k ∈ U, InSpan M P (k,G a k) :=
      fun k hk => ha k (Finset.mem_sdiff.mp hk).2
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    have hle : M.r P ≤ U.card := (M.bound _).trans (cellsCard _ _).le
    have hlow := (spannedPair M hm h.1.1 hab P j (ha' j hj) (hb' j hj)).1
    by_cases hu' : U.card = 2
    · have hgt : (Fintype.card I-2)*1 < U.card * (Fintype.card I-M.r P) := by
        rw [hu']
        omega
      obtain ⟨c,hca,hcb,D,hd,hD,hout⟩ := outsideColumn M hm h.1.1 hab P U ha' hb' 1 hgt
      exact (noTwoOutside M hm hp (fewerSteps M h (s := 0+3) (by omega)) hq hab hca hcb
        hu' ha D hd hD hout).elim
    have hu3 : 3 ≤ U.card := by omega
    have hgt : (Fintype.card I-2)*2 < U.card * (Fintype.card I-M.r P) :=
      (outsideInequality _ _ _ hu hq hu3).trans_le (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨c,hca,hcb,D,hd,hD,hout⟩ := outsideColumn M hm h.1.1 hab P U ha' hb' 2 hgt
    have := hw' (by omega)
    exact growThree M hm hp (fewerSteps M h (by omega)) hq he hca hcb D hd
      (fun _ hk => (Finset.mem_sdiff.mp (hD hk)).2) hout
  push Not at ha
  obtain ⟨l,hl,hout⟩ := ha
  obtain ⟨k,hk,hf⟩ := outsideCut M hm hb hout
  have ho := hg.2.2 k hk
  have hne : l ≠ k := fun hh => hl (hh ▸ hk)
  obtain ⟨_,hn,hH⟩ := transfer M hg.1 hg.2.1 ho
  refine ⟨_,b,a,hH,by rwa [flipRight],?_⟩
  rw [flipLeft, flipRight]
  apply Finset.card_lt_card
  refine ⟨he ▸ carry M hp hg.1 hg.2.1 ho,fun hsub => hl (hsub ?_)⟩
  rw [offerMem,freeStep M hp,stepNe _ _ hne,migrate M hp hn]
  exact hf

theorem reachRainbow (hm : Square M) (hp : RainbowCuts M) {w : ℕ}
    (hw : 1 ≤ w) (hw' : 6 ≤ Fintype.card I → 2*Fintype.card I - 3 ≤ w)
    (hg : Best M G (t*w+4)) (ha : ¬ Good M (G a))
    (ht : 3 ≤ (offers M (G a) (G b)).card)
    (hd : Fintype.card I ≤ (offers M (G a) (G b)).card + t) :
    ∃ H x y, Apart M H x y 4 := by
  induction t generalizing G a b with
  | zero =>
    refine ⟨G,a,b,by simpa using hg,ha,fun i => ?_⟩
    have he := Finset.eq_of_subset_of_card_le (Finset.subset_univ (offers M (G a) (G b)))
      (by rw [Finset.card_univ]; omega)
    rw [← offerMem,he]
    exact Finset.mem_univ _
  | succ t ih =>
    let Q := offers M (G a) (G b)
    by_cases hlt : Q.card < Fintype.card I
    · rw [Nat.succ_mul] at hg
      have h : Active M G a b Q (t*w+4+w) := ⟨reduceBudget M hg (by omega),ha,
        fun j hj => (offerMem M _ _ j).mp hj⟩
      obtain ⟨H,x,y,hH,hx,hgt⟩ := rainbowGrow M hm hp ht rfl hlt (by omega) hw hw' h
      exact ih (a := x) (b := y) hH hx (by omega) (by omega)
    refine ⟨G,a,b,reduceBudget M hg (by omega),ha,fun j => ?_⟩
    have he := Finset.eq_of_subset_of_card_le (Finset.subset_univ Q)
      (by rw [Finset.card_univ]; omega)
    exact (offerMem M _ _ j).mp (show j ∈ Q by rw [he]; exact Finset.mem_univ _)

end RotaLorentzianAndAbsorption
