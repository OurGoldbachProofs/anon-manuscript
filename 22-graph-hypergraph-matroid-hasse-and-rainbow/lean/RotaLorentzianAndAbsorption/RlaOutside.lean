import RotaLorentzianAndAbsorption.RlaOrient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))
variable {G : I → I → I} {a b c i j : I} {Q : Finset I} {t : ℕ}

theorem rowOutside (hm : Square M) (hg : Layout G) (P : Finset (I × I))
    (k : I) (V : Finset I) (hv : ∀ c, c ∉ V → InSpan M P (k,G c k)) :
    Fintype.card I ≤ M.r P + V.card := by
  let X := (Finset.univ \ V).image fun c => (k,G c k)
  have hx : X ⊆ row k := by
    intro z hz
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hz
    exact rowMem _ _
  have hc : X.card = Fintype.card I - V.card := by
    unfold X
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun c => (k,G c k)) from
      fun _ _ he => (hg k).1 (congrArg Prod.snd he)),
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  have hi := independentSubset M hx ((hm.2 k).trans (rowCard k).symm)
  have hs : ∀ z ∈ X, InSpan M P z := by
    intro z hz
    obtain ⟨c,hh,rfl⟩ := Finset.mem_image.mp hz
    exact hv c (Finset.mem_sdiff.mp hh).2
  have hle := M.mono (show X ⊆ X ∪ P from Finset.subset_union_left)
  rw [spanRank M hs,hi,hc] at hle
  omega

-- At most d entries outside the flat per other column cannot account for all row bases.
theorem outsideColumn (hm : Square M) (hg : Layout G) (hab : a ≠ b)
    (P : Finset (I × I)) (U : Finset I)
    (ha : ∀ j ∈ U, InSpan M P (j,G a j)) (hb : ∀ j ∈ U, InSpan M P (j,G b j))
    (d : ℕ) (hgt : (Fintype.card I - 2) * d < U.card * (Fintype.card I - M.r P)) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ∃ D : Finset I, d < D.card ∧ D ⊆ U ∧
      ∀ j ∈ D, ¬ InSpan M P (j,G c j) := by
  classical
  let V : Finset I := Finset.univ \ {a,b}
  let W (j c : I) := ¬ InSpan M P (j,G c j)
  have hlow : ∀ j ∈ U, Fintype.card I - M.r P ≤ (V.filter (W j)).card := by
    intro j hj
    apply Nat.sub_le_iff_le_add'.mpr
    apply rowOutside M hm hg P j
    intro c hc
    by_cases he : c = a
    · rw [he]; exact ha j hj
    by_cases he' : c = b
    · rw [he']; exact hb j hj
    by_contra hz
    exact hc (Finset.mem_filter.mpr ⟨by simp [V,he,he'],hz⟩)
  by_contra! hn
  have hupp : ∀ c ∈ V, (U.filter (fun j => W j c)).card ≤ d := by
    intro c hc
    have hne : c ≠ a ∧ c ≠ b := by simpa [V] using hc
    by_contra! hl
    obtain ⟨j,hj,hf⟩ := hn c hne.1 hne.2 _ hl (Finset.filter_subset _ _)
    exact (Finset.mem_filter.mp hj).2 hf
  have hv : V.card = Fintype.card I - 2 := by
    unfold V
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    simp [hab]
  apply hgt.not_ge
  calc
    _ = ∑ _j ∈ U, (Fintype.card I - M.r P) := by simp
    _ ≤ ∑ j ∈ U, (V.filter (W j)).card := Finset.sum_le_sum hlow
    _ = ∑ c ∈ V, (U.filter (fun j => W j c)).card := by
      have he : ∀ (S : Finset I) (p : I → Prop) [DecidablePred p],
          (S.filter p).card = ∑ i ∈ S, if p i then 1 else 0 := by
        intro S p _
        rw [← Finset.sum_filter]
        simp
      simp only [he]
      rw [Finset.sum_comm]
    _ ≤ ∑ _c ∈ V, d := Finset.sum_le_sum hupp
    _ = _ := by simp [hv]

theorem outsideInequality (q u n : ℕ) (h : q + u = n) (hq : 3 ≤ q) (hu : 3 ≤ u) :
    (n-2)*2 < u*q := by
  have hs := Nat.mul_pos (show 0 < u-2 by omega) (show 0 < q-2 by omega)
  have h' : (u-2+2) * (q-2+2) = u*q := by
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
  simp only [Nat.add_mul,Nat.mul_add] at h'
  omega

theorem spannedPair (hm : Square M) (hg : Layout G) (hab : a ≠ b)
    (P : Finset (I × I)) (j : I) (ha : InSpan M P (j,G a j)) (hb : InSpan M P (j,G b j)) :
    2 ≤ M.r P ∧ (M.r P ≤ 2 → ∀ z ∈ P, InSpan M {(j,G a j),(j,G b j)} z) := by
  let S : Finset (I × I) := {(j,G a j),(j,G b j)}
  have hs : M.r S = 2 := by
    have hd : G a j ≠ G b j := fun he => hab ((hg j).1 he)
    rw [independentSubset M (show S ⊆ row j by simp [S,Finset.insert_subset_iff,rowMem])
      ((hm.2 j).trans (rowCard j).symm)]
    simp [S,hd]
  have hu : M.r (S ∪ P) = M.r P := spanRank M (by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    exact hb)
  have hle := M.mono (show S ⊆ S ∪ P from Finset.subset_union_left)
  refine ⟨by omega, fun h z hz => ?_⟩
  apply (spanEqual M (show S ⊆ S ∪ P from Finset.subset_union_left) (by omega)).mp
  exact spanSelf M (Finset.mem_union_right _ hz)

theorem noTwoOutside (hm : Square M) (hp : RainbowCuts M)
    (h : Active M G a b Q (t+3)) (hq : 3 ≤ Q.card) (hab : a ≠ b)
    (hc : c ≠ a) (hc' : c ≠ b)
    (hu : (Finset.univ \ Q).card = 2)
    (hsub : ∀ k, k ∉ Q → InSpan M (cells (G b) (Finset.univ \ Q)) (k,G a k))
    (D : Finset I) (hd : 1 < D.card) (hD : D ⊆ Finset.univ \ Q)
    (hout : ∀ k ∈ D, ¬ InSpan M (cells (G b) (Finset.univ \ Q)) (k,G c k)) : False := by
  let U := Finset.univ \ Q
  let P := cells (G b) U
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp hd
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
  have hb := (transfer M h.1 h.2.1 (h.2.2 i hi)).1
  have hr : ∀ l ∈ D, Good M (G c) ∧ ¬ Good M (step (G c) (G b) l) := by
    intro l hl
    obtain ⟨m,hm',hf⟩ := outsideCut M hm hb (hout l hl)
    exact rejectAt M hp (fewerSteps M h (s := t+2) (by omega)) hc hc' hm'
      (fun he => (Finset.mem_sdiff.mp (hD hl)).2 (he ▸ hm')) hf
  have ha : ¬ Good M (step (G c) (G a) j) := by
    have ht := turnActive M hp h hi
    have hb' := (transfer M ht.1 ht.2.1 (ht.2.2 i hi)).1
    have hno : ¬ InSpan M (cells (flipRow G a b i a) U) (j,flipRow G a b i c j) := by
      rw [flipLeft,flipOther _ _ hc hc']
      intro hz
      apply hout j hj
      refine spanOfSpanned M ?_ hz
      rintro ⟨l,y⟩ hy
      obtain ⟨hl,rfl⟩ := cellsMem.mp hy
      have hl' := (Finset.mem_sdiff.mp hl).2
      rw [stepNe _ _ (show l ≠ i from fun he => hl' (he ▸ hi))]
      exact hsub l hl'
    obtain ⟨m,hm',hf⟩ := outsideCut M hm hb' hno
    have hnj : m ≠ j := fun he => (Finset.mem_sdiff.mp (hD hj)).2 (he ▸ hm')
    have hr' := (rejectAt M hp ht hc' hc hm' hnj hf).2
    rw [flipOther _ _ hc hc',flipLeft] at hr'
    have hji : j ≠ i := fun he => (Finset.mem_sdiff.mp (hD hj)).2 (he ▸ hi)
    simpa only [step,Function.update_of_ne hji] using hr'
  have hz := spannedPair M hm h.1.1 hab P j (hsub j (Finset.mem_sdiff.mp (hD hj)).2)
    (spanSelf M (cellsMem.mpr ⟨hD hj,rfl⟩))
  have hle : M.r P ≤ 2 := (M.bound _).trans (by rw [cellsCard]; exact hu.le)
  apply otherCut M hp (hr j hj).1 (hr k hk).2 hjk
  refine spanOfSpanned M ?_ (hz.2 hle (k,G b k) (cellsMem.mpr ⟨hD hk,rfl⟩))
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact not_not.mp (mt (freeStep M hp _ _ _).mpr ha)
  exact not_not.mp (mt (freeStep M hp _ _ _).mpr (hr j hj).2)

end RotaLorentzianAndAbsorption
