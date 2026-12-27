import RotaLorentzianAndAbsorption.RlaAbsorption

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))
variable {G : I → I → I} {a b c i j : I} {Q : Finset I} {t : ℕ}

def Active (G : I → I → I) (a b : I) (Q : Finset I) (t : ℕ) : Prop :=
  Best M G t ∧ ¬ Good M (G a) ∧ ∀ i ∈ Q, Good M (step (G a) (G b) i)

theorem fewerSteps (h : Active M G a b Q t) {s : ℕ} (hs : s ≤ t) :
    Active M G a b Q s := ⟨reduceBudget M h.1 hs,h.2⟩

theorem turnActive (hp : RainbowCuts M) (h : Active M G a b Q (t+1)) (hi : i ∈ Q) :
    Active M (flipRow G a b i) b a Q t := by
  have ho := h.2.2 i hi
  obtain ⟨_,hf,hh⟩ := transfer M h.1 h.2.1 ho
  refine ⟨hh, by rwa [flipRight],fun j hj => ?_⟩
  rw [flipRight,flipLeft]
  exact (offerMem M _ _ j).mp
    (carry M hp h.1 h.2.1 ho ((offerMem M _ _ j).mpr (h.2.2 j hj)))

theorem rejectAt (hp : RainbowCuts M) (h : Active M G a b Q (t+2))
    (hca : c ≠ a) (hcb : c ≠ b) (hi : i ∈ Q) (hne : i ≠ j)
    (hf : FreeAt M (G b) i (j,G c j)) :
    Good M (G c) ∧ ¬ Good M (step (G c) (G b) j) := by
  have hh := turnActive M hp h hi
  have hs : Good M (step (flipRow G a b i b) (flipRow G a b i c) j) := by
    rw [flipRight,flipOther G i hca hcb,freeStep M hp,
      migrate M hp (transfer M h.1 h.2.1 (h.2.2 i hi)).2.1]
    exact hf
  obtain ⟨hc,hr,_⟩ := transfer M hh.1 hh.2.1 hs
  rw [flipOther G i hca hcb] at hc
  rw [flipRight,flipOther G i hca hcb] at hr
  exact ⟨hc,by simpa only [step,Function.update_of_ne hne.symm] using hr⟩

theorem outsideCut (hm : Square M) {b : I → I} (hb : Good M b)
    {z : I × I} (hz : ¬ InSpan M (cells b (Finset.univ \ Q)) z) :
    ∃ i ∈ Q, FreeAt M b i z := by
  by_contra! hn
  exact hz (closeAll M hb z Q (fullSpan M hm hb z) hn)

theorem rainbowIndependent (hp : RainbowCuts M) (v : I → I) {S : Finset I}
    (hs : S.card < Fintype.card I) : M.r (cells v S) = S.card := by
  obtain ⟨k,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (hs.trans_eq Finset.card_univ.symm)
  have hk' := Finset.mem_univ k
  have hsub := cellsMono v (show S ⊆ Finset.univ.erase k from
    fun _ hl => Finset.mem_erase.mpr ⟨fun he => hk.2 (he ▸ hl),Finset.mem_univ _⟩)
  have h := hp v k
  unfold cut at h
  have hh := Finset.card_erase_add_one hk'
  rw [Finset.card_univ] at hh
  exact (independentSubset M hsub (by rw [cellsCard]; omega)).trans (cellsCard v S)

omit [Fintype I] in
theorem closureSwap {S : Finset (I × I)} {x y : I × I}
    (hx : ¬ InSpan M S x) (hxy : InSpan M (insert y S) x) :
    InSpan M (insert x S) y := by
  have h₁ := M.mono (Finset.subset_insert x S)
  have h₂ := M.mono (Finset.subset_insert y (insert x S))
  have h₃ := rankStep M S y
  unfold InSpan at *
  rw [Finset.insert_comm] at hxy
  omega

theorem differentChoices (hp : RainbowCuts M) (hq : 3 ≤ Q.card)
    (h : Active M G a b Q (t+3)) (he : Q = offers M (G a) (G b))
    (hm : Square M) (hca : c ≠ a) (hcb : c ≠ b) (hj : j ∈ Q) :
    ¬ Good M (step (G c) (G b) j) ∨ ¬ Good M (step (G c) (G a) j) := by
  by_contra! hf
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (Q.erase j).card by
    have := Finset.card_erase_add_one hj
    omega)
  obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hi
  have hb := (transfer M h.1 h.2.1 (h.2.2 i hq')).1
  have hc : InSpan M (cut (G a) i) (j,G c j) := by
    by_contra hw
    have hr := rejectAt M hp (turnActive M hp h hq') hcb hca hq' hne (by
      rw [flipLeft,flipOther G i hca hcb,FreeAt,cutStep]
      exact hw)
    rw [flipOther G i hca hcb,flipLeft] at hr
    exact hr.2 (by simpa only [step, Function.update_of_ne hne.symm] using hf.2)
  let U := Finset.univ \ Q
  have hk : InSpan M (insert (j,G b j) (cells (G b) U)) (j,G c j) := by
    have ht : cells (G b) (Finset.univ \ Q.erase j) ⊆
        insert (j,G b j) (cells (G b) U) := by
      rintro ⟨l,y⟩ hy
      obtain ⟨hm',rfl⟩ := cellsMem.mp hy
      by_cases hl : l = j
      · subst l; exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (cellsMem.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _,fun hv => (Finset.mem_sdiff.mp hm').2
          (Finset.mem_erase.mpr ⟨hl,hv⟩)⟩,rfl⟩)
    apply spanMono M ht
    apply closeAll M hb _ _ (fullSpan M hm hb _)
    intro k hj' hz
    obtain ⟨hkj,hk⟩ := Finset.mem_erase.mp hj'
    exact (rejectAt M hp (fewerSteps M h (s := t+2) (by omega)) hca hcb hk hkj hz).2 hf.1
  have hju : j ∉ U := fun hv => (Finset.mem_sdiff.mp hv).2 hj
  have hlt : (insert j U).card < Fintype.card I := by
    rw [Finset.card_insert_of_notMem hju]
    unfold U
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have := Finset.card_le_univ Q
    omega
  have hfree : ¬ InSpan M (cells (G b) U) (j,G c j) := by
    have heq : cells (step (G b) (G c) j) (insert j U) =
        insert (j,G c j) (cells (G b) U) := by
      ext ⟨k,y⟩
      by_cases hkj : k = j
      · subst k; simp [cellsMem,stepEq,hju,eq_comm]
      simp [cellsMem,hkj,stepNe _ _ hkj]
    have hv := rainbowIndependent M hp (step (G b) (G c) j) hlt
    rw [heq,Finset.card_insert_of_notMem hju] at hv
    have hw := M.bound (cells (G b) U)
    rw [cellsCard] at hw
    unfold InSpan
    omega
  apply (freeStep M hp _ _ _).mp (h.2.2 j hj)
  rw [← badSpan M hp h.2.1 j,badSpan M hp h.2.1 i]
  refine spanOfSpanned M ?_ (closureSwap M hfree hk)
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hc
  obtain ⟨k,y⟩ := x
  obtain ⟨hy,rfl⟩ := cellsMem.mp hx
  rw [← badSpan M hp h.2.1 i,badSpan M hp h.2.1 k]
  by_contra hno
  exact (Finset.mem_sdiff.mp hy).2 (by rw [he,offerMem,freeStep M hp]; exact hno)

end RotaLorentzianAndAbsorption
