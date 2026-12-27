import RotaLorentzianAndAbsorption.RlaTransversal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

variable {I : Type} [DecidableEq I] [Fintype I]
variable (M : RankMat (I × I))

variable {a b c : I → I} {i j : I}

theorem closeAll (hb : Good M b) (x : I × I) (T : Finset I) (hx : InSpan M (cells b Finset.univ) x)
    (h : ∀ i ∈ T, ¬ FreeAt M b i x) : InSpan M (cells b (Finset.univ \ T)) x := by
  induction T using Finset.induction_on with
  | empty => simpa using hx
  | @insert i T _ ih =>
    have ht := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have hi : InSpan M (cut b i) x := not_not.mp (h i (by simp))
    have he : Finset.univ \ insert i T = (Finset.univ \ T) ∩ Finset.univ.erase i := by
      ext z
      simp
      tauto
    rw [he, cellsInter]
    apply spanInter M _ ht hi
    apply independentSubset M (Y := cells b Finset.univ)
    · exact Finset.union_subset (cellsMono b (Finset.subset_univ _))
        (cellsMono b (Finset.subset_univ _))
    rw [cellsCard, Finset.card_univ]
    exact hb

theorem fullSpan (hm : Square M) (hb : Good M b) (x : I × I) :
    InSpan M (cells b Finset.univ) x := by
  have := M.mono (Finset.subset_univ (insert x (cells b Finset.univ)))
  rw [hm.1] at this
  exact le_antisymm (this.trans (show M.r _ = _ from hb).ge)
    (M.mono (Finset.subset_insert _ _))

theorem offRow (hm : Square M) (hb : Good M b) (hj : c j ≠ b j) :
    ∃ i, i ≠ j ∧ FreeAt M b i (j,c j) := by
  by_contra! h
  have hs := closeAll M hb (j,c j) (Finset.univ.erase j) (fullSpan M hm hb _) fun k hk =>
    h k (Finset.mem_erase.mp hk).1
  have he : (Finset.univ : Finset I) \ Finset.univ.erase j = {j} := by ext; simp
  rw [he, show cells b {j} = {(j,b j)} by simp [cells]] at hs
  have hi := independentSubset M (show insert (j,c j) {(j,b j)} ⊆ row j by
    simp [Finset.insert_subset_iff, rowMem]) ((hm.2 j).trans (rowCard j).symm)
  have hbnd := M.bound {(j,b j)}
  simp [hj] at hi
  simp only [Finset.card_singleton] at hbnd
  unfold InSpan at hs
  omega

theorem manyCuts (hm : Square M) (hp : LocalGirth M) (hb : Good M b)
    (T : Finset I) (ht : 3 ≤ T.card) (hne : (Finset.univ \ T).Nonempty)
    (hd : ∀ j, a j ≠ b j) :
    ∃ k, k ∉ T ∧ ∃ i ∈ T, FreeAt M b i (k,a k) := by
  by_contra! h
  let S := Finset.univ \ T
  have hsiz : S.card + 3 ≤ Fintype.card I := by
    unfold S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have := Finset.card_le_univ T
    omega
  have hsub : ∀ x ∈ cells a S, InSpan M (cells b S) x := by
    rintro ⟨k,y⟩ hy
    obtain ⟨hk,rfl⟩ := cellsMem.mp hy
    exact closeAll M hb _ T (fullSpan M hm hb _) (h k (Finset.mem_sdiff.mp hk).2)
  have hhi := hp.2 a b S hne hsiz (fun j _ => hd j)
  rw [spanRank M hsub] at hhi
  exact hhi.not_ge ((M.bound _).trans (cellsCard b S).le)

-- A failed replacement in its own row forbids blocking the same point at any other cut.
theorem otherCut (hp : RainbowCuts M) (hb : Good M b)
    (hf : ¬ Good M (step b a j)) (hne : i ≠ j) : FreeAt M b i (j,a j) := by
  intro hi
  have hj : InSpan M (cut b j) (j,a j) := not_not.mp (mt (freeStep M hp b a j).mpr hf)
  have h := spanInter M (X := cut b i) (Y := cut b j) (by
    apply independentSubset M (Y := cells b Finset.univ)
    · exact Finset.union_subset (cellsMono b (Finset.subset_univ _))
        (cellsMono b (Finset.subset_univ _))
    rw [cellsCard, Finset.card_univ]
    exact hb) hi hj
  have he : insert (j,a j) (cut b i ∩ cut b j) = cut (step b a j) i := by
    ext ⟨k,l⟩
    by_cases hk : k = j
    · simp [hk, cut, cellsMem, stepEq, Ne.symm hne, eq_comm]
    simp [hk, cut, cellsMem, stepNe b a hk]
  unfold InSpan at h
  rw [he] at h
  have h₁ := hp (step b a j) i
  have h₂ := hp b i
  have hs : cut b i ∩ cut b j ⊂ cut b i := by
    refine ⟨Finset.inter_subset_left, fun hsub => ?_⟩
    have hh := hsub (show (j,b j) ∈ cut b i by simp [cut, cellsMem, Ne.symm hne])
    simp [cut, cellsMem] at hh
  have h₃ := Finset.card_lt_card hs
  have h₄ := M.bound (cut b i ∩ cut b j)
  have h₅ : (cut b i).card + 1 = Fintype.card I := by
    rw [cut, cellsCard, Finset.card_erase_add_one (Finset.mem_univ i), Finset.card_univ]
  omega

theorem twoRepair (hp : RainbowCuts M) (ha : ¬ Good M a)
    (hj : Good M (step a b j)) (hne : i ≠ j)
    (h : ∀ k, Good M (step a b k) → k = i ∨ k = j) : Good M (step b a i) := by
  by_contra hf
  have hsub : ∀ x ∈ cells (step b a i) Finset.univ, InSpan M (cells a Finset.univ) x := by
    intro x hx
    apply spanOfSpanned M (X := cut (step b a i) j) _ ((badSpan M hp hf j x).mp (spanSelf M hx))
    rintro ⟨k,y⟩ hy
    obtain ⟨hk, rfl⟩ := cellsMem.mp hy
    by_cases hki : k = i
    · subst k
      rw [stepEq]
      exact spanSelf M (by simp [cellsMem])
    rw [stepNe _ _ hki, badSpan M hp ha k]
    by_contra hfree
    exact (h k ((freeStep M hp _ _ _).mpr hfree)).elim hki (Finset.mem_erase.mp hk).1
  have hbad := hsub (j,b j) (by simp [cellsMem, stepNe b a hne.symm])
  exact (freeStep M hp _ _ j).mp hj ((badSpan M hp ha j _).mp hbad)

end RotaLorentzianAndAbsorption
