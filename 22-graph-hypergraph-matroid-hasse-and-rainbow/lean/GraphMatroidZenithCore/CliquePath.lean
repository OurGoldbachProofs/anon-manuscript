import GraphMatroidZenithCore.CliqueCycle

/-! A path decomposition of the joint graph. Left vertices are switches and
right vertices are equations. No edge joins two equation vertices. -/

namespace GraphMatroidZenith
open Finset

variable {I K : Type} {k s : ℕ}

def JointEdge [Zero K] (A L : Matrix I I K) : I ⊕ I → I ⊕ I → Prop
  | .inl x, .inl y => A x y ≠ 0 ∨ A y x ≠ 0
  | .inl x, .inr y => L y x ≠ 0
  | .inr x, .inl y => L x y ≠ 0
  | .inr _, .inr _ => False

structure JointPath [Zero K] (A L : Matrix I I K)
    {T : Type} [LinearOrder T] [Fintype T]
    (bags : T → Finset (I ⊕ I)) (width : ℕ) : Prop where
  cover : ∀ x, ∃ t, x ∈ bags t
  edges : ∀ x y, JointEdge A L x y → ∃ t, x ∈ bags t ∧ y ∈ bags t
  interval : ∀ x t u v, t ≤ u → u ≤ v → x ∈ bags t → x ∈ bags v → x ∈ bags u
  small : ∀ t, (bags t).card ≤ width + 1

variable (C : SwitchOrder I k s)

/-- Before processing stage t, a slot remembers its last occurrence before t. -/
def SwitchMemory (t : Fin s) (x : I) : Prop :=
  C.time x < t ∧ ∀ y, C.slot y = C.slot x → C.time y < t → C.time y ≤ C.time x

def LiveSwitch (t : Fin s) (x : I) : Prop :=
  IsFirstSwitch C x ∨ SwitchMemory C t x ∨ C.time x = t

theorem live_interval {t u v : Fin s} (x : I) (htu : t ≤ u) (huv : u ≤ v)
    (ht : LiveSwitch C t x) (hv : LiveSwitch C v x) : LiveSwitch C u x := by
  by_cases h : IsFirstSwitch C x
  · exact Or.inl h
  have htx : C.time x ≤ t := ((ht.resolve_left h).elim (·.1.le) (·.le))
  rcases (htx.trans htu).lt_or_eq with hlt|he
  · refine Or.inr (Or.inl ⟨hlt,?_⟩)
    intro y hy hy'
    rcases hv.resolve_left h with hmem|eq
    · exact hmem.2 y hy (hy'.trans_le huv)
    · exact le_trans hy'.le (huv.trans eq.ge)
  · exact Or.inr (Or.inr he)

theorem live_prior (x y : I) (h : PriorSwitch C x y) :
    LiveSwitch C (max (C.time x) (C.time y)) x ∧
    LiveSwitch C (max (C.time x) (C.time y)) y := by
  rcases h with ⟨hs,⟨hlt,hnext⟩|⟨hfirst,hlast⟩⟩
  · rw [max_eq_right hlt.le]
    exact ⟨Or.inr (Or.inl ⟨hlt,fun z hz => hnext z (hz.trans hs)⟩),Or.inr (Or.inr rfl)⟩
  · rw [max_eq_left (hlast y rfl)]
    exact ⟨Or.inr (Or.inr rfl),Or.inl hfirst⟩

variable [Fintype I]

theorem active_card (t : Fin s) [DecidablePred (LiveSwitch C t)] :
    (univ.filter (LiveSwitch C t)).card ≤ 2*k+2 := by
  classical
  have hbound {m : ℕ} (f : I → Fin m) (a : Finset I) (hi : Set.InjOn f a) : a.card ≤ m := by
    simpa only [card_univ,Fintype.card_fin] using
      card_le_card_of_injOn (s:=a) (t:=univ) f (fun _ _ => mem_univ _) hi
  let first := univ.filter (IsFirstSwitch C)
  let last := univ.filter (SwitchMemory C t)
  let now := univ.filter (fun x => C.time x = t)
  have hf : first.card ≤ k := by
    apply hbound C.slot
    intro x hx y hy he
    exact C.sameSlot he (le_antisymm ((mem_filter.mp hx).2 y he.symm)
      ((mem_filter.mp hy).2 x he))
  have hl : last.card ≤ k := by
    apply hbound C.slot
    intro x hx y hy he
    obtain ⟨hx1,hx2⟩ := (mem_filter.mp hx).2
    obtain ⟨hy1,hy2⟩ := (mem_filter.mp hy).2
    exact C.sameSlot he (le_antisymm (hy2 x he hx1) (hx2 y he.symm hy1))
  have hn : now.card ≤ 2 := by
    apply hbound C.side
    intro x hx y hy he
    exact C.sameSide he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hsub : univ.filter (LiveSwitch C t) ⊆ first ∪ (last ∪ now) := by
    intro x hx
    simpa only [first,last,now,mem_union,mem_filter,mem_univ,true_and] using
      (show IsFirstSwitch C x ∨ SwitchMemory C t x ∨ C.time x = t from (mem_filter.mp hx).2)
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  have := card_union_le last now
  omega

abbrev SwitchTime (I : Type) [Fintype I] (s : ℕ) := Fin s ×ₗ Fin (Fintype.card I)

noncomputable def eqnTime (i : I) : SwitchTime I s :=
  toLex (max (C.time (priorSwitch C i)) (C.time i),Fintype.equivFin I i)

theorem eqnTime_injective : Function.Injective (eqnTime C) := by
  intro i j he
  exact (Fintype.equivFin I).injective (congrArg (fun t => (ofLex t).2) he)

noncomputable def switchBags (t : SwitchTime I s) : Finset (I ⊕ I) := by
  classical
  exact ((univ.filter (LiveSwitch C (ofLex t).1)).image Sum.inl) ∪
    ((univ.filter (fun i => eqnTime C i = t)).image Sum.inr)

theorem switchBags_left (t : SwitchTime I s) (i : I) :
    Sum.inl i ∈ switchBags C t ↔ LiveSwitch C (ofLex t).1 i := by
  classical
  simp [switchBags]

theorem switchBags_right (t : SwitchTime I s) (i : I) :
    Sum.inr i ∈ switchBags C t ↔ eqnTime C i = t := by
  classical
  simp [switchBags]

theorem switchBags_small (t : SwitchTime I s) : (switchBags C t).card ≤ 2*k+2+1 := by
  classical
  unfold switchBags
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_image_le.trans (active_card C (ofLex t).1))
  apply card_image_le.trans
  apply card_le_one.mpr
  intro i hi j hj
  exact eqnTime_injective C ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

theorem switchBags_now (i j : I) (h : C.time i = C.time j) :
    ∃ t, Sum.inl i ∈ switchBags C t ∧ Sum.inl j ∈ switchBags C t := by
  refine ⟨toLex (C.time i,Fintype.equivFin I i),?_,?_⟩ <;> rw [switchBags_left]
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr h.symm)

variable [DecidableEq I] [Field K]

theorem switchBags_inc (i j : I) (h : cycleIncidence C K i j ≠ 0) :
    Sum.inl j ∈ switchBags C (eqnTime C i) := by
  have hd : i = j ∨ priorSwitch C i = j := by
    by_contra! h'
    exact h (by simp [cycleIncidence,h'.1,h'.2])
  rw [switchBags_left]
  have hpair := live_prior C _ _ (priorSwitch_spec C i)
  rcases hd with rfl|rfl
  · exact hpair.2
  · exact hpair.1

theorem switchPath (A : Matrix I I K) (hadj : ∀ i j, A i j ≠ 0 → C.time i = C.time j) :
    JointPath A (cycleIncidence C K) (switchBags C) (2*k+2) where
  cover := by
    rintro (i|i)
    · obtain ⟨t,h,_⟩ := switchBags_now C i i rfl
      exact ⟨t,h⟩
    · exact ⟨eqnTime C i,(switchBags_right _ _ _).mpr rfl⟩
  edges := by
    rintro (i|i) (j|j) h
    · exact switchBags_now C i j (Or.elim h (hadj i j) (fun e => (hadj j i e).symm))
    · exact ⟨eqnTime C j,switchBags_inc C j i h,(switchBags_right _ _ _).mpr rfl⟩
    · exact ⟨eqnTime C i,(switchBags_right _ _ _).mpr rfl,switchBags_inc C i j h⟩
    · exact False.elim h
  interval := by
    rintro (i|i) t u v htu huv ht hv
    · rw [switchBags_left] at ht hv ⊢
      exact live_interval C i (Prod.Lex.monotone_fst _ _ htu)
        (Prod.Lex.monotone_fst _ _ huv) ht hv
    · rw [switchBags_right] at ht hv ⊢
      exact le_antisymm (ht.trans_le htu) (huv.trans_eq hv.symm)
  small := switchBags_small C

end GraphMatroidZenith
