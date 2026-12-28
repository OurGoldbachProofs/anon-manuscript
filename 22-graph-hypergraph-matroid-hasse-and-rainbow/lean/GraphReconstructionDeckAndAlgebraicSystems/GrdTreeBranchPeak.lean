import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeBranch

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

theorem treeCut_root (hc : G.Connected) {b : V} (hb : b ≠ c) :
    ∃ x, G.Adj c x ∧ (treeCut G c).Reachable x b := by
  obtain ⟨w,hw⟩ := hc.exists_isPath c b
  have hl : 1 ≤ w.length := by
    by_contra! ht
    have e := w.getVert_length
    rw [show w.length = 0 by omega, w.getVert_zero] at e
    exact hb e.symm
  have hne (i : ℕ) (h₁ : 0 < i) (h₂ : i ≤ w.length) : w.getVert i ≠ c := by
    intro e
    exact h₁.ne' (hw.getVert_injOn h₂ (Nat.zero_le _) (e.trans w.getVert_zero.symm))
  have hr (i) (hi : i ≤ w.length) (hp : 0 < i) :
      (treeCut G c).Reachable (w.getVert i) b := by
    induction hi using Nat.decreasingInduction with
    | self => rw [w.getVert_length]
    | of_succ i hi ih =>
      have he : (treeCut G c).Adj (w.getVert i) (w.getVert (i + 1)) :=
        ⟨hne _ hp hi.le, hne _ (Nat.succ_pos i) hi, w.adj_getVert_succ hi⟩
      exact he.reachable.trans (ih (Nat.succ_pos i))
  exact ⟨w.getVert 1, by simpa using w.adj_getVert_succ (i := 0) hl, hr 1 hl (by decide)⟩

variable [Fintype V]

-- Each branch either starts a short path or has a strictly highest-degree root after deletion.
def TreePeakBranches (G : SimpleGraph V) (c : V) : Prop :=
  ∀ x y, G.Adj c x → x ≠ y → (treeCut G c).Reachable x y →
    (valence G x ≤ 2 ∧ valence G y ≤ 1) ∨ valence G y + 2 ≤ valence G x

theorem treePeak_branch (hb : TreePeakBranches G c) (ha : G.Adj c a) (hla : valence G a ≤ 2)
    {b : V} (hr : (treeCut G c).Reachable a b) : valence G b ≤ 2 := by
  by_cases he : a = b
  · exact he ▸ hla
  have := hb a b ha he hr
  omega

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

-- A displaced high-degree attachment would force a still larger displaced attachment.
theorem treePeak_no_high (hn : 3 ≤ Fintype.card V) (h : SameVDeck G H)
    (hg : G.IsTree) (hh : H.IsTree) (hp : TreeCardMap G H c p) (ht : TreePeakBranches G c)
    (ha : G.Adj c a) (hm : ¬H.Adj (p c) (p a)) : valence G a ≤ 2 := by
  classical
  let U := Finset.univ.filter fun x => G.Adj c x ∧ ¬H.Adj (p c) (p x)
  have hu : a ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hm⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image U (valence G) ⟨a,hu⟩
  obtain ⟨hx₁,hx₂⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨b,hb₁,hb₂,_,hb₄⟩ := treeDegree_exchange hn h hp hx₁ hx₂
  have hbc : b ≠ c := fun e => hb₁.ne (congrArg p e.symm)
  obtain ⟨y,hy,hr⟩ := treeCut_root hg.connected hbc
  have hne : y ≠ b := fun e => hb₂ (e ▸ hy)
  have hem : y ∈ U := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy,?_⟩
    intro e
    exact hne (p.injective (treeCut_unique hh e hb₁ (treeCut_move hp hr)))
  have hmy := hmax y hem
  have hma := hmax a hu
  have ht' := ht y b hy hne hr
  omega

theorem treePeak_no_high_reverse (hn : 3 ≤ Fintype.card V) (h : SameVDeck G H)
    (hg : G.IsTree) (hh : H.IsTree) (hp : TreeCardMap G H c p) (ht : TreePeakBranches G c)
    (ha : H.Adj (p c) (p a)) (hm : ¬G.Adj c a) : valence H (p a) ≤ 2 := by
  have hs : SameVDeck H G := sameVDeck_iff.mpr (sameVDeck_iff.mp h).symm
  have hi : TreeCardMap H G (p c) p.symm := by
    intro x y hx hy
    obtain ⟨u,rfl⟩ := p.surjective x
    obtain ⟨v,rfl⟩ := p.surjective y
    simpa only [Equiv.symm_apply_apply] using
      (hp u v (fun e => hx (congrArg p e)) (fun e => hy (congrArg p e))).symm
  have hm' : ¬G.Adj (p.symm (p c)) (p.symm (p a)) := by simpa using hm
  obtain ⟨x,hx₁,hx₂,hx₃,_⟩ := treeDegree_exchange hn hs hi ha hm'
  obtain ⟨b,rfl⟩ := p.surjective x
  simp only [Equiv.symm_apply_apply] at hx₁ hx₃
  rw [← hx₃]
  exact treePeak_no_high hn h hg hh hp ht hx₁ hx₂

end GraphReconstructionDeckAndAlgebraicSystems
