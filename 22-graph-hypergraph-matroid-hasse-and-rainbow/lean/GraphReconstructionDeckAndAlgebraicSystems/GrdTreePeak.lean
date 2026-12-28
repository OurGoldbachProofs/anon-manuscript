import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeImprove
import GraphReconstructionDeckAndAlgebraicSystems.GrdTreeBranchPeak

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} {G H : SimpleGraph V} {p : Equiv.Perm V} {c a : V}

variable [Fintype V]

theorem treePeakReconstruction (hn : 3 ≤ Fintype.card V) (hg : G.IsTree)
    (ht : TreePeakBranches G c) : VertexReconstructible G := by
  intro H h
  have hh := (treeRecognizable hn h).mp hg
  obtain ⟨q,hq⟩ := h
  have hd : SameVDeck G H := ⟨q,hq⟩
  obtain ⟨p,hpc,hp,hmax⟩ := treeOptimizeCard (hq c)
  refine treeJoinCenter (sameMass hn hd) hp ?_
  intro a ha
  by_contra he
  have hla := treePeak_no_high hn hd hg hh hp ht ha he
  have h₂ (v) (_ : v ≠ c) (hr : (treeCut G c).Reachable a v)
      (hv : H.Adj (p c) (p v)) : valence H (p v) ≤ 2 := by
    apply treePeak_no_high_reverse hn hd hg hh hp ht hv
    intro hx
    exact he ((treeCut_unique hg ha hx hr).symm ▸ hv)
  obtain ⟨r,hrc,hr,hra,hrb⟩ := treeImproveLocal hg hh.connected hp
    (fun _ _ h => treePeak_branch ht ha hla h) h₂ ha he
  rw [hrc] at hra hrb
  rw [← hpc] at hmax
  exact he (hmax r hrc hr hrb a ha hra)

theorem treeTwoLayers (hn : 3 ≤ Fintype.card V) (hg : G.IsTree)
    (hl : ∀ y, y ≠ c → ¬G.Adj c y → valence G y ≤ 1) : VertexReconstructible G := by
  apply treePeakReconstruction hn hg (c := c)
  intro x y hx hne hr
  have hy : y ≠ c := by
    intro e
    subst y
    obtain ⟨w,_⟩ := hr.symm.exists_isPath
    cases w with
    | nil => exact hne rfl
    | cons e _ => exact e.1 rfl
  have hly := hl _ hy (fun e => hne (treeCut_unique hg hx e hr))
  omega

end GraphReconstructionDeckAndAlgebraicSystems
