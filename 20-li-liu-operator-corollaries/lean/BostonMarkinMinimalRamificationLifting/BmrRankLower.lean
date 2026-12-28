import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {G I : Type} [Group G] [Finite G] [Fintype I] [DecidableEq I]

theorem test_span (V : Submodule (ZMod 4) (I → ZMod 4))
    (hv : ∀ i : I, Pi.single i 1 ∈ V) : V = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have eq : (∑ i, v i • (Pi.single i 1 : I → ZMod 4)) = v := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  rw [← eq]
  exact V.sum_mem fun i _ => V.smul_mem (v i) (hv i)

theorem test_rank (f : G →* Multiplicative (I → ZMod 4))
    (hf : ∀ i : I, ∃ g, (f g).toAdd = Pi.single i 1) : Fintype.card I ≤ Group.rank G := by
  classical
  obtain ⟨s,hs,hg⟩ := Group.rank_spec (G := G)
  let v := s.image fun x => (f x).toAdd
  let V := Submodule.span (ZMod 4) (v : Set (I → ZMod 4))
  have allmem (g : G) : (f g).toAdd ∈ V := by
    have hx : g ∈ Subgroup.closure (s : Set G) := by rw [hg]; exact Subgroup.mem_top _
    induction hx using Subgroup.closure_induction with
    | mem x h => exact Submodule.subset_span (Finset.mem_image.mpr ⟨x,h,rfl⟩)
    | one => rw [map_one]; exact V.zero_mem
    | mul a b _ _ h k => rw [map_mul]; exact V.add_mem h k
    | inv a _ h => rw [map_inv]; exact V.neg_mem h
  have top : V = ⊤ := test_span V fun i => by
    obtain ⟨g,hg'⟩ := hf i
    rw [← hg']
    exact allmem g
  have : Fact (1 < (4:ℕ)) := ⟨by decide⟩
  have b : Module.finrank (ZMod 4) V ≤ v.card := finrank_span_finset_le_card v
  rw [top, finrank_top, Module.finrank_pi] at b
  exact b.trans (Finset.card_image_le.trans_eq hs)

end BostonMarkinMinimalRamificationLifting

end
