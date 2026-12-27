module

public import StructuralGraphsAndMatroidFlow.SpecMatrixTree

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

open Finset

variable {V : Type*} (G : SimpleGraph V)

noncomputable def firstEnd (e : G.edgeSet) : V := e.val.out.1
noncomputable def lastEnd (e : G.edgeSet) : V := e.val.out.2

lemma ends (e : G.edgeSet) : s(firstEnd G e, lastEnd G e) = e.val :=
  Sym2.mk_fst_out_snd_out _

variable [DecidableEq V]

lemma incidenceProduct {x y : V} (hxy : x ≠ y) (e : G.edgeSet) :
    directedInc (firstEnd G) (lastEnd G) x e * directedInc (firstEnd G) (lastEnd G) y e =
      if e.val = s(x,y) then -1 else 0 := by
  have he : e.val = s(x,y) ↔
      firstEnd G e = x ∧ lastEnd G e = y ∨ firstEnd G e = y ∧ lastEnd G e = x := by
    rw [← ends G e, Sym2.eq_iff]
  simp only [directedInc, of_apply, he]
  grind

variable [Fintype V] [DecidableRel G.Adj]

lemma offDiagonal {x y : V} (hxy : x ≠ y) :
    lap (firstEnd G) (lastEnd G) x y = G.lapMatrix ℤ x y := by
  simp only [lap, Matrix.mul_apply, Matrix.transpose_apply, incidenceProduct G hxy,
    lapMatrix, degMatrix, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hxy, adjMatrix_apply]
  by_cases ha : G.Adj x y
  · let e : G.edgeSet := ⟨s(x,y), ha⟩
    rw [Fintype.sum_eq_single e]
    · simp [e, ha]
    · intro f hf
      exact ite_eq_right fun h => hf (Subtype.ext h)
  · rw [Finset.sum_eq_zero]
    · simp [ha]
    · intro e _
      exact ite_eq_right (fun he : e.val = s(x,y) => ha (show s(x,y) ∈ G.edgeSet from he ▸ e.property))

lemma rowSum {E : Type*} [Fintype E] (s t : E → V) (x : V) :
    ∑ y, lap s t x y = 0 := by
  simp only [lap, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.mul_sum]
  simp [directedInc, Finset.sum_sub_distrib]

theorem simpleLaplacian : lap (firstEnd G) (lastEnd G) = G.lapMatrix ℤ := by
  ext x y
  by_cases h : x = y
  · subst y
    let f := lap (firstEnd G) (lastEnd G)
    have hh : ∑ z, (f x z - G.lapMatrix ℤ x z) = 0 := by
      rw [Finset.sum_sub_distrib, rowSum]
      have := congrFun (G.lapMatrix_mulVec_one_eq_zero ℤ) x
      simpa [Matrix.mulVec, dotProduct] using this
    rw [Fintype.sum_eq_single x] at hh
    · exact sub_eq_zero.mp hh
    · intro y hy
      exact sub_eq_zero.mpr (offDiagonal G hy.symm)
  · exact offDiagonal G h

noncomputable def spanningTrees : Finset (Finset G.edgeSet) :=
  trees (firstEnd G) (lastEnd G)

theorem kirchhoffSimple (r : V) :
    cofactor (G.lapMatrix ℤ) r = ((spanningTrees G).card : ℤ) := by
  rw [← simpleLaplacian G, kirchhoff]
  rfl

end Spectral
end StructuralGraphsAndMatroidFlow
