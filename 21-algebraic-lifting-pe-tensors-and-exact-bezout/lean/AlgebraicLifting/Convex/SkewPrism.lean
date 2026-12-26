import AlgebraicLifting.Convex.Zonotope

/-! Two lattice parallelepipeds with a common oblique edge direction. -/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Convex
open MeasureTheory Filter Topology Finset MixedVolume
open scoped Pointwise
variable {ι : Type} [Fintype ι]

namespace Prism

abbrev Index := Fin 3
abbrev V := Fin 3 → ℝ

def edges : Index → Index → ℕ := ![![1,0,0],![0,1,0],![1,1,2]]
def longEdges : Index → Index → ℕ := ![![1,0,0],![0,2,0],![3,3,6]]

def short : Set V := zonotope (fun i => embed (edges i))
def long : Set V := zonotope (fun i => embed (longEdges i))

theorem determinant_sum (u v w : Index → V) :
    mixedVolume ![zonotope u,zonotope v,zonotope w] =
      ∑ i, ∑ j, ∑ k, |(Matrix.of ![u i,v j,w k]).det| := by
  let A : Index → Index → V := ![u,v,w]
  have h : ![zonotope u,zonotope v,zonotope w] = fun i => zonotope (A i) := by
    funext i
    fin_cases i <;> rfl
  let e : (Index × Index × Index) ≃ (Index → Index) :=
    ⟨fun p => ![p.1,p.2.1,p.2.2],fun f => (f 0,f 1,f 2),fun _ => rfl,by
      intro f; funext i; fin_cases i <;> rfl⟩
  rw [h,mixed_zonotopes,← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [← Matrix.det_transpose]
  congr 2
  ext a b
  fin_cases a <;> rfl

set_option maxHeartbeats 900000 in
theorem mixed_values :
    mixedVolume ![short,short,short] = 12 ∧ mixedVolume ![long,short,short] = 24 ∧
    mixedVolume ![long,long,short] = 44 ∧ mixedVolume ![long,long,long] = 72 := by
  unfold short long
  simp only [determinant_sum,Fin.sum_univ_three,Matrix.det_fin_three,Matrix.of_apply]
  norm_num [edges,longEdges,embed]

theorem short_volume : volume.real short = 2 := by
  have h : Body short := zonotope_body _
  have he : ![short,short,short] = fun _ : Index => short := by funext i; fin_cases i <;> rfl
  have H := mixed_values.1
  rw [he,mixedVolume_unmixed _ h.convex h.ne] at H
  norm_num [Nat.factorial] at H
  linarith

theorem long_volume : volume.real long = 12 := by
  have h : Body long := zonotope_body _
  have he : ![long,long,long] = fun _ : Index => long := by funext i; fin_cases i <;> rfl
  have H := mixed_values.2.2.2
  rw [he,mixedVolume_unmixed _ h.convex h.ne] at H
  norm_num [Nat.factorial] at H
  linarith

theorem strict_inequalities :
    volume.real short ^ 2 * volume.real long < (mixedVolume ![long,short,short] / 6)^3 ∧
      6 * volume.real short * mixedVolume ![long,long,short] < mixedVolume ![long,short,short] ^ 2 := by
  rw [short_volume,long_volume,mixed_values.2.1,mixed_values.2.2.1]
  norm_num

end Prism

end AlgebraicLifting.Convex
