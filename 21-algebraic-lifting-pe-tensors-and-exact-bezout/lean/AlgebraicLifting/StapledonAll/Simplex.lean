import AlgebraicLifting.StapledonAll.Bounds
import AlgebraicLifting.HStar.ReeveFrame

/-! Join of the second Reeve tetrahedron with a length-three segment.
Its fundamental box is indexed by residues modulo two and three. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.StapledonAll
open Ehrhart HStar HStarV7 MixedVolume Finset Polynomial
open scoped Pointwise Classical

namespace Example

def points : Fin 6 → Fin 5 → ℤ :=
  ![![0,0,0,0,0],![1,0,0,0,0],![0,1,0,0,0],![1,1,2,0,0],![0,0,0,0,1],![0,0,0,3,1]]

def coordinates (x : Space (Fin 5)) : Fin 6 → ℝ :=
  let a := x.2 2 / 2
  let b := x.2 3 / 3
  ![x.1-x.2 0-x.2 1+a-x.2 4,x.2 0-a,x.2 1-a,a,x.2 4-b,b]

set_option maxHeartbeats 1400000 in
theorem lift_formula (p : Fin 6 → ℝ) :
    liftMap (embedZ ∘ points) p =
      (p 0 + p 1 + p 2 + p 3 + p 4 + p 5,![p 1+p 3,p 2+p 3,p 3*2,p 5*3,p 4+p 5]) := by
  apply Prod.ext
  · simp [liftMap,Fin.sum_univ_succ]
    ring
  funext i
  fin_cases i <;> simp [liftMap,Fin.sum_univ_succ,points,embedGrid]

set_option maxHeartbeats 1000000 in
def liftEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] Space (Fin 5) where
  toLinearMap := liftMap (embedZ ∘ points)
  invFun := coordinates
  left_inv p := by
    change coordinates (liftMap (embedZ ∘ points) p) = p
    rw [lift_formula]
    funext i
    fin_cases i <;> simp [coordinates]
    ring
  right_inv x := by
    change liftMap (embedZ ∘ points) (coordinates x) = x
    rw [lift_formula]
    apply Prod.ext
    · simp [coordinates]
      ring
    funext i
    fin_cases i <;> simp [coordinates]

def frame : Frame (Fin 6) (Fin 5) := ⟨points,liftEquiv.symm,fun _ => rfl⟩

abbrev P := frame.simplex

theorem hull : IntegralHull P := by
  refine ⟨Set.range points,Set.finite_range _,?_⟩
  rw [←Set.range_comp]
  rfl

theorem full : dim P = 5 := (full_dim frame.simplex_convex frame.simplex_full).trans
  (Fintype.card_fin _)

abbrev Box := frame.Box (fun _ => 1)

theorem inj (p q : Box) (ha : p.val.2 2 = q.val.2 2) (hb : p.val.2 3 = q.val.2 3) : p = q := by
  have hw (i : Fin 6) := window_integer (p.property i) (q.property i)
  have h₁ := hw 1 (p.val.2 0 - q.val.2 0) (by
    change coordinates (castGrid p.val) 1 - coordinates (castGrid q.val) 1 = _
    simp [coordinates,castGrid,embedGrid,ha])
  have h₂ := hw 2 (p.val.2 1 - q.val.2 1) (by
    change coordinates (castGrid p.val) 2 - coordinates (castGrid q.val) 2 = _
    simp [coordinates,castGrid,embedGrid,ha])
  have h₃ := hw 4 (p.val.2 4 - q.val.2 4) (by
    change coordinates (castGrid p.val) 4 - coordinates (castGrid q.val) 4 = _
    simp [coordinates,castGrid,embedGrid,hb])
  have hxy : p.val.2 = q.val.2 := by
    funext i
    fin_cases i
    · exact sub_eq_zero.mp h₁
    · exact sub_eq_zero.mp h₂
    · exact ha
    · exact hb
    exact sub_eq_zero.mp h₃
  have ht := hw 0 (p.val.1 - q.val.1) (by
    change coordinates (castGrid p.val) 0 - coordinates (castGrid q.val) 0 = _
    simp [coordinates,castGrid,hxy])
  exact Subtype.ext (Prod.ext (sub_eq_zero.mp ht) hxy)

def reprGrid (ij : Fin 2 × Fin 3) : Grid (Fin 5) :=
  let i : ℤ := ij.1.val
  let e : ℤ := if ij.2 = 0 then 0 else 1
  (2*i+e,![i,i,i,(ij.2.val:ℤ),e])

def representative (ij : Fin 2 × Fin 3) : Box :=
  ⟨reprGrid ij,by
    intro k
    change window 1 (coordinates (castGrid (reprGrid ij)) k)
    rw [window_one]
    obtain ⟨i,j⟩ := ij
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [coordinates,reprGrid,castGrid,embedGrid]⟩

theorem bijective : Function.Bijective representative := by
  constructor
  · intro i j h
    have h₁ : (i.1.val:ℤ) = j.1.val := congrArg (fun y => y.val.2 2) h
    have h₂ : (i.2.val:ℤ) = j.2.val := congrArg (fun y => y.val.2 3) h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  intro p
  have ha : window 1 ((p.val.2 2:ℝ)/2) := p.property 3
  have hb : window 1 ((p.val.2 3:ℝ)/3) := p.property 5
  rw [window_one] at ha hb
  have h₁ : 0 ≤ p.val.2 2 ∧ p.val.2 2 < 2 := by
    exact_mod_cast (show 0 ≤ (p.val.2 2:ℝ) ∧ (p.val.2 2:ℝ) < 2 by constructor <;> linarith)
  have h₂ : 0 ≤ p.val.2 3 ∧ p.val.2 3 < 3 := by
    exact_mod_cast (show 0 ≤ (p.val.2 3:ℝ) ∧ (p.val.2 3:ℝ) < 3 by constructor <;> linarith)
  let ij : Fin 2 × Fin 3 := (⟨(p.val.2 2).toNat,by omega⟩,⟨(p.val.2 3).toNat,by omega⟩)
  exact ⟨ij,inj _ _ (Int.toNat_of_nonneg h₁.1) (Int.toNat_of_nonneg h₂.1)⟩

theorem numerator : hStar P = 1 + C 2*X + X^2 + C 2*X^3 := by
  rw [P,simplex_numerator,Frame.numerator]
  let e := Equiv.ofBijective representative bijective
  rw [←Equiv.sum_comp e]
  change (∑ ij : Fin 2 × Fin 3, (X : ℝ[X]) ^ (reprGrid ij).1.toNat) = _
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  norm_num [Fin.sum_univ_succ,reprGrid]
  rw [show C (2:ℝ) = (2:ℝ[X]) from map_ofNat _ _]
  ring

end Example
end AlgebraicLifting.StapledonAll
