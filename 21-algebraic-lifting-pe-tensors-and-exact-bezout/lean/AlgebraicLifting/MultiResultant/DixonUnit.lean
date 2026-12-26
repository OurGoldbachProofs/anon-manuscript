import AlgebraicLifting.MultiResultant.DixonGrid

/-! A four-corner specialization with diagonal entries in the integer units. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant.Dixon

open EffectiveNS.Biprojective Finset MvPolynomial

variable {a b : ℕ}

def corners (a b : ℕ) (i : Index (degs a b)) : ℤ :=
  if i.1 = 0 then (if i.2 = 0 then 1 else 0)
  else if i.1 = 1 then (if i.2 = (Fin.last _,Fin.last _) then 1 else 0)
  else (if i.2 = (Fin.last _,0) then 1 else 0) + (if i.2 = (0,Fin.last _) then 1 else 0)

theorem corner_entries (i j : Side a b) :
    matrix (corners a b) i j =
      entry 0 (Fin.last _,Fin.last _) (Fin.last _,0) i j +
      entry 0 (Fin.last _,Fin.last _) (0,Fin.last _) i j := by
  rw [matrix,Matrix.of_apply,Fintype.sum_eq_single (0 : Box a b)]
  · rw [Fintype.sum_eq_single (Fin.last a, Fin.last b)]
    · have h0 : corners a b ⟨0,(0 : Box a b)⟩ = 1 := ite_eq_left rfl
      have h1 : corners a b ⟨1,(Fin.last a,Fin.last b)⟩ = 1 := ite_eq_left rfl
      have h (w : Box a b) : corners a b ⟨2,w⟩ =
          (if w = (Fin.last a,0) then 1 else 0) +
          (if w = (0,Fin.last b) then 1 else 0) := rfl
      erw [h0,h1]
      simp only [h,Int.cast_id,one_mul]
      simp [add_mul,ite_mul,sum_add_distrib]
    intro v hv
    have he : corners a b ⟨1,v⟩ = 0 := ite_eq_right hv
    simp [he]
  intro u hu
  have he : corners a b ⟨0,u⟩ = 0 := ite_eq_right hu
  simp [he]

def sign (i : Side a b) : ℤ := if i.2.2 then -1 else 1

theorem corner_diagonal (a b : ℕ) :
    matrix (corners a b) = Matrix.diagonal sign := by
  ext i j
  rw [corner_entries, Matrix.diagonal_apply]
  obtain ⟨p,q,m⟩ := i
  obtain ⟨s,t,n⟩ := j
  cases m <;> cases n <;>
    simp [entry,row,col,sx,sy,flag,bit,p.isLt,t.isLt,sign,Fin.ext_iff] <;>
    split_ifs <;> omega

theorem unit_value (_ha : 0 < a) (_hb : 0 < b) :
    ∃ c : Index (degs a b) → ℤ,
      IsUnit (spec c (matrix (X : Index (degs a b) → CoeffRing (degs a b))).det) := by
  refine ⟨corners a b,?_⟩
  have he : spec (corners a b) ∘ X = corners a b := funext fun i => eval₂Hom_X' _ _ i
  rw [RingHom.map_det,RingHom.mapMatrix_apply,map_matrix,he,corner_diagonal,Matrix.det_diagonal]
  apply IsUnit.prod_univ_iff.mpr
  intro i
  rw [Int.isUnit_iff]
  unfold sign
  split <;> simp

end AlgebraicLifting.MultiResultant.Dixon
