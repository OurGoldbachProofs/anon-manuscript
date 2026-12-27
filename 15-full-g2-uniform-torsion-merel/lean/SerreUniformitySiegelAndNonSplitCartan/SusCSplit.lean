import SerreUniformitySiegelAndNonSplitCartan.SusCBorel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k]

def split (k : Type*) [Field k] : Subgroup (GL (Fin 2) k) where
  carrier := {g | g ∈ borel k ∧ g.val 0 1 = 0}
  one_mem' := ⟨(borel k).one_mem,by simp⟩
  mul_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    refine ⟨(borel k).mul_mem hx hy,?_⟩
    change (x.val * y.val) 0 1 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two,ex,ey]
  inv_mem' := by
    rintro x ⟨hx,ex⟩
    refine ⟨(borel k).inv_mem hx,?_⟩
    have hh := congrArg (fun A => A 0 1) x.val_inv
    simp [Matrix.mul_apply, Fin.sum_univ_two,ex,(triangle_entry hx).1] at hh
    simpa using hh

def splitEquiv (k : Type*) [Field k] : (kˣ × kˣ) ≃ split k where
  toFun x := ⟨triangle x.1 x.2 0,triangle_mem ..,rfl⟩
  invFun g := (Units.mk0 _ (triangle_entry g.property.1).1,
    Units.mk0 _ (triangle_entry g.property.1).2)
  left_inv _ := Prod.ext (Units.ext rfl) (Units.ext rfl)
  right_inv g := by
    have h : g.val.val 1 0 = 0 := g.property.1
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact h.symm | exact g.property.2.symm

theorem split_order (k : Type*) [Field k] :
    Nat.card (split k) = (Nat.card k - 1) ^ 2 := by
  rw [← Nat.card_congr (splitEquiv k), Nat.card_prod, Nat.card_units, sq]

def swap (k : Type*) [Field k] : GL (Fin 2) k :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)

theorem swap_inv : (swap k)⁻¹ = swap k := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  change (!![(0:k), 1; 1, 0] * !![0, 1; 1, 0]) = 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem swap_normalizes : swap k ∈ Subgroup.normalizer (split k : Set (GL (Fin 2) k)) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  rw [swap_inv]
  change (g.val 1 0 = 0 ∧ g.val 0 1 = 0) ↔
    ((!![(0:k),1;1,0] * g.val * !![(0:k),1;1,0]) 1 0 = 0 ∧
      (!![(0:k),1;1,0] * g.val * !![(0:k),1;1,0]) 0 1 = 0)
  simp [Matrix.mul_apply, Fin.sum_univ_two, and_comm, Matrix.vecMul, dotProduct]

end SerreUniformitySiegelAndNonSplitCartan.Cartan
