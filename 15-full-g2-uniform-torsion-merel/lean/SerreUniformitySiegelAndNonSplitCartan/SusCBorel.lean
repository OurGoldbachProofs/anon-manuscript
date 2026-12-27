import SerreUniformitySiegelAndNonSplitCartan.SusCDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k]

/-- Stabilizer of the first coordinate line. -/
def borel (k : Type*) [Field k] : Subgroup (GL (Fin 2) k) where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change x.val 1 0 = 0 at hx
    change y.val 1 0 = 0 at hy
    change (x.val * y.val) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
  inv_mem' := by
    intro x hx
    change x.val 1 0 = 0 at hx
    change (x⁻¹).val 1 0 = 0
    have h : x.val.det ≠ 0 := (GeneralLinearGroup.det x).ne_zero
    simp [Matrix.det_fin_two,hx] at h
    have hh := congrArg (fun A => A 1 0) x.val_inv
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx, h.2] at hh
    simpa using hh

def triangle (a d : kˣ) (b : k) : GL (Fin 2) k :=
  GeneralLinearGroup.mkOfDetNeZero !![a.val, b; 0,d.val] (by simp)

theorem triangle_mem (a d : kˣ) (b : k) : triangle a d b ∈ borel k := rfl

theorem triangle_entry {g : GL (Fin 2) k} (h : g ∈ borel k) :
    g.val 0 0 ≠ 0 ∧ g.val 1 1 ≠ 0 := by
  have hd : g.val.det ≠ 0 := (GeneralLinearGroup.det g).ne_zero
  change g.val 1 0 = 0 at h
  simpa [Matrix.det_fin_two,h] using hd

def triangleEquiv (k : Type*) [Field k] : (kˣ × kˣ) × k ≃ borel k where
  toFun x := ⟨triangle x.1.1 x.1.2 x.2, triangle_mem ..⟩
  invFun g := ((Units.mk0 _ (triangle_entry g.property).1,
    Units.mk0 _ (triangle_entry g.property).2),g.val.val 0 1)
  left_inv x := by exact Prod.ext (Prod.ext (Units.ext rfl) (Units.ext rfl)) rfl
  right_inv g := by
    have h : g.val.val 1 0 = 0 := g.property
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact h.symm

theorem borel_order (k : Type*) [Field k] :
    Nat.card (borel k) = Nat.card k * (Nat.card k - 1) ^ 2 := by
  rw [← Nat.card_congr (triangleEquiv k), Nat.card_prod, Nat.card_prod, Nat.card_units, sq,
    mul_comm]

theorem borel_index [Finite k] : (borel k).index = Nat.card k + 1 := by
  rw [← mul_one (borel k).index]
  apply linear_index
  rw [borel_order, linear_order, mul_one]
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := k)).ne'
  rw [hq,Nat.succ_eq_add_one, Nat.add_sub_cancel, add_sq, one_pow, Nat.add_sub_cancel]
  ring

end SerreUniformitySiegelAndNonSplitCartan.Cartan
