import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

open Matrix
variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]

def perturb (A : Matrix n n R) (u v : n → R) (t : R) :=
  Matrix.of fun i j => A i j + (t * u i) * v j

/-- Restore a replaced row. All the other perturbations can now be removed. -/
theorem restored (A : Matrix n n R) (u v : n → R) (t : R) (i : n) :
    ((perturb A u v t).updateRow i v).det = (A.updateRow i v).det := by
  apply det_eq_of_forall_row_eq_smul_add_const
    (fun j => if j = i then 0 else t * u j) i (ite_eq_left rfl)
  intro j k
  by_cases h : j = i
  · simp [h]
  · simp [h, perturb, updateRow_apply]

theorem affine_outer_aux (s : Finset n) (A : Matrix n n R) (u v : n → R)
    (hu : ∀ i ∉ s, u i = 0) :
    ∃ b : R, ∀ t : R, (perturb A u v t).det = A.det + t * b := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    refine ⟨0, fun t => ?_⟩
    have e : perturb A u v t = A := by
      ext i j
      simp [perturb, hu i (by simp)]
    simp [e]
  | @insert i s hi ih =>
    let w := Function.update u i 0
    obtain ⟨b,hb⟩ := ih w (by
      intro j hj
      by_cases h : j = i
      · simp [w,h]
      · simp [w,h,hu j (by simp [h,hj])])
    refine ⟨b + u i * (A.updateRow i v).det, fun t => ?_⟩
    let B := perturb A w v t
    have e : perturb A u v t = B.updateRow i (B i + (t * u i) • v) := by
      ext j k
      by_cases h : j = i
      · simp [h,B,perturb,w]
      · simp [h,B,perturb,w,updateRow_apply]
    rw [e, det_updateRow_add, updateRow_eq_self, det_updateRow_smul,
      show B.det = _ from hb t, show (B.updateRow i v).det = _ from restored A w v t i,
      mul_add, ← mul_assoc, add_assoc]

theorem affine_outer (A : Matrix n n R) (u v : n → R) :
    ∃ b : R, ∀ t : R, (perturb A u v t).det = A.det + t * b :=
  affine_outer_aux Finset.univ A u v (by simp)

theorem affine_minor {m l : Type} (A : Matrix m l R) (u : m → R) (v : l → R)
    (I : n → m) (J : n → l) :
    ∃ b : R, ∀ t : R,
      (Matrix.of fun i j => A (I i) (J j) + (t * u (I i)) * v (J j)).det =
      (A.submatrix I J).det + t * b :=
  affine_outer (A.submatrix I J) (u ∘ I) (v ∘ J)

end HigherOrderTwists
