import ListEdgeColoringPfaffianAndBurnsideSystems.LecTwinRelabel
import ListEdgeColoringPfaffianAndBurnsideSystems.LecCompleteNormalize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Layers

variable {d p : ℕ}

/-- Put the dummy at position i, shifting the original i-th port to none. -/
def fill (c : Complete.Coloring d) (i : Vertex d) : Equiv.Perm (Vertex d) :=
  (Sign.localPerm c.property i).optionCongr * Equiv.swap i none

theorem fill_diag (c : Complete.Coloring d) (i : Vertex d) : fill c i i = none := by
  rw [fill, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  rfl

theorem fill_some (c : Complete.Coloring d) {i j : Fin d} (h : i ≠ j) :
    fill c (some i) (some j) = some (c.val (Complete.edge i j)) := by
  rw [fill, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (by simpa using Ne.symm h) (by simp)]
  rfl

theorem fill_at_star (c : Complete.Coloring d) (i : Fin d) :
    fill c none (some i) = some (c.val (Complete.edge i i)) := by
  rw [fill, Equiv.Perm.mul_apply, Equiv.swap_self, Equiv.refl_apply]
  rfl

theorem fill_to_star (c : Complete.Coloring d) (i : Fin d) :
    fill c (some i) none = some (c.val (Complete.edge i i)) := by
  rw [fill, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  rfl

theorem fill_symm (c : Complete.Coloring d) (i j : Vertex d) : fill c i j = fill c j i := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => rw [fill_at_star, fill_to_star]
  | some i =>
    cases j with
    | none => rw [fill_at_star, fill_to_star]
    | some j =>
      by_cases h : i = j
      · rw [h]
      rw [fill_some c h, fill_some c (Ne.symm h), Complete.edge_swap]

def fillSquare (c : Complete.Coloring d) : Square d :=
  ⟨fill c, fill_diag c, fill_symm c⟩

theorem option_sign {T : Type} [DecidableEq T] [Fintype T] (e : Equiv.Perm T) :
    Equiv.Perm.sign e.optionCongr = Equiv.Perm.sign e := by
  induction e using Equiv.Perm.swap_induction_on with
  | one =>
    have h : (1 : Equiv.Perm T).optionCongr = Equiv.refl (Option T) := by
      apply Equiv.ext
      rintro (_ | i) <;> rfl
    rw [h, Equiv.Perm.sign_refl, Equiv.Perm.sign_one]
  | swap_mul f x y h ih =>
    change Equiv.Perm.sign (f.trans (Equiv.swap x y)).optionCongr = _
    rw [Equiv.optionCongr_trans, Equiv.optionCongr_swap, Equiv.Perm.sign_trans,
      Equiv.Perm.sign_swap (by simpa using h), Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h, ih]

theorem fill_sign (c : Complete.Coloring d) (i : Vertex d) :
    Equiv.Perm.sign (fill c i) =
      Equiv.Perm.sign (Sign.localPerm c.property i) * Equiv.Perm.sign (Equiv.swap i none) := by
  rw [fill, Equiv.Perm.sign_mul, option_sign]

theorem slot_parity (d : ℕ) :
    (∏ i : Vertex d, Equiv.Perm.sign (Equiv.swap i none)) = (-1 : ℤˣ) ^ d := by
  rw [Fintype.prod_option]
  have hs (i : Fin d) : Equiv.Perm.sign (Equiv.swap (some i) none) = -1 :=
    Equiv.Perm.sign_swap (by simp)
  simp_rw [hs]
  simp

theorem square_weight (c : Complete.Coloring d) :
    squareWeight (fillSquare c) = (Sign.vertexSign c.property : ℤ) * (-1) ^ d := by
  change (∏ i, (Equiv.Perm.sign (fill c i) : ℤ)) = _
  simp_rw [fill_sign]
  change (∏ i, (Units.coeHom ℤ) (Equiv.Perm.sign (Sign.localPerm c.property i) *
    Equiv.Perm.sign (Equiv.swap i none))) = _
  rw [← map_prod, Finset.prod_mul_distrib, slot_parity, map_mul, map_pow]
  rfl

end Lec.Layers
