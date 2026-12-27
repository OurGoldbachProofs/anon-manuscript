import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey

namespace Unitriangular

open Matrix
variable (R : Type*) [CommRing R] (n : ℕ)

/-- The index parameter is two less than the matrix size. -/
abbrev Idx := Fin (n + 2)

abbrev last : Idx n := Fin.last (n + 1)

theorem last_pos : 0 < last n := by
  change 0 < n + 1
  omega

/-- Upper unipotent matrices over a commutative ring. -/
def upper : Submonoid (Matrix (Idx n) (Idx n) R) where
  carrier := {A | A.IsUpperTriangular ∧ ∀ i, A i i = 1}
  one_mem' := ⟨blockTriangular_one, fun i => Matrix.one_apply_eq i⟩
  mul_mem' := by
    intro A B a b
    refine ⟨a.1.mul b.1, fun i => ?_⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [a.2, b.2, one_mul]
    · intro j _ h
      rcases h.lt_or_gt with h|h
      · rw [a.1 h, zero_mul]
      · rw [b.1 h, mul_zero]
    · simp

abbrev U := ↥(upper R n)

variable {R n}

theorem unit (x : U R n) : IsUnit x.val := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular x.property.1]
  simp [x.property.2]

/-- The inverse of a finite-order triangular matrix belongs to the same submonoid. -/
noncomputable instance groupU [Finite R] : Group (U R n) :=
  letI : LeftCancelMonoid (U R n) :=
    { (inferInstance : Monoid (U R n)) with
      mul_left_cancel := fun x _ _ h =>
        Subtype.ext ((unit x).mul_left_cancel (congrArg Subtype.val h)) }
  LeftCancelMonoid.groupOfFinite

theorem diagonal (x : U R n) (i : Idx n) : x.val i i = 1 := x.property.2 i

theorem lower (x : U R n) {i j : Idx n} (h : j < i) : x.val i j = 0 := x.property.1 h

theorem mul_matrix (x y : U R n) : (x * y).val = x.val * y.val := rfl

def elementary {i j : Idx n} (h : i < j) (t : R) : U R n :=
  ⟨1 + single i j t, blockTriangular_one.add (blockTriangular_single h.le t), by
    intro k
    simp only [Matrix.add_apply, Matrix.one_apply_eq, single_apply]
    simp [show ¬(i = k ∧ j = k) from fun e => h.ne (e.1.trans e.2.symm)]⟩

def z (t : R) : U R n := elementary (last_pos n) t

theorem z_val (t : R) : (z (n := n) t).val = 1 + single 0 (last n) t := rfl

theorem z_left (t : R) (x : U R n) :
    (z t * x).val = x.val + single 0 (last n) t := by
  rw [mul_matrix, z_val, add_mul, one_mul]
  congr 1
  ext i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = last n
    · subst j
      simp [diagonal]
    · have lt : j < last n := lt_of_le_of_ne (Fin.le_last j) hj
      simp [lower x lt, Ne.symm hj]
  · simp [hi, Ne.symm hi]

theorem z_right (x : U R n) (t : R) :
    (x * z t).val = x.val + single 0 (last n) t := by
  rw [mul_matrix, z_val, mul_add, mul_one]
  congr 1
  ext i j
  by_cases hj : j = last n
  · subst j
    by_cases hi : i = 0
    · subst i
      simp [diagonal]
    · have lt : 0 < i := Fin.pos_of_ne_zero hi
      simp [lower x lt, Ne.symm hi]
  · simp [hj, Ne.symm hj]

def corner (x : U R n) : R := x.val 0 (last n)

theorem corner_z_left (t : R) (x : U R n) : corner (z t * x) = corner x + t := by
  unfold corner
  rw [z_left]
  simp

theorem corner_z (t : R) : corner (z (n := n) t) = t := by
  simp [corner, z_val, (last_pos n).ne]

theorem z_add (s t : R) : z (n := n) (s + t) = z s * z t := by
  apply Subtype.ext
  rw [z_left, z_val, z_val, single_add, add_assoc, add_comm (single _ _ t)]

theorem z_zero : z (n := n) (0 : R) = 1 := by
  apply Subtype.ext
  rw [z_val, Matrix.single_zero, add_zero]
  rfl

def inclusion : Multiplicative R →* U R n where
  toFun t := z t.toAdd
  map_one' := z_zero
  map_mul' a b := z_add a.toAdd b.toAdd

theorem inclusion_injective :
    Function.Injective (inclusion (R := R) (n := n)) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  exact (corner_z (n := n) a.toAdd).symm.trans ((congrArg corner h).trans (corner_z b.toAdd))

variable [Finite R]

theorem centre_iff (x : U R n) : x ∈ Subgroup.center (U R n) ↔ ∃ t, x = z t := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have comm {i j : Idx n} (ij : i < j) :
        single i j 1 * x.val = x.val * single i j 1 := by
      have hh := congrArg Subtype.val (h (elementary ij 1))
      change (1 + single i j 1) * x.val = x.val * (1 + single i j 1) at hh
      rwa [add_mul, mul_add, one_mul, mul_one, add_right_inj] at hh
    refine ⟨corner x, Subtype.ext ?_⟩
    rw [z_val]
    ext i j
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = last n
      · subst j
        simp [corner, (last_pos n).ne]
      · by_cases h0 : j = 0
        · subst j
          simp [diagonal, (last_pos n).ne']
        · have jj : j < last n := lt_of_le_of_ne (Fin.le_last j) hj
          have e := congrArg (fun M => M 0 (last n)) (comm jj)
          simp [Ne.symm h0] at e
          symm at e
          simp [e, Ne.symm h0, Ne.symm hj]
    · by_cases hij : i = j
      · subst j
        simp [diagonal, Ne.symm hi]
      · have e := congrArg (fun M => M 0 j) (comm (Fin.pos_of_ne_zero hi))
        simp [Ne.symm hij] at e
        simp [e, Ne.symm hi, hij]
  · rintro ⟨t, rfl⟩ g
    exact Subtype.ext ((z_right g t).trans (z_left t g).symm)

abbrev Bar (R : Type*) [CommRing R] [Finite R] (n : ℕ) :=
  U R n ⧸ Subgroup.center (U R n)

noncomputable def proj : U R n →* Bar R n := QuotientGroup.mk' _

theorem proj_onto : Function.Surjective (proj (R := R) (n := n)) :=
  QuotientGroup.mk'_surjective _

theorem exact_centre :
    (proj (R := R) (n := n)).ker = inclusion.range := by
  rw [proj, QuotientGroup.ker_mk']
  ext x
  rw [centre_iff]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨Multiplicative.ofAdd t, rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t.toAdd,rfl⟩

end Unitriangular
end GaloisEmbeddingAndMassey
