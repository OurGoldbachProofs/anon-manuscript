import AlgebraicLifting.OddTensor.GroupAlgebraAction
import AlgebraicLifting.OddTensor.Bridge

/-! # Determinant and rank of regular blocks over a finite p-group

The proof works for noncommutative groups. It counts surviving Leibniz
terms rather than constructing a composition series.
-/

noncomputable section
namespace AlgebraicLifting.OddTensor.GroupAlgebra

open Matrix Finset Equiv

variable {p : ℕ} [Fact p.Prime] {P I J : Type} [Group P]

/-- The augmentation character sends each group element to one. -/
def augmentation : MonoidAlgebra (ZMod p) P →ₐ[ZMod p] ZMod p :=
  MonoidAlgebra.lift _ _ _ 1

/-- Left multiplication in the group basis, block by block. -/
def regular (A : Matrix I J (MonoidAlgebra (ZMod p) P)) :
    Matrix (I × P) (J × P) (ZMod p) :=
  Matrix.of fun i j => (A i.1 j.1 * MonoidAlgebra.single j.2 1).coeff i.2

theorem regular_apply (A : Matrix I J (MonoidAlgebra (ZMod p) P)) (i : I × P) (j : J × P) :
    regular A i j = (A i.1 j.1).coeff (i.2 * j.2⁻¹) := by
  rw [regular, Matrix.of_apply, MonoidAlgebra.coeff_mul_single_apply, mul_one]

variable [Fintype P]

theorem augmentation_apply (x : MonoidAlgebra (ZMod p) P) :
    augmentation x = ∑ g, x.coeff g := by
  rw [augmentation, MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

variable [Fintype I] [DecidableEq I] [DecidableEq P]

def term (A : Matrix I I (MonoidAlgebra (ZMod p) P)) (σ : Perm (I × P)) : ZMod p :=
  (Perm.sign σ : ℤ) * ∏ i, regular A (σ i) i

theorem term_invariant (A : Matrix I I (MonoidAlgebra (ZMod p) P))
    (g : P) (σ : Perm (I × P)) : term A (conjugate g σ) = term A σ := by
  have hs : Perm.sign (conjugate g σ) = Perm.sign σ := by
    rw [conjugate, map_mul, map_mul, map_inv, mul_comm _ (Perm.sign σ), mul_assoc,
      inv_mul_cancel, mul_one]
  unfold term
  rw [hs, ← Equiv.prod_comp (translation g) (fun i => regular A (σ i) i)]
  congr 1
  refine prod_congr rfl ?_
  rintro ⟨i, x⟩ _
  rw [conjugate_apply, regular_apply, regular_apply]
  change (A (σ (i, x * g)).1 i).coeff ((σ (i, x * g)).2 * g⁻¹ * x⁻¹) =
    (A (σ (i, x * g)).1 i).coeff ((σ (i, x * g)).2 * (x * g)⁻¹)
  rw [_root_.mul_inv_rev, mul_assoc]

theorem surviving_term (hP : IsPGroup p P) (A : Matrix I I (MonoidAlgebra (ZMod p) P))
    (u : Perm I × (I → P)) :
    term A (wreath u) = (Perm.sign u.1 : ℤ) * ∏ i, (A (u.1 i) i).coeff (u.2 i) := by
  rw [term, sign_wreath hP, Fintype.prod_prod_type]
  simp [wreath_apply, regular_apply, prime_power_identity hP]

theorem regular_det (hP : IsPGroup p P) (A : Matrix I I (MonoidAlgebra (ZMod p) P)) :
    (regular A).det = (A.map augmentation).det ^ Fintype.card P := by
  let _ := conjugation P I
  rw [prime_power_identity hP, det_apply', det_apply']
  change ∑ σ, term A σ = _
  rw [orbit_sum hP (term A) (term_invariant A) wreath wreath_injective wreath_range,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  simp only [surviving_term hP, Matrix.map_apply, augmentation_apply]
  rw [Fintype.prod_sum, Finset.mul_sum]

theorem regular_rank [Fintype J] (hP : IsPGroup p P)
    (A : Matrix I J (MonoidAlgebra (ZMod p) P)) :
    Fintype.card P * (A.map augmentation).rank ≤ (regular A).rank := by
  obtain ⟨s, c, hs, hdet, _⟩ := chooseMinor (A.map augmentation)
  let B := A.submatrix (Subtype.val : ↥s → I) c
  have hn : (B.map augmentation).det ≠ 0 := by
    rw [← det_transpose]
    exact hdet
  have hu : IsUnit (regular B) := by
    rw [isUnit_iff_isUnit_det, regular_det hP, isUnit_iff_ne_zero]
    exact pow_ne_zero _ hn
  have h := (regular A).rank_submatrix_le
    (fun t : ↥s × P => (t.1.val, t.2)) (fun t : ↥s × P => (c t.1, t.2))
  change (regular B).rank ≤ _ at h
  rw [rank_of_isUnit _ hu, Fintype.card_prod, Fintype.card_coe, hs, mul_comm] at h
  exact h

end AlgebraicLifting.OddTensor.GroupAlgebra
