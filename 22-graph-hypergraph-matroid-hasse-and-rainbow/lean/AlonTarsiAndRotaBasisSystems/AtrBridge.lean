import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.Perm.Cycle.Type

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The sign of a map, extended by zero on repeated indices. -/
noncomputable def eps (f : I → I) : ℤ :=
  ((1 : Matrix I I ℤ).submatrix f id).det

theorem eps_perm (σ : Equiv.Perm I) : eps σ = (Equiv.Perm.sign σ : ℤ) := by
  rw [eps, Matrix.det_permute, Matrix.det_one, mul_one, Int.cast_id]

theorem eps_zero {f : I → I} (h : ¬Function.Bijective f) : eps f = 0 := by
  rw [← Finite.injective_iff_bijective, Function.Injective] at h
  push Not at h
  obtain ⟨i, j, he, hn⟩ := h
  exact Matrix.det_zero_of_row_eq hn (by exact congrArg (fun x => (1 : Matrix I I ℤ) x) he)

/-- A Latin square is presented by its rows. Non-Latin tuples receive weight zero. -/
noncomputable def weight (σ : I → Equiv.Perm I) : ℤ :=
  (∏ j, (Equiv.Perm.sign (σ j) : ℤ)) * ∏ i, eps (fun j => σ j i)

noncomputable def imbalance (I : Type*) [DecidableEq I] [Fintype I] : ℤ :=
  ∑ σ : I → Equiv.Perm I, weight σ

variable {R : Type*} [CommRing R]

theorem row_minor (M : Matrix I I R) (f : I → I) :
    (M.submatrix f id).det = (eps f : R) * M.det := by
  by_cases h : Function.Bijective f
  · let e := Equiv.ofBijective f h
    change (M.submatrix e id).det = (eps e : R) * M.det
    rw [Matrix.det_permute, eps_perm]
  rw [eps_zero h, Int.cast_zero, zero_mul]
  rw [← Finite.injective_iff_bijective, Function.Injective] at h
  push Not at h
  obtain ⟨i, j, he, hn⟩ := h
  exact Matrix.det_zero_of_row_eq hn (by exact congrArg (fun x => M x) he)

/-- Column j reads the indicated vector in each input basis. -/
def output (B : I → Matrix I I R) (σ : I → Equiv.Perm I) (j : I) : Matrix I I R :=
  Matrix.of fun k i => B i k (σ i j)

noncomputable def alternating (B : I → Matrix I I R) : R :=
  ∑ σ : I → Equiv.Perm I, (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : R)) *
    ∏ j, (output B σ j).det

theorem expand_det (M : I → Matrix I I R) :
    ∏ j, (M j).det = ∑ ρ : I → Equiv.Perm I,
      (∏ j, ((Equiv.Perm.sign (ρ j) : ℤ) : R)) * ∏ j, ∏ i, M j (ρ j i) i := by
  simp_rw [Matrix.det_apply']
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]

/-- Double expansion of Onn's alternating sum, without division by any factorial. -/
theorem bridge (B : I → Matrix I I R) :
    alternating B = (imbalance I : R) * ∏ i, (B i).det := by
  unfold alternating
  have ho (σ : I → Equiv.Perm I) := expand_det (output B σ)
  simp_rw [ho, Finset.mul_sum]
  rw [Finset.sum_comm, imbalance, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have he := expand_det (fun i => (B i).submatrix (fun j => ρ j i) id)
  simp_rw [row_minor] at he
  rw [Finset.prod_mul_distrib] at he
  simp only [weight, Int.cast_mul, Int.cast_prod, mul_assoc]
  rw [he, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.inv (I → Equiv.Perm I)) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, Pi.inv_apply, Equiv.Perm.sign_inv, output, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
  rw [mul_left_comm, Finset.prod_comm (f := fun j i => B i (ρ j i) (σ i j))]
  congr 2
  exact Finset.prod_congr rfl fun i _ => Fintype.prod_equiv (σ i) _ _ (by simp)

/-- Disjointness refers to occurrences, including when two input bases overlap. -/
def Rota {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (B : I → Module.Basis I K V) : Prop :=
  ∃ σ : I → Equiv.Perm I, ∀ j, ∃ C : Module.Basis I K V, ∀ i, C i = B i (σ i j)

theorem huang_rota {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (h : (imbalance I : K) ≠ 0) (B : I → Module.Basis I K V) : Rota B := by
  classical
  cases isEmpty_or_nonempty I with
  | inl e => exact ⟨fun _ => 1, fun j => isEmptyElim j⟩
  | inr e =>
    let E := B (Classical.choice e)
    let M := fun i => E.toMatrix (B i)
    have hn : alternating M ≠ 0 := by
      rw [bridge]
      exact mul_ne_zero h (Finset.prod_ne_zero_iff.mpr fun i _ => (E.isUnit_det (B i)).ne_zero)
    obtain ⟨σ, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    refine ⟨σ, fun j => ?_⟩
    let v := fun i => B i (σ i j)
    have hv : E.det v ≠ 0 := (Finset.prod_ne_zero_iff.mp
      (right_ne_zero_of_mul hs)) j (Finset.mem_univ _)
    obtain ⟨hl, ht⟩ := (E.is_basis_iff_det (v := v)).mpr (isUnit_iff_ne_zero.mpr hv)
    exact ⟨Module.Basis.mk hl ht.ge, fun i => Module.Basis.mk_apply _ _ _⟩

theorem huang_rota_zero {K : Type*} [Field K] [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] (h : imbalance I ≠ 0)
    (B : I → Module.Basis I K V) : Rota B :=
  huang_rota (Int.cast_ne_zero.mpr h) B

end Atr
