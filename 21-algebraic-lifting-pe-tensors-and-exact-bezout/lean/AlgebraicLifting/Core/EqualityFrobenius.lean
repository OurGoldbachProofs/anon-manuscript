import Mathlib

/-! The affine Frobenius equation used in the torus equality family. -/

noncomputable section
namespace AlgebraicLifting.Core.Equality
open Matrix

variable (F : Type) [Field F] {K : Type} [Field K] [Algebra F K]

open Polynomial in
theorem fixed_iff [Fintype F] (x : K) :
    x ^ Fintype.card F = x ↔ ∃ a : F, algebraMap F K a = x := by
  have h : (X ^ Fintype.card F - X : F[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, Finset.card_val,
      Finset.card_univ, natDegree_X_pow_sub_X Fintype.one_lt_card]
  have he := h.roots_map (algebraMap F K)
  rw [FiniteField.roots_X_pow_card_sub_X, Polynomial.map_sub, Polynomial.map_pow, map_X] at he
  rw [← sub_eq_zero, ← show (X ^ Fintype.card F - X : K[X]).eval x =
    x ^ Fintype.card F - x by simp, ← IsRoot.def, ← mem_roots (X_pow_sub_X_ne_zero
    (Fintype.one_lt_card (α := F))), he]
  simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable [Fintype F]

def frob : K →+* K := (FiniteField.frobeniusAlgHom F K).toRingHom

def R (B : Matrix ι ι K) := B * (B.map (frob F))⁻¹

def c (B : Matrix ι ι K) (r : ι → K) := r - (R F B).mulVec (frob F ∘ r)

def normalized (B : Matrix ι ι K) (r y : ι → K) :=
  y - (R F B).mulVec (frob F ∘ y) - c F B r = 0

end

def affine (B : Matrix ι ι K) (r : ι → K) (u : ι → F) :=
  r + B.mulVec (algebraMap F K ∘ u)

theorem affine_injective (B : Matrix ι ι K) (r : ι → K) (hB : IsUnit B.det) :
    Function.Injective (affine F B r) := by
  intro u v e
  have hi := mulVec_injective_iff_isUnit.mpr ((B.isUnit_iff_isUnit_det).mpr hB)
  have he := hi (add_left_cancel e)
  exact funext fun i => (algebraMap F K).injective (congrFun he i)

variable [Fintype F]

theorem normalize_iff (B : Matrix ι ι K) (r y : ι → K) (hB : IsUnit B.det) :
    normalized F B r y ↔ ∃ u, y = affine F B r u := by
  have hu := (B.isUnit_iff_isUnit_det).mpr hB
  have hi := mulVec_injective_iff_isUnit.mpr hu
  obtain ⟨z,hz⟩ := (mulVec_surjective_iff_isUnit.mpr hu) (y - r)
  have hf : IsUnit (B.map (frob F)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hB.map _
  have he : frob F ∘ y - frob F ∘ r = (B.map (frob F)).mulVec (frob F ∘ z) := by
    funext i
    rw [← RingHom.map_mulVec, hz, Pi.sub_apply, Pi.sub_apply, map_sub]
    rfl
  have rearrange (a b c d : ι → K) : a - b = c - d ↔ a - c = b - d := by
    rw [sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add, add_comm b c]
  have h : normalized F B r y ↔ z = frob F ∘ z := by
    rw [normalized, c, sub_eq_zero, rearrange, ← mulVec_sub, he, R,
      mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hf, Matrix.mul_one, ← hz,
      hi.eq_iff]
  rw [h]
  constructor
  · intro hfix
    have hex (i : ι) : ∃ a : F, algebraMap F K a = z i :=
      (fixed_iff F _).mp (congrFun hfix.symm i)
    choose u hu using hex
    have hv : algebraMap F K ∘ u = z := funext hu
    exact ⟨u, by rw [affine, hv, hz, add_comm, sub_add_cancel]⟩
  rintro ⟨u,hu⟩
  rw [hu, affine, add_sub_cancel_left] at hz
  rw [hi hz]
  funext i
  exact (fixed_iff F _).mpr ⟨u i, rfl⟩ |>.symm

/-- Scale a normalized system by an arbitrary diagonal representative
and collect the constant and Frobenius coefficients separately. -/
def residual (B : Matrix ι ι K) (r : ι → K) (D x : ι → Kˣ) (i : ι) :=
  (x i : K) - ∑ j, ((D i : K) * R F B i j / (D j : K) ^ Fintype.card F) *
    (x j : K) ^ Fintype.card F - (D i : K) * c F B r i

theorem residual_iff (B : Matrix ι ι K) (r : ι → K) (D x : ι → Kˣ) :
    (∀ i, residual F B r D x i = 0) ↔
      normalized F B r (fun i => (x i : K) / (D i : K)) := by
  let y : ι → K := fun i => (x i : K) / (D i : K)
  have he (i : ι) : residual F B r D x i =
      (D i : K) * ((y - (R F B).mulVec (frob F ∘ y) - c F B r) i) := by
    simp only [residual, Pi.sub_apply, mul_sub, y, mul_div_cancel₀ _ (D i).ne_zero,
      Matrix.mulVec, dotProduct, Finset.mul_sum, Function.comp_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (D i : K) * (R F B i j * ((x j : K) / (D j : K)) ^ Fintype.card F)
    rw [div_pow]
    ring
  simp only [he, mul_eq_zero, Units.ne_zero, false_or, normalized, funext_iff, Pi.zero_apply, y]

end AlgebraicLifting.Core.Equality
