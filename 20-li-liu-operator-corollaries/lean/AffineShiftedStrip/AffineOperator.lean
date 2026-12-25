import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace Affine
open scoped Classical
variable {R : Type*} [CommRing R]

def perm (p s : Rˣ) (t : R) : R ≃ R where
  toFun x := ↑p⁻¹ * (↑s * x + t)
  invFun y := ↑s⁻¹ * (↑p * y - t)
  left_inv x := by simp
  right_inv y := by simp

theorem perm_zero_unit (p s : Rˣ) (x : R) :
    IsUnit (perm p s 0 x) ↔ IsUnit x := by
  change IsUnit (↑p⁻¹ * (↑s * x + 0)) ↔ _
  simp [IsUnit.mul_iff]

def starUnit (x : R) : ℝ := if IsUnit x then 1 else 0

/-- Push a weighted degree layer to the unit residues. -/
def v {M : Type*} [Fintype M] (res : M → R) (Λ : M → ℝ) (x : R) : ℝ :=
  starUnit x * ∑ a, if res a = x then Λ a else 0

def Supported (w : R → ℝ) : Prop := ∀ x, w x * starUnit x = w x

theorem v_supported {M : Type*} [Fintype M] (res : M → R) (Λ : M → ℝ) :
    Supported (v res Λ) := by
  intro x
  by_cases h : IsUnit x <;> simp [v, starUnit,h]

variable [Fintype R]

def L (w : R → ℝ) : ℝ := ∑ x, w x

def phi (R : Type*) [CommRing R] [Fintype R] : ℝ := ∑ x : R, starUnit x

theorem phi_pos : 0 < phi R := by
  apply sum_pos' (fun i _ => by unfold starUnit; split <;> norm_num)
  exact ⟨1, mem_univ _, by simp [starUnit]⟩

theorem L_v {M : Type*} [Fintype M] (res : M → R) (Λ : M → ℝ) :
    L (v res Λ) = ∑ a, starUnit (res a) * Λ a := by
  simp only [L, v, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp

def f (w : R → ℝ) (x : R) := w x - L w / phi R * starUnit x

def count (w z : R → ℝ) (π : R ≃ R) := ∑ x, w x * z (π x)

def J (π : R ≃ R) := count starUnit starUnit π

def U (w z : R → ℝ) (π : R ≃ R) := count (f w) (f z) π

theorem centered (w : R → ℝ) : L (f w) = 0 := by
  unfold f L
  rw [sum_sub_distrib, ← mul_sum]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (phi_pos (R := R)).ne').symm

theorem push_weight {M : Type*} [Fintype M] (a : M → R) (u : M → ℝ) (g : R → ℝ) :
    (∑ x, v a u x * g x) = ∑ i, starUnit (a i) * u i * g (a i) := by
  simp only [v, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [sum_comm]
  simp

theorem double_count {M N : Type*} [Fintype M] [Fintype N]
    (a : M → R) (b : N → R) (u : M → ℝ) (z : N → ℝ) (π : R ≃ R) :
    count (v a u) (v b z) π =
    ∑ i, ∑ j, if b j = π (a i) then
      starUnit (a i) * u i * (starUnit (b j) * z j) else 0 := by
  unfold count
  rw [push_weight a u (fun x => v b z (π x))]
  refine sum_congr rfl fun i _ => ?_
  simp only [v, mul_sum, mul_ite, mul_zero]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : b j = π (a i) <;> simp [h]

theorem expand (w z : R → ℝ) (π : R ≃ R) :
    U w z π = count w z π - L z / phi R * count w starUnit π -
      L w / phi R * count starUnit z π + L w / phi R * (L z / phi R) * J π := by
  unfold U J count f
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

theorem zero_shift (p s : Rˣ) (w z : R → ℝ) (hw : Supported w) (hz : Supported z) :
    U w z (perm p s 0) = count w z (perm p s 0) - L w * L z / phi R := by
  have e : ∀ x, starUnit (perm p s 0 x) = starUnit x :=
    fun x => by by_cases h : IsUnit x <;> simp [starUnit, perm_zero_unit,h]
  unfold Supported at hw hz
  have h₁ : count w starUnit (perm p s 0) = L w := by simp only [count,e,hw,L]
  have h₂ : count starUnit z (perm p s 0) = L z := by
    refine (sum_congr rfl (fun x _ => ?_)).trans ((perm p s 0).sum_comp z)
    rw [mul_comm, ← e x, hz]
  have h₃ : J (perm p s 0) = phi R := by
    unfold J count phi
    apply sum_congr rfl
    intro x _
    rw [e]
    unfold starUnit
    split <;> norm_num
  rw [expand,h₁,h₂,h₃]
  have hp := phi_pos (R := R)
  field_simp
  ring

/-- The scale, equality slice, shifted main term and constant center are separate. -/
theorem zero_sum {ι : Type*} [Fintype ι] (p s : ι → Rˣ)
    (w z : R → ℝ) (hw : Supported w) (hz : Supported z)
    (u E M : ι → ℝ) (scale center : ℝ) (hu : ∑ i, u i = 0) :
    (∑ i, u i * (scale * (U w z (perm (p i) (s i) 0) - E i - M i + center))) =
    ∑ i, u i * (scale * (count w z (perm (p i) (s i) 0) - E i - M i)) := by
  have aux : (∑ i, u i * (scale * (center - L w * L z / phi R))) = 0 := by
    rw [← sum_mul,hu,zero_mul]
  rw [← sub_eq_zero, ← sum_sub_distrib, ← aux]
  apply sum_congr rfl
  intro i _
  rw [zero_shift _ _ _ _ hw hz]
  ring

end Affine

namespace CharacterExpansion

def weight (j : Fin 3) : ℝ := if j = 0 then 1 else -(1/2)

def phase (z : ℂ) (j : Fin 3) : ℂ :=
  if j = 0 then 1 else if j = 1 then z else star z

variable {k : ℕ}

def coeff (σ : Fin k → Fin 3) := ∏ i, weight (σ i)

theorem product_expansion (z : Fin k → ℂ) :
    (∏ i, (1 - (z i).re : ℂ)) =
      ∑ σ : Fin k → Fin 3, (coeff σ : ℂ) * ∏ i, phase (z i) (σ i) := by
  simp only [coeff, Complex.ofReal_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin 3)
    (fun i j => (weight j : ℂ) * phase (z i) j)]
  refine prod_congr rfl fun i _ => ?_
  simp [Fin.sum_univ_succ,weight,phase, Complex.ext_iff]
  ring

theorem total_variation (k : ℕ) :
    ∑ σ : Fin k → Fin 3, |coeff σ| = (2 : ℝ)^k := by
  simp only [coeff, Finset.abs_prod]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin 3)
    (fun _ j => |weight j|)]
  norm_num [Fin.sum_univ_succ,weight]

theorem total_zero (k : ℕ) (hk : k ≠ 0) :
    ∑ σ : Fin k → Fin 3, coeff σ = 0 := by
  unfold coeff
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin 3) (fun _ j => weight j)]
  norm_num [Fin.sum_univ_succ,weight,zero_pow hk]

theorem degree_budget (σ : Fin k → Fin 3) (g : Fin k → ℕ) (G : ℕ) (hg : ∀ i, g i ≤ G) :
    (∑ i, if σ i = 1 then g i else 0) + (∑ i, if σ i = 2 then g i else 0) ≤ k * G := by
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _ : Fin k, G := by
      apply sum_le_sum
      intro i _
      have h := hg i
      split_ifs <;> omega
    _ = k * G := by simp

end CharacterExpansion
end AffineShiftedStrip
