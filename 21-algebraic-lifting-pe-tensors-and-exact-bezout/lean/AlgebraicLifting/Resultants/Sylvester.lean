import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Homogeneous resultant on the projective line, allowing both degrees to drop. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open Polynomial

section Ring
variable {R : Type*} [CommRing R]

/-- Columns are ascending shifts of the second polynomial, then the first. -/
def sylvesterMatrix (d e : ℕ) (f g : R[X]) : Matrix (Fin (d + e)) (Fin (d + e)) R :=
  sylvester f g d e

def sylvesterRes (d e : ℕ) (f g : R[X]) : R := (sylvesterMatrix d e f g).det

variable {d e : ℕ} {f g : R[X]}

/-- Both declared degrees in the product may exceed the actual ones. -/
theorem sylvesterRes_mul_left {d₁ d₂ : ℕ} {f₁ f₂ : R[X]}
    (h₁ : f₁.natDegree ≤ d₁) (h₂ : f₂.natDegree ≤ d₂) (hg : g.natDegree ≤ e) :
    sylvesterRes (d₁+d₂) e (f₁*f₂) g =
      sylvesterRes d₁ e f₁ g * sylvesterRes d₂ e f₂ g := by
  obtain ⟨a,rfl⟩ := le_iff_exists_add.mp h₁
  obtain ⟨b,rfl⟩ := le_iff_exists_add.mp h₂
  change resultant _ _ _ _ = resultant _ _ _ _ * resultant _ _ _ _
  rw [add_add_add_comm, resultant_add_left_deg _ _ _ _ _ natDegree_mul_le,
    resultant_mul_left _ _ _ _ hg, resultant_add_left_deg f₁ g _ _ _ le_rfl,
    resultant_add_left_deg f₂ g _ _ _ le_rfl, mul_add, pow_add, pow_add]
  ring

theorem sylvesterRes_mul_right {e₁ e₂ : ℕ} {g₁ g₂ : R[X]}
    (hf : f.natDegree ≤ d) (h₁ : g₁.natDegree ≤ e₁) (h₂ : g₂.natDegree ≤ e₂) :
    sylvesterRes d (e₁+e₂) f (g₁*g₂) =
      sylvesterRes d e₁ f g₁ * sylvesterRes d e₂ f g₂ := by
  obtain ⟨a,rfl⟩ := le_iff_exists_add.mp h₁
  obtain ⟨b,rfl⟩ := le_iff_exists_add.mp h₂
  change resultant _ _ _ _ = resultant _ _ _ _ * resultant _ _ _ _
  rw [add_add_add_comm, resultant_add_right_deg _ _ _ _ _ natDegree_mul_le,
    resultant_mul_right _ _ _ _ hf, resultant_add_right_deg f g₁ _ _ _ le_rfl,
    resultant_add_right_deg f g₂ _ _ _ le_rfl, pow_add]
  ring

/-- A bounded Bézout identity. The empty determinant equals one and is excluded. -/
theorem sylvester_elimination (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e)
    (h : 0 < d + e) :
    ∃ u v : R[X], u.degree < ↑e ∧ v.degree < ↑d ∧
      u * f + v * g = C (sylvesterRes d e f g) := by
  obtain ⟨u,v,hu,hv,he⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg (by omega)
  exact ⟨u,v,hu,hv,by rw [mul_comm u,mul_comm v]; exact he⟩

theorem sylvester_at_infinity (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e)
    (h : 0 < d + e) (h₁ : f.coeff d = 0) (h₂ : g.coeff e = 0) :
    sylvesterRes d e f g = 0 := by
  change resultant f g d e = 0
  rcases hf.eq_or_lt with rfl | hf'
  · rw [coeff_natDegree, leadingCoeff_eq_zero] at h₁
    subst f
    simp only [natDegree_zero, zero_add] at h
    simp [h.ne']
  rcases hg.eq_or_lt with rfl | hg'
  · rw [coeff_natDegree, leadingCoeff_eq_zero] at h₂
    subst g
    simp only [natDegree_zero, add_zero] at h
    simp [h.ne']
  exact resultant_eq_zero_of_lt_lt f g d e hf' hg'

end Ring

variable {K : Type*} [Field K] {d e : ℕ} {f g : K[X]}

theorem sylvester_zero_iff_not_coprime (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e)
    (h : 0 < d + e) :
    sylvesterRes d e f g = 0 ↔ (f.coeff d = 0 ∧ g.coeff e = 0) ∨ ¬ IsCoprime f g := by
  constructor
  · intro hr
    by_cases hc : IsCoprime f g
    · have hn := resultant_ne_zero f g hc
      change resultant f g d e = 0 at hr
      left
      constructor
      · by_contra hnd
        obtain rfl := le_antisymm hf (le_natDegree_of_ne_zero hnd)
        obtain ⟨a,rfl⟩ := le_iff_exists_add.mp hg
        rw [resultant_add_right_deg _ _ _ _ _ le_rfl] at hr
        exact mul_ne_zero (pow_ne_zero _ hnd) hn hr
      · by_contra hne
        obtain rfl := le_antisymm hg (le_natDegree_of_ne_zero hne)
        obtain ⟨a,rfl⟩ := le_iff_exists_add.mp hf
        rw [resultant_add_left_deg _ _ _ _ _ le_rfl] at hr
        exact mul_ne_zero (mul_ne_zero (by simp) (pow_ne_zero _ hne)) hn hr
    exact .inr hc
  · rintro (⟨h₁,h₂⟩|hc)
    · exact sylvester_at_infinity hf hg h h₁ h₂
    by_contra hn
    obtain ⟨u,v,_,_,he⟩ := sylvester_elimination hf hg h
    apply hc
    refine ⟨C (sylvesterRes d e f g)⁻¹ * u, C (sylvesterRes d e f g)⁻¹ * v, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, he, ← map_mul, inv_mul_cancel₀ hn, map_one]

variable [IsAlgClosed K]

theorem sylvester_zero_iff (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e)
    (h : 0 < d + e) :
    sylvesterRes d e f g = 0 ↔ (f.coeff d = 0 ∧ g.coeff e = 0) ∨
      ∃ x : K, eval x f = 0 ∧ eval x g = 0 := by
  rw [sylvester_zero_iff_not_coprime hf hg h,
    isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K, not_forall]
  simp only [coe_aeval_eq_eval, not_or, not_not]

/-- Root product with the extra factors from all roots at infinity. -/
theorem sylvester_root_product (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ e) :
    sylvesterRes d e f g =
      (-1) ^ (e * (d - f.natDegree)) * (g.coeff e) ^ (d - f.natDegree) *
        (f.leadingCoeff ^ e * (f.roots.map g.eval).prod) := by
  change resultant f g d e = _
  obtain ⟨a,rfl⟩ := le_iff_exists_add.mp hf
  rw [resultant_add_left_deg _ _ _ _ _ le_rfl, Nat.add_sub_cancel_left,
    resultant_eq_prod_eval _ _ _ hg (IsAlgClosed.splits f)]

end AlgebraicLifting.Resultants
