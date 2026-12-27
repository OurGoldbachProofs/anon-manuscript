module

public import FunctionFieldBSDBrauerSiegel.BrumerWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

open Finset

theorem degreeFormula {g b t f d : ℤ}
    (euler : 2*t - d + 2*t = 2*g*(2-2*b) - f) :
    d = f + 4*g*(b-1) + 4*t := by linarith

theorem eulerExponent {deg g b chi : ℤ}
    (rr : chi = -deg + g*(1-b)) : -chi = deg + g*(b-1) := by linarith

theorem oggBudget {ι : Type*} (bad : Finset ι) (vD f components deg : ι → ℕ)
    (ogg : ∀ i ∈ bad, f i + components i = vD i + 1)
    (nonempty : ∀ i ∈ bad, 0 < components i) :
    (∑ i ∈ bad, deg i * f i) ≤ ∑ i ∈ bad, deg i * vD i := by
  apply sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (by have := ogg i hi; have := nonempty i hi; omega)

/-- Loss in substituting the inverse series into a truncated power series. -/
theorem jetLoss {j r a : ℕ} (hr : 1 ≤ r) (hj : r ≤ j) :
    (2*j-r)*a ≤ (2*j-1)*a := Nat.mul_le_mul_right _ (by omega)

theorem jetThreshold {M a e : ℕ} (j : ℕ) (hm : j ≤ M)
    (he : (2*M-1)*a < e) : (2*j-1)*a < e := by
  apply lt_of_le_of_lt _ he
  exact Nat.mul_le_mul_right _ (by omega)

/-- The local breaks, the support and the differential loss are separate inputs. -/
theorem swanAccounting {ι : Type*} (bad : Finset ι) (deg f loss : ι → ℝ)
    {g J H : ℝ} (hg : 0 ≤ g) (hj : 0 ≤ J)
    (hdeg : ∀ i ∈ bad, 0 ≤ deg i)
    (hlocal : ∀ i ∈ bad, f i ≤ 2*g*(1+J*loss i))
    (hglobal : (∑ i ∈ bad, deg i*loss i) ≤ H) :
    ∑ i ∈ bad, deg i*f i ≤ 2*g*((∑ i ∈ bad, deg i)+J*H) := by
  calc
    _ ≤ ∑ i ∈ bad, deg i*(2*g*(1+J*loss i)) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlocal i hi) (hdeg i hi)
    _ = 2*g*((∑ i ∈ bad, deg i)+J*(∑ i ∈ bad, deg i*loss i)) := by
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ ≤ _ := by gcongr

theorem weightedLocalTrace {u v N g b x : ℝ} (hx : 0 < x)
    (hg : 0 ≤ g) (hn : N ≤ x^2 + 1 + 2*b*x)
    (hv : |v| ≤ 2*g*x*N) (hu : u = v / x^2) :
    |u| ≤ 2*g*(x+2*b+x⁻¹) := by
  rw [hu, abs_div, abs_of_pos (by positivity : 0 < x^2)]
  calc
    _ ≤ 2*g*x*(x^2 + 1 + 2*b*x)/x^2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact hv.trans (mul_le_mul_of_nonneg_left hn (by positivity))
    _ = _ := by field_simp; ring

#print axioms degreeFormula
#print axioms eulerExponent
#print axioms oggBudget
#print axioms jetLoss
#print axioms jetThreshold
#print axioms swanAccounting
#print axioms weightedLocalTrace

end FunctionFieldBSDBrauerSiegel
