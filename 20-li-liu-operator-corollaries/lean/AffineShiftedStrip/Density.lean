import AffineShiftedStrip.Series

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AffineShiftedStrip
open Finset

namespace BinaryDensity
open PowerSeries Singular Filter Topology

def squarefreeSeries : ℝ⟦X⟧ := (1 - C 2 * X^2) * geom 2
def admissibleSeries : ℝ⟦X⟧ := squarefreeSeries * geom (-1)^2 * X^2
def allSeries : ℝ⟦X⟧ := geom 2 * X^2

theorem rational_form : admissibleSeries =
    (1 - C 2 * X^2) * (1 - C 2 * X)⁻¹ * (1+X)⁻¹ ^ 2 * X^2 := by
  simp [admissibleSeries,squarefreeSeries,geom_inv]

theorem all_density (k : ℕ) : coeff (k+2) allSeries / 2^(k+2) = 1/4 := by
  rw [allSeries,coeff_mul_X_pow,geom,coeff_mk,pow_add]
  field_simp
  norm_num

theorem squarefree_count (k : ℕ) :
    coeff (k+2) squarefreeSeries = 2^(k+1) := by
  unfold squarefreeSeries
  rw [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul,coeff_X_pow_mul,geom,coeff_mk,coeff_mk]
  ring

theorem repeated_count (k : ℕ) :
    coeff (k+2) (geom 2 - squarefreeSeries) = 2^(k+1) := by
  rw [map_sub,squarefree_count,geom,coeff_mk]
  ring

theorem fractions :
    C 9 * (squarefreeSeries * geom (-1)^2) =
      C 2 * geom 2 + C 10 * geom (-1) - C 3 * (geom (-1)^2) := by
  have g := geom_mul 2
  have h := geom_mul (-1)
  norm_num at h
  rw [map_ofNat] at g
  unfold squarefreeSeries
  simp only [map_ofNat]
  linear_combination (10 * geom (-1) - 3 * geom (-1)^2) * g +
    (2 * geom 2 * ((1+X) * geom (-1) + 1) + 10 * (1-2*X)*geom 2*geom (-1)) * h

theorem coeff_double (k : ℕ) :
    coeff k (geom (-1)^2) = ((k:ℝ)+1) * (-1)^k := by
  rw [sq,geom_weight]
  have h (i : ℕ) (hi : i ∈ range (k+1)) :
      coeff i (geom (-1)) * (-1)^(k-i) = (-1:ℝ)^k := by
    rw [geom,coeff_mk,← pow_add,Nat.add_sub_of_le (by simp at hi; omega)]
  rw [sum_congr rfl h]
  simp

theorem admissible_count (k : ℕ) :
    coeff (k+2) admissibleSeries =
      2^(k+1) / 9 + (7/9 - k/3) * (-1)^k := by
  rw [admissibleSeries,coeff_mul_X_pow]
  have he := congrArg (coeff k) fractions
  rw [map_sub,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_double] at he
  have hg (q : ℝ) : coeff k (geom q) = q^k := coeff_mk _ _
  rw [hg,hg] at he
  rw [pow_succ 2]
  linarith

def squarefreeRate (k : ℕ) :=
  coeff (k+2) admissibleSeries / coeff (k+2) squarefreeSeries
def repeatedRate (k : ℕ) :=
  coeff (k+2) (allSeries - admissibleSeries) / coeff (k+2) (geom 2 - squarefreeSeries)

theorem rate_exact (k : ℕ) : squarefreeRate k =
    1/9 + (7/18) * (-1/2)^k - (1/6) * (k * (-1/2)^k) := by
  rw [squarefreeRate,admissible_count,squarefree_count,div_pow,pow_succ]
  field_simp
  ring

theorem rate_complement (k : ℕ) : repeatedRate k = 1/2 - squarefreeRate k := by
  rw [repeatedRate,squarefreeRate,repeated_count,squarefree_count,map_sub,allSeries,
    coeff_mul_X_pow,geom,coeff_mk,sub_div,pow_succ]
  field_simp

theorem squarefree_limit : Tendsto squarefreeRate atTop (𝓝 (1/9)) := by
  have h : |(-1/2:ℝ)| < 1 := by norm_num
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).const_mul (7/18)
  have h₂ := (tendsto_self_mul_const_pow_of_abs_lt_one h).const_mul (1/6)
  simp only [funext rate_exact]
  simpa using ((tendsto_const_nhds (x := (1/9:ℝ))).add h₁).sub h₂

theorem repeated_limit : Tendsto repeatedRate atTop (𝓝 (7/18)) := by
  rw [funext rate_complement,show (7/18:ℝ) = 1/2 - 1/9 by norm_num]
  exact tendsto_const_nhds.sub squarefree_limit

theorem irreducible_excluded {h : Polynomial (ZMod 2)} (hi : Irreducible h)
    (hd : 2 ≤ h.natDegree) :
    ¬ (Polynomial.X ∣ h ∧ Polynomial.X+1 ∣ h) := by
  rintro ⟨hX,_⟩
  have hle := Polynomial.natDegree_le_of_dvd
    (Polynomial.irreducible_X.dvd_symm hi hX) Polynomial.X_ne_zero
  rw [Polynomial.natDegree_X] at hle
  omega

end BinaryDensity
end AffineShiftedStrip
