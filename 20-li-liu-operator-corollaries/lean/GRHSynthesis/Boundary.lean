module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.Boundary
noncomputable section
open Complex Filter HurwitzZeta
open scoped Topology

/-- Subtract a one-step translate before taking either boundary limit. -/
def diff (z : ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  z^(n+2) * ((((n:ℝ)+1)^(-x) - ((n:ℝ)+2)^(-x) : ℝ) : ℂ)

theorem diff_bound {z : ℂ} {x : ℝ} (hz : ‖z‖ ≤ 1) (hx : 1 ≤ x) (hx' : x ≤ 2) (n : ℕ) :
    ‖diff z x n‖ ≤ 2 * (1 / (↑(n+1:ℕ):ℝ)^2) := by
  let a := (n:ℝ)+1
  have ha : 1 ≤ a := by unfold a; simp
  have hp : 0 < a := by linarith
  have hp' : 0 < a+1 := by linarith
  have hr : 0 < a/(a+1) := by positivity
  have hr1 : a/(a+1) ≤ 1 := (div_le_one hp').mpr (by linarith)
  have h1 := Real.rpow_le_rpow_of_exponent_ge hr hr1 hx'
  rw [Real.rpow_two] at h1
  have h2 := Real.rpow_le_rpow_of_exponent_le ha (neg_le_neg hx)
  rw [Real.rpow_neg_one] at h2
  have h3 : (a+1)^(-x) ≤ a^(-x) :=
    Real.rpow_le_rpow_of_nonpos hp (by linarith) (by linarith)
  unfold diff
  rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,
    show (n:ℝ)+2 = a+1 by unfold a; ring,abs_of_nonneg (sub_nonneg.mpr h3)]
  refine (mul_le_of_le_one_left (sub_nonneg.mpr h3) (pow_le_one₀ (norm_nonneg z) hz)).trans ?_
  change a^(-x) - (a+1)^(-x) ≤ 2 * (1 / a^2)
  have he : (a+1)^(-x) = a^(-x)*(a/(a+1))^x := by
    rw [Real.div_rpow hp.le hp'.le,Real.rpow_neg hp.le,Real.rpow_neg hp'.le]
    field_simp
  rw [he,← mul_one_sub]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left h1 _) (by positivity : 0 ≤ a^(-x))).trans ?_
  refine (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr (pow_le_one₀ hr.le hr1))).trans ?_
  field_simp
  linarith

theorem boundary {α : Type*} {l : Filter α} {z : ℂ} {Z : α → ℂ} {X : α → ℝ}
    (hz : Tendsto Z l (𝓝 z)) (hx : Tendsto X l (𝓝 1))
    (hb : ∀ᶠ u in l, ‖Z u‖ ≤ 1 ∧ 1 ≤ X u ∧ X u ≤ 2) :
    Tendsto (fun u => ∑' n, diff (Z u) (X u) n) l (𝓝 (∑' n, diff z 1 n)) := by
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine tendsto_tsum_of_dominated_convergence (hs.mul_left 2) (fun n => ?_) ?_
  · unfold diff
    apply (hz.pow _).mul
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_const_nhds.rpow hx.neg (.inl (by positivity))).sub
        (tendsto_const_nhds.rpow hx.neg (.inl (by positivity)))))
  · filter_upwards [hb] with u hu n
    exact diff_bound hu.1 hu.2.1 hu.2.2 n

theorem transfer {z w : ℂ} {x : ℝ}
    (h : HasSum (fun n : ℕ => z^(n+1) / ((↑(n+1:ℕ):ℂ)^(x:ℂ))) w) :
    ∑' n, diff z x n = (z-1)*w+z := by
  have h' := (hasSum_nat_add_iff (f := fun n : ℕ => z^(n+1) / ((↑(n+1:ℕ):ℂ)^(x:ℂ)))
    (g := w-z) 1).mpr (by simpa using h)
  refine Eq.trans (HasSum.tsum_eq (a := z*w-(w-z)) ?_) (by ring)
  refine ((h.mul_left z).sub h').congr_fun fun n => ?_
  simp only [diff,Complex.ofReal_sub,Complex.ofReal_cpow (by positivity : (0:ℝ) ≤ n+1),
    Complex.ofReal_cpow (by positivity : (0:ℝ) ≤ n+2),Complex.ofReal_neg,Complex.cpow_neg,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_ofNat,
    Nat.cast_add,Nat.cast_one, div_eq_mul_inv, pow_succ]
  rw [show (n:ℂ)+1+1=n+2 by ring]
  ring

end
end GRHSynthesis.Boundary
