module

public import SingmasterPascalAndErdosMoserSystems.SpmEnvelope
public import SingmasterPascalAndErdosMoserSystems.SpmInterlace
public import SingmasterPascalAndErdosMoserSystems.SpmCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- After completing the square, the double cover has the equation
l! (2x-1)^2 = 8 (y)_l + l!. -/
noncomputable def branchPoly (l : ℕ) : Polynomial ℂ :=
  Polynomial.C 8 * descPochhammer ℂ l + Polynomial.C (l.factorial : ℂ)

theorem branch_degree (l : ℕ) : (branchPoly l).natDegree = l := by
  rw [branchPoly, Polynomial.natDegree_add_C,
    Polynomial.natDegree_C_mul_of_isUnit (by norm_num), descPochhammer_natDegree]

theorem double_cover (l : ℕ) (x y : ℂ) :
    curveEq 2 l x y ↔ (branchPoly l).eval y = l.factorial * (2*x - 1)^2 := by
  norm_num [curveEq, branchPoly, descPochhammer_succ_eval, Nat.factorial]
  constructor <;> intro h
  · linear_combination -4 * h
  · linear_combination -h / 4

theorem at_real_critical {l : ℕ} (hl : 3 ≤ l) {x : ℝ}
    (h : 0 < x) (b : x < l - 1) : (branchPoly l).eval (x : ℂ) ≠ 0 := by
  have br := strip_strict hl h.le b.le
  have hn : 8 * (descPochhammer ℝ l).eval x + (l.factorial : ℝ) ≠ 0 := by
    linarith [neg_le_abs ((descPochhammer ℝ l).eval x)]
  have e : (descPochhammer ℂ l).eval (x : ℂ) = Complex.ofRealHom ((descPochhammer ℝ l).eval x) := by
    rw [← descPochhammer_map Complex.ofRealHom]
    exact Polynomial.eval_map_apply Complex.ofRealHom x
  rw [branchPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, e]
  simp only [Complex.ofRealHom_eq_coe]
  exact_mod_cast hn

theorem branch_simple {l : ℕ} (hl : 3 ≤ l) (z : ℂ)
    (hz : (branchPoly l).eval z = 0) : (branchPoly l).derivative.eval z ≠ 0 := by
  intro e
  simp [branchPoly, Polynomial.derivative_mul] at e
  obtain ⟨x, rfl, h,b⟩ := complex_critical (l := l) (by omega) e
  exact at_real_critical hl h b hz

end Spm
