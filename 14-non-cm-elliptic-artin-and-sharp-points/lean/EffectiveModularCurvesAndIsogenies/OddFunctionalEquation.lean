module
public import EffectiveModularCurvesAndIsogenies.ModularIsogenyInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Complex DirichletCharacter

theorem exponential_derivative {f : ℂ → ℂ} {x a c : ℂ}
    (h : HasDerivAt f a x) (hc : c ≠ 0) :
    logDeriv (fun z => c ^ f z) x = log c * a := by
  have hn : c ^ f x ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hc)
  rw [logDeriv_apply, (h.const_cpow (Or.inl hc)).deriv]
  field_simp

noncomputable def oddArch (s : ℂ) := Gammaℝ (s + 1)

theorem odd_archimedean {s : ℂ} (hs : 0 < ((s+1)/2).re) :
    oddArch s ≠ 0 ∧ DifferentiableAt ℂ oddArch s ∧
    logDeriv oddArch s = log (Real.pi : ℂ) * (-1/2) + 1/2 * digamma ((s+1)/2) := by
  let a := fun z : ℂ => -(z+1)/2
  let b := fun z : ℂ => (z+1)/2
  have ha : HasDerivAt a (-1/2) s :=
    ((hasDerivAt_id' s).add_const 1).neg.div_const 2
  have hb : HasDerivAt b (1/2) s := ((hasDerivAt_id' s).add_const 1).div_const 2
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht : ∀ n : ℕ, b s ≠ -↑n := by
    intro n h
    change 0 < (b s).re at hs
    rw [h] at hs
    simp at hs
    exact (Nat.cast_nonneg n).not_gt hs
  have ea := (ha.const_cpow (Or.inl hp)).differentiableAt
  have eb := (differentiableAt_Gamma (b s) ht).comp s hb.differentiableAt
  have h1 : (Real.pi : ℂ) ^ a s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hp)
  have h2 : Gamma (b s) ≠ 0 := Gamma_ne_zero_of_re_pos hs
  refine ⟨mul_ne_zero h1 h2, ea.mul eb, ?_⟩
  change logDeriv ((fun z => (Real.pi : ℂ) ^ a z) * (fun z => Gamma (b z))) s = _
  rw [logDeriv_mul (f:=fun z => (Real.pi : ℂ) ^ a z) (g:=fun z => Gamma (b z)) s h1 h2 ea eb, exponential_derivative ha hp, hb.logDeriv_Gamma ht]

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem odd_completion (hq : q ≠ 1) (ho : χ.Odd) :
    LFunction χ = completedLFunction χ / oddArch := by
  funext s
  rw [LFunction_eq_completed_div_gammaFactor χ s (Or.inr hq), ho.gammaFactor_def]
  rfl

theorem completed_symmetry (hp : χ.IsPrimitive) (hi : χ⁻¹ = χ)
    (ht : χ ≠ 1) (h1 : completedLFunction χ 1 ≠ 0) :
    completedLFunction χ 0 ≠ 0 ∧
    logDeriv (completedLFunction χ) 0 + logDeriv (completedLFunction χ) 1 = -log q := by
  let F := completedLFunction χ
  let u := fun s : ℂ => s - 1/2
  let w := fun s : ℂ => (q : ℂ) ^ u s
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hf : F ∘ (fun s => 1-s) = fun s => w s * F s * rootNumber χ := by
    funext s
    dsimp [w, F, u]
    rw [hp.completedLFunction_one_sub, hi, mul_right_comm]
  have hne : w 0 * F 0 * rootNumber χ ≠ 0 := by
    rw [← congrFun hf 0]
    simpa [F]
  have h0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).2
  have hr := (mul_ne_zero_iff.mp hne).2
  have hw : w 0 ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hq)
  have hu : HasDerivAt u 1 0 := (hasDerivAt_id' (0 : ℂ)).sub_const _
  have hw' : DifferentiableAt ℂ w 0 := (hu.const_cpow (Or.inl hq)).differentiableAt
  have hF : Differentiable ℂ F := differentiable_completedLFunction ht
  have he := congrArg (fun f : ℂ → ℂ => logDeriv f 0) hf
  have hi' : HasDerivAt (fun s : ℂ => 1-s) (-1) 0 := (hasDerivAt_id' (0 : ℂ)).const_sub 1
  change logDeriv (F ∘ (fun s => 1-s)) 0 = logDeriv (fun z => (w*F) z * rootNumber χ) 0 at he
  rw [logDeriv_comp (hF _) hi'.differentiableAt, hi'.deriv, sub_zero,
    logDeriv_mul_const _ _ hr, logDeriv_mul _ hw h0 hw' (hF _),
    show logDeriv w 0 = log q * 1 from exponential_derivative hu hq] at he
  refine ⟨h0, ?_⟩
  change logDeriv F 0 + logDeriv F 1 = _
  linear_combination -he

theorem odd_reflection (hq : q ≠ 1) (ht : χ ≠ 1) (ho : χ.Odd)
    (hp : χ.IsPrimitive) (hi : χ⁻¹ = χ) :
    logDerivative (LFunction χ) 0 + logDerivative (LFunction χ) 1 =
      -Real.log q + Real.log (2*Real.pi) + Real.eulerMascheroniConstant := by
  obtain ⟨a0,d0,e0⟩ := odd_archimedean (s:=0) (by norm_num)
  obtain ⟨a1,d1,e1⟩ := odd_archimedean (s:=1) (by norm_num)
  have h1 : completedLFunction χ 1 ≠ 0 := by
    have h := LFunction_apply_one_ne_zero ht
    rw [odd_completion hq ho, Pi.div_apply] at h
    exact (div_ne_zero_iff.mp h).1
  obtain ⟨h0,he⟩ := completed_symmetry hp hi ht h1
  have hd := differentiable_completedLFunction ht
  have hc : logDeriv (LFunction χ) 0 + logDeriv (LFunction χ) 1 =
      -log q + log 2 + log (Real.pi : ℂ) + Real.eulerMascheroniConstant := by
    rw [odd_completion hq ho, logDeriv_div _ h0 a0 (hd _) d0,
      logDeriv_div _ h1 a1 (hd _) d1, e0, e1, zero_add,
      show (1+1 : ℂ)/2 = 1 by norm_num, digamma_one_half, digamma_one]
    linear_combination he
  change (logDeriv (LFunction χ) 0).re + (logDeriv (LFunction χ) 1).re = _
  rw [← Complex.add_re, hc, Real.log_mul (by norm_num) Real.pi_ne_zero]
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.log_ofReal_re]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, Complex.log_ofReal_re,
    Complex.log_ofReal_re]
  ring

#print axioms exponential_derivative
#print axioms odd_archimedean
#print axioms odd_completion
#print axioms completed_symmetry
#print axioms odd_reflection
end EffectiveModularCurvesAndIsogenies
