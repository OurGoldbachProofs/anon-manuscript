module
public import EffectiveModularCurvesAndIsogenies.OddFunctionalEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Real DirichletCharacter Asymptotics Filter

noncomputable def originalHeight (del : ℝ) := del - log π / 2
noncomputable def colmezHeight (del : ℝ) := del - log (2*π) / 2

theorem metric_offsets (del : ℝ) :
    del - originalHeight del = log π / 2 ∧
    del - colmezHeight del = log (2*π) / 2 ∧
    originalHeight del - colmezHeight del = log 2 / 2 := by
  unfold originalHeight colmezHeight
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero]
  constructor
  · ring
  constructor <;> ring

theorem distinct_metrics (del : ℝ) :
    colmezHeight del < originalHeight del ∧ originalHeight del < del := by
  obtain ⟨a,_,b⟩ := metric_offsets del
  constructor
  · linarith only [b, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · linarith only [a, Real.log_pos (show 1 < π by linarith [Real.pi_gt_three])]

theorem cm_gamma_formula {q h w : ℕ} {χ : ℕ → ℤ} {L : ℂ → ℂ} {del : ℝ}
    (cm : CMHeightFormula q h w χ L del) :
    del = log q / 4 - w * gammaSum q χ / (4*h) := by
  rw [cm.colmez, cm.lerch]
  have hpos := cm.classNumber
  field_simp
  ring

theorem cm_at_one {q h w : ℕ} [NeZero q] {χ : ℕ → ℤ} {ξ : DirichletCharacter ℂ q} {del : ℝ}
    (cm : CMHeightFormula q h w χ (LFunction ξ) del)
    (ht : ξ ≠ 1) (ho : ξ.Odd) (hp : ξ.IsPrimitive) (hi : ξ⁻¹ = ξ) :
    del = log q / 4 + logDerivative (LFunction ξ) 1 / 2 -
      (log (2*π) + Real.eulerMascheroniConstant) / 2 := by
  have hq := cm.conductor
  linarith only [cm.colmez, odd_reflection (by omega) ht ho hp hi]

/-- The analytic estimate for the logarithmic derivative is an explicit premise.
    The index can run through any sequence of conductors tending to infinity. -/
theorem height_main_term {α : Type*} {l : Filter α} {q : α → ℕ} {h t : α → ℝ}
    (tq : Tendsto (fun i => (q i : ℝ)) l atTop)
    (hform : ∀ᶠ i in l, h i = log (q i) / 4 + t i / 2 -
      (log (2*π) + Real.eulerMascheroniConstant) / 2)
    (ht : t =O[l] (fun i => log (log (q i)))) (offset : ℝ) :
    (fun i => h i - offset - log (q i)/4) =O[l] (fun i => log (log (q i))) := by
  let C := (log (2*π) + Real.eulerMascheroniConstant)/2 + offset
  obtain ⟨c,hc⟩ := isBigO_iff.mp ht
  refine IsBigO.of_bound (c/2 + |C|) ?_
  have hx := tendsto_log_atTop.comp (tendsto_log_atTop.comp tq)
  filter_upwards [hform, hc, hx.eventually (eventually_ge_atTop 1)] with i hi hb he
  change 1 ≤ log (log (q i)) at he
  simp only [Real.norm_eq_abs] at hb ⊢
  rw [hi, show log (q i) / 4 + t i / 2 - (log (2*π) + Real.eulerMascheroniConstant) / 2 -
    offset - log (q i) / 4 = t i/2 - C by unfold C; ring]
  apply (abs_sub _ _).trans
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ge := le_trans he (le_abs_self _)
  linarith only [hb, mul_le_mul_of_nonneg_left ge (abs_nonneg C)]

theorem gamma_strip {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : Gamma (x+1) ≤ 1 := by
  have h := convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (sub_nonneg.mpr hu) hx (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Gamma_one, Gamma_two,
    show (1-x)*1+x*2 = x+1 by ring] at h
  linarith

theorem gamma_bottom {x : ℝ} (hx : 0 < x) : 1 ≤ (x+1) * (x * Gamma x) := by
  have h := Gamma_strictMonoOn_Ici.monotoneOn
    (show (2 : ℝ) ∈ Set.Ici 2 by simp)
    (show x+1+1 ∈ Set.Ici 2 by simp; linarith) (by linarith)
  rwa [Gamma_two, Gamma_add_one (show x+1 ≠ 0 by positivity), Gamma_add_one hx.ne'] at h

theorem gamma_ratio_sign {x y q : ℝ} {k : ℕ} (hx : 0 < x) (hy : 0 < y) (hu : y ≤ 1)
    (hq : 0 < q) (t : ℝ) (ht : 0 < t) (h₁ : t * (x+1) * x ≤ y) (h₂ : q < t^k) :
    log q - k * (log (Gamma x) - log (Gamma y)) < 0 := by
  have a := gamma_strip hy.le hu
  rw [Gamma_add_one hy.ne'] at a
  have b := gamma_bottom hx
  have g := Gamma_pos_of_pos hy
  have h : t * Gamma y ≤ Gamma x := by
    apply le_of_mul_le_mul_left _ (show 0 < (x+1)*x by positivity)
    linarith only [a,b,mul_le_mul_of_nonneg_right h₁ g.le]
  have h' := Real.log_le_log (mul_pos ht g) h
  rw [Real.log_mul ht.ne' g.ne'] at h'
  have h'' := Real.log_lt_log hq h₂
  rw [Real.log_pow] at h''
  linarith only [h'', mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) k)]

theorem equianharmonic_sign :
    log 3 / 4 - 3/2 * (log (Gamma (1/3)) - log (Gamma (2/3))) < 0 := by
  have h := gamma_ratio_sign (x:=1/3) (y:=2/3) (q:=3) (k:=6) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (3/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith

theorem lemniscatic_sign :
    log 4 / 4 - (log (Gamma (1/4)) - log (Gamma (3/4))) < 0 := by
  have h := gamma_ratio_sign (x:=1/4) (y:=3/4) (q:=4) (k:=4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith

#print axioms metric_offsets
#print axioms distinct_metrics
#print axioms cm_gamma_formula
#print axioms cm_at_one
#print axioms height_main_term
#print axioms gamma_strip
#print axioms gamma_bottom
#print axioms gamma_ratio_sign
#print axioms equianharmonic_sign
#print axioms lemniscatic_sign
end EffectiveModularCurvesAndIsogenies
