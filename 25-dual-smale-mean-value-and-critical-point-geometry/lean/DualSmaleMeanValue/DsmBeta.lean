module
public import DualSmaleMeanValue.DsmSecant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

variable {ι : Type} (s : Finset ι)

lemma product_of_sum {f : ι → ℝ} {a : ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h : ∑ i ∈ s, f i ≤ s.card * a) : ∏ i ∈ s, f i ≤ a ^ s.card := by
  by_cases e : s.card = 0
  · simp [Finset.card_eq_zero.mp e]
  have hp : (0:ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero e
  have he := Real.geom_mean_le_arith_mean s (fun _ => 1) f
    (by simp) (by simpa using hp) h0
  simp only [Real.rpow_one, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at he
  have hprod := Finset.prod_nonneg h0
  have hl := he.trans ((div_le_iff₀ hp).mpr (by rwa [mul_comm]))
  have t := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hl s.card
  rwa [Real.rpow_inv_natCast_pow hprod e] at t

lemma area_integral (p : ℂ[X]) :
    area p = ∫ x : ℝ in (0:ℝ)..1, p.eval (x:ℂ) := by
  have hp : derivative (prim p) = p :=
    DFunLike.congr_fun (LinearMap.exists_rightInverse_of_surjective derivative
      (LinearMap.range_eq_top.mpr primitives)).choose_spec p
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => (prim p).eval (y:ℂ)) (p.eval (x:ℂ)) x := by
    have h' := (prim p).hasDerivAt (x:ℂ)
    rw [hp] at h'
    exact h'.comp_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((p.continuous.comp Complex.continuous_ofReal).intervalIntegrable _ _),
    Complex.ofReal_one,Complex.ofReal_zero]
  rfl

lemma beta_bound (n : ℕ) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    (∫ x : ℝ in (0:ℝ)..1, x*(1-b*x)^n) ≤
      1 / (((n:ℝ)+1)*((n:ℝ)+2)*b^2) := by
  let u : ℂ := b
  have eq : C u * (X*(1-C u*X)^n) = (1-C u*X)^n - (1-C u*X)^(n+1) := by ring
  have e := congrArg area eq
  rw [area_scale, map_sub] at e
  have h := area_power u (n+1)
  rw [Nat.cast_succ,pow_succ (1-u) (n+1)] at h
  have t : ((n:ℂ)+1)*((n:ℂ)+2)*u^2*area (X*(1-C u*X)^n) =
      1-(1-u)^(n+1)*(1+((n:ℂ)+1)*u) := by
    linear_combination ((n:ℂ)+1)*((n:ℂ)+2)*u*e + ((n:ℂ)+2)*area_power u n -
      ((n:ℂ)+1)*h
  have ha : area (X*(1-C u*X)^n) =
      Complex.ofReal (∫ x : ℝ in (0:ℝ)..1, x*(1-b*x)^n) := by
    rw [area_integral, ← intervalIntegral.integral_ofReal]
    simp [u]
  rw [ha] at t
  dsimp only [u] at t
  have er : ((n:ℝ)+1)*((n:ℝ)+2)*b^2*(∫ x : ℝ in (0:ℝ)..1, x*(1-b*x)^n) =
      1-(1-b)^(n+1)*(1+((n:ℝ)+1)*b) := by exact_mod_cast t
  rw [le_div_iff₀ (by positivity), mul_comm, er]
  have : 0 ≤ 1-b := sub_nonneg.mpr hb1
  exact sub_le_self _ (by positivity)

def pack (w : ι → ℂ) := ∏ i ∈ s, (1-C (w i)*X)

lemma area_pair_bound {w : ι → ℂ} {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hs : ∑ i ∈ s, ‖1-w i‖ ≤ (s.card:ℝ)*(1-b)) :
    ‖area (X * pack s w)‖ ≤ 1/(((s.card:ℝ)+1)*((s.card:ℝ)+2)*b^2) := by
  rw [area_integral]
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
  apply le_trans _ (beta_bound s.card hb hb1)
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact ((Polynomial.continuous _).comp Complex.continuous_ofReal).norm.intervalIntegrable _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  intro x hx
  have h0 := hx.1
  have h1 := hx.2
  rw [eval_mul,eval_X,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0,
    pack,eval_prod,norm_prod]
  apply mul_le_mul_of_nonneg_left _ h0
  apply product_of_sum _ (fun i _ => norm_nonneg _)
  have hi (i : ι) : ‖(1-C (w i)*X).eval (x:ℂ)‖ ≤ 1-x+‖1-w i‖*x := by
    rw [eval_sub,eval_one,eval_mul,eval_C,eval_X,
      show 1-w i*(x:ℂ) = ((1-x:ℝ):ℂ) + (1-w i)*x by push_cast; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg h0,abs_of_nonneg (sub_nonneg.mpr h1)]
  apply (Finset.sum_le_sum (fun i _ => hi i)).trans
  rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul]
  linarith [mul_le_mul_of_nonneg_right hs h0]

#print axioms product_of_sum
#print axioms area_integral
#print axioms beta_bound
#print axioms area_pair_bound

end DualSmaleMeanValue
