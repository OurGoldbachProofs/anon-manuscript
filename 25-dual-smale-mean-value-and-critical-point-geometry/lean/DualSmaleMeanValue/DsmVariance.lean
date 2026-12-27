module
public import DualSmaleMeanValue.DsmBeta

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

lemma covariance {K : Type} [CommRing K] (u v : ι → K) :
    (∑ i ∈ s, ∑ j ∈ s, (u i-u j)*(v i-v j)) =
      2*((s.card:K)*(∑ i ∈ s, u i*v i) - (∑ i ∈ s, u i)*(∑ i ∈ s, v i)) := by
  simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_mul]
  simp_rw [← Finset.mul_sum]
  ring

lemma variance (w : ι → ℂ) (h : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    ∑ i ∈ s, ∑ j ∈ s, ‖w i-w j‖^2 ≤
      2*((s.card:ℝ)^2 - ‖∑ i ∈ s, w i‖^2) := by
  have e := covariance s w (fun i => conj (w i))
  simp only [← map_sub,← map_sum,Complex.mul_conj,normSq_eq_norm_sq] at e
  have e' : ∑ i ∈ s, ∑ j ∈ s, ‖w i-w j‖^2 =
      2*((s.card:ℝ)*(∑ i ∈ s, ‖w i‖^2) - ‖∑ i ∈ s, w i‖^2) := by
    apply Complex.ofReal_injective
    push_cast at e ⊢
    exact e
  rw [e',sq (s.card:ℝ)]
  have hs : ∑ i ∈ s, ‖w i‖^2 ≤ s.card := by
    simpa using Finset.sum_le_sum (s:=s)
      (fun i hi => pow_le_one₀ (norm_nonneg _) (h i hi) (n:=2))
  gcongr

variable [DecidableEq ι] (w : ι → ℂ)

lemma cuts_diff {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    area (pack (s.erase i) w) - area (pack (s.erase j) w) =
    (w i-w j) * area (X * pack ((s.erase i).erase j) w) := by
  by_cases h : i = j
  · subst i; simp
  have he (i j : ι) (hij : i ≠ j) (hm : i ∈ s) :
      pack (s.erase j) w = (1-C (w i)*X) * pack ((s.erase j).erase i) w :=
    (Finset.mul_prod_erase (s.erase j) (fun k => 1-C (w k)*X)
      (Finset.mem_erase.mpr ⟨hij,hm⟩)).symm
  rw [he j i (Ne.symm h) hj, he i j h hi, ← map_sub, ← area_scale,
    Finset.erase_right_comm (a:=j) (b:=i)]
  congr 1
  rw [map_sub]; ring

lemma sum_cuts (h : (pack s w).eval 1 = 0) :
    (∑ i ∈ s, w i * area (pack (s.erase i) w)) = 1 ∧
    (∑ i ∈ s, area (pack (s.erase i) w)) = ((s.card:ℂ)+1) * area (pack s w) := by
  have h0 : (pack s w).eval 0 = 1 := by simp [pack,eval_prod]
  have der : (pack s w).derivative = -∑ i ∈ s, C (w i) * pack (s.erase i) w := by
    rw [pack,derivative_prod_finset, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pack,map_sub,derivative_one,derivative_C_mul,derivative_X]
    ring
  have h1 := area_der (pack s w)
  rw [h,h0,der,map_neg,map_sum] at h1
  simp only [area_scale,zero_sub,neg_inj] at h1
  refine ⟨h1,?_⟩
  have h2 := area_der (X * pack s w)
  rw [derivative_mul, derivative_X,one_mul,eval_mul,eval_X,h,mul_zero,
    eval_mul,eval_X,zero_mul,sub_zero,map_add] at h2
  have hc : ∑ i ∈ s, pack (s.erase i) w =
      ∑ _i ∈ s, pack s w - X * (pack s w).derivative := by
    rw [der, mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have e : pack s w = (1-C (w i)*X) * pack (s.erase i) w :=
      (Finset.mul_prod_erase s (fun k => 1-C (w k)*X) hi).symm
    rw [e]; ring
  rw [← map_sum,hc,map_sub,map_sum,Finset.sum_const,nsmul_eq_mul]
  linear_combination -h2

theorem variance_identity (h : (pack s w).eval 1 = 0) :
    (∑ i ∈ s, ∑ j ∈ s, (w i-w j) *
      (area (pack (s.erase i) w) - area (pack (s.erase j) w))) =
    2 * ((s.card:ℂ) - (∑ i ∈ s, w i) * (((s.card:ℂ)+1) * area (pack s w))) := by
  obtain ⟨he,hf⟩ := sum_cuts s w h
  rw [covariance s w (fun i => area (pack (s.erase i) w)), he,hf,mul_one]

#print axioms covariance
#print axioms variance
#print axioms cuts_diff
#print axioms sum_cuts
#print axioms variance_identity

end DualSmaleMeanValue
