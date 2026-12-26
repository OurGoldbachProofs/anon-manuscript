module

public import GRHSynthesis.CyclotomicZeta
public import GRHCanon.HarmonicTwist
public import GRHDeepExt.LogDerivOne

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis
noncomputable section
open NumberField DirichletCharacter Filter Finset GRHPillars Real
open scoped Classical Topology

variable (q : ℕ) [NeZero q]

def cyclotomicResidue : ℂ :=
  ∏ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, primitiveL χ 1

namespace Cyclo

variable {q} {χ : DirichletCharacter ℂ q}

omit [NeZero q] in
theorem primitive_ne_one (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro h
  exact hχ (by rw [← changeLevel_primitiveCharacter χ,h,map_one])

theorem principal (s : ℂ) : primitiveL (1 : DirichletCharacter ℂ q) s = riemannZeta s := by
  have h (d : ℕ) (hd : d = 1) (ψ : DirichletCharacter ℂ d) [NeZero d] :
      ψ.LFunction s = riemannZeta s := by subst d; rw [LFunction_modOne_eq]
  have : NeZero (conductor (1 : DirichletCharacter ℂ q)) := ⟨conductor_ne_zero _⟩
  exact h _ conductor_one _

variable (K : Type*) [Field K] [NumberField K] (q) [IsCyclotomicExtension {q} ℚ K]

include q in
/-- Positivity of real factors, using the residue degree even at ramified p. -/
theorem factor_real (p : Nat.Primes) {x : ℝ} (hx : 1 < x) :
    idealFactor K p x = (‖idealFactor K p x‖ : ℂ) := by
  let m := q / p.val ^ q.factorization p.val
  have : NeZero m := ⟨(Nat.ordCompl_pos p.val (NeZero.ne q)).ne'⟩
  have : Fact p.val.Prime := ⟨p.property⟩
  have hc : p.val.Coprime m := Nat.coprime_ordCompl p.property (NeZero.ne q)
  obtain ⟨hg,_⟩ := split_data K q (Nat.ordProj_mul_ordCompl_eq_self q p.val).symm hc
  have ht := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast p.property.one_lt : 1 < (p.val:ℝ)) (by linarith : -x < 0)
  have hu := pow_lt_one₀ (by positivity : 0 ≤ (p.val:ℝ)^(-x)) ht (order_pos hc).ne'
  have hz : ‖(p:ℂ)^(-(x:ℂ))‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
    exact ht
  rw [local_identity K q p (show 1 < (x:ℂ).re from hx),
    remove_ramification p.property (show m = _ from rfl), orthogonal_factor hc hg hz,
    ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
    ← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv,
    ← Complex.ofReal_pow, Complex.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr
      (sub_nonneg.mpr hu.le)) _)]

end Cyclo

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {q} ℚ K]

theorem cyclotomic_limit :
    Tendsto (fun x : ℝ => ((x:ℂ)-1) * idealEuler K x) (𝓝[>] 1) (𝓝 (cyclotomicResidue q)) := by
  have hc : Tendsto Complex.ofReal (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hc' : Tendsto Complex.ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_one.mpr (ne_of_gt hx)
  let S := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  have ht (χ) (hχ : χ ∈ S) :
      Tendsto (fun x : ℝ => primitiveL χ x) (𝓝[>] 1) (𝓝 (primitiveL χ 1)) := by
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact ((differentiable_LFunction (Cyclo.primitive_ne_one
      (mem_erase.mp hχ).1)).continuous.tendsto 1).comp hc
  have hz := (riemannZeta_residue_one.comp hc').mul (tendsto_finsetProd S ht)
  rw [one_mul] at hz
  apply hz.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [Function.comp_apply, cyclotomic_zeta K q x (show 1 < (x:ℂ).re from hx)]
  rw [← mul_prod_erase univ (fun χ : DirichletCharacter ℂ q => primitiveL χ x)
    (mem_univ 1),Cyclo.principal, mul_assoc]

theorem cyclotomic_residue_real :
    cyclotomicResidue q = (‖cyclotomicResidue q‖ : ℂ) := by
  let K := CyclotomicField q ℚ
  have : IsCyclotomicExtension {q} ℚ K := by
    convert CyclotomicField.isCyclotomicExtension q ℚ using 1
    exact Subsingleton.elim _ _
  have h := cyclotomic_limit q K
  refine tendsto_nhds_unique h ((Complex.continuous_ofReal.continuousAt.tendsto.comp h.norm).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp := cyclotomic_hasProd K q x (show 1 < (x:ℂ).re from hx)
  have hreal : idealEuler K x = (‖idealEuler K x‖ : ℂ) := by
    rw [cyclotomic_zeta K q x (show 1 < (x:ℂ).re from hx)]
    have ht : Tendsto (fun s : Finset Nat.Primes => ∏ p ∈ s, idealFactor K p x)
        atTop (𝓝 (∏ χ : DirichletCharacter ℂ q, primitiveL χ x)) := hp
    refine tendsto_nhds_unique ht ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht.norm).congr' ?_)
    filter_upwards with s
    simp only [Function.comp_apply,Complex.norm_prod,Complex.ofReal_prod]
    exact prod_congr rfl fun p _ => (Cyclo.factor_real q K p hx).symm
  simp only [Function.comp_apply,norm_mul,Complex.ofReal_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr (le_of_lt (show 1 < x from hx)))]
  exact congrArg (fun a => ((x-1:ℝ):ℂ)*a) hreal.symm

theorem primitive_littlewood (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    1 / (400 * log (log (3 * (q:ℝ)))) ≤ ‖primitiveL χ 1‖ ∧
    ‖primitiveL χ 1‖ ≤ 400 * log (log (3 * (q:ℝ))) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd : 2 ≤ χ.conductor := by
    have := χ.conductor_ne_zero
    have := mt eq_one_iff_conductor_eq_one.mpr hχ
    omega
  have hu := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hl := GRHCanon.MV.loglog_lower hd
  have hp : 0 < log (3 * (χ.conductor:ℝ)) :=
    zero_lt_one.trans_le (GRHApplications.log_scale (by omega))
  have he := log_le_log hp (log_le_log (by positivity)
    (show 3 * (χ.conductor:ℝ) ≤ 3 * (q:ℝ) by gcongr))
  obtain ⟨ha,hb⟩ := GRHDeepExt.littlewood_explicit _ hg hd (Cyclo.primitive_ne_one hχ)
  exact ⟨(one_div_le_one_div_of_le (by linarith)
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 400))).trans ha,
    hb.trans (mul_le_mul_of_nonneg_left he (by norm_num))⟩

theorem cyclotomic_bounds (hg : PrimitiveGRH) (hq : 3 ≤ q) :
    let l := log (log (3 * (q:ℝ)))
    (1 / (400*l)) ^ (q.totient-1) ≤ (cyclotomicResidue q).re ∧
    (cyclotomicResidue q).re ≤ (400*l) ^ (q.totient-1) := by
  have hl : 0 < log (log (3 * (q:ℝ))) := by linarith [GRHCanon.MV.loglog_lower (show 2 ≤ q by omega)]
  let S := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  have hS : S.card = q.totient - 1 := by
    rw [show S = _ from rfl,card_erase_of_mem (mem_univ _),card_univ,
      ← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
  have h (χ) (hχ : χ ∈ S) := primitive_littlewood q hg χ (mem_erase.mp hχ).1
  rw [cyclotomic_residue_real q, Complex.ofReal_re, cyclotomicResidue,Complex.norm_prod,← hS]
  dsimp only
  constructor
  · rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun χ hχ => (h χ hχ).1
  · rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun χ hχ => (h χ hχ).2

end
end GRHSynthesis
