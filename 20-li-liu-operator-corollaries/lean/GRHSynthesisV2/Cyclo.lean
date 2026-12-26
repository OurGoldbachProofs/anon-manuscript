module

public import GRHSynthesisV2.CycloPos
public import GRHSynthesisV2.IdealEuler

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace GRHSynthesisV2
noncomputable section
open NumberField DirichletCharacter GRHSynthesis GRHPillars Finset Filter
open scoped Classical Topology ComplexConjugate

variable (K : Type*) [Field K] [NumberField K] (q : ℕ) [NeZero q]
  [IsCyclotomicExtension {q} ℚ K]

theorem cyclotomic_zeta (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta K s = ∏ χ : DirichletCharacter ℂ q, primitiveL χ s :=
  dedekindZeta_of_hasProd K hs (cyclotomic_hasProd K q s hs)

theorem cyclotomic_limit :
    Tendsto (fun x : ℝ => ((x:ℂ)-1) * dedekindZeta K x) (𝓝[>] 1) (𝓝 (cyclotomicResidue q)) := by
  refine (GRHSynthesis.cyclotomic_limit q K).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hs : 1 < (x:ℂ).re := hx
  rw [GRHSynthesis.cyclotomic_zeta K q x hs,cyclotomic_zeta K q x hs]

theorem cyclotomic_residue :
    (dedekindZeta_residue K : ℂ) = cyclotomicResidue q :=
  tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) (cyclotomic_limit K q)

include q in
theorem cyclotomic_bounds (hg : PrimitiveGRH) (hq : 3 ≤ q) :
    let l := Real.log (Real.log (3 * (q:ℝ)))
    (1 / (400*l)) ^ (q.totient-1) ≤ dedekindZeta_residue K ∧
    dedekindZeta_residue K ≤ (400*l) ^ (q.totient-1) := by
  have h := GRHSynthesis.cyclotomic_bounds q hg hq
  rwa [← cyclotomic_residue K q,Complex.ofReal_re] at h

/-- Odd part of the generalized Bernoulli product. -/
def minusBernoulli : ℂ := ∏ χ ∈ oddCharacters q, (-bernoulliOne χ / 2)

/-- Gauss sum factor giving the exact complex phase. -/
def minusGauss : ℂ :=
  ∏ χ ∈ oddCharacters q, (-(2 * (Real.pi:ℂ)*Complex.I) * gaussSum χ ZMod.stdAddChar / q)

theorem prime_odd_product [Fact q.Prime] :
    (∏ χ ∈ oddCharacters q, χ.LFunction 1) = minusGauss q * minusBernoulli q := by
  have h : minusBernoulli q = ∏ χ ∈ oddCharacters q, (-bernoulliOne χ⁻¹ / 2) := by
    apply prod_bij' (fun χ _ => χ⁻¹) (fun χ _ => χ⁻¹) (fun _ h => Minus.mem_inv h)
      (fun _ h => Minus.mem_inv h) (fun _ _ => inv_inv _) (fun _ _ => inv_inv _)
    intro χ _
    rw [inv_inv]
  rw [h,minusGauss,← prod_mul_distrib]
  apply prod_congr rfl
  intro χ hχ
  rw [prime_odd_L_one (χ := χ) (mem_filter.mp hχ).2]
  ring

theorem minusGauss_norm [Fact q.Prime] (hq : 2 < q) :
    ‖minusGauss q‖ = (2*Real.pi / Real.sqrt q)^((q-1)/2) := by
  have hp : q.Prime := Fact.out
  rw [minusGauss,Complex.norm_prod,← Nat.totient_prime hp, ← Minus.odd_card hq, ← prod_const]
  refine prod_congr rfl fun χ hχ => ?_
  have ht : χ.IsPrimitive :=
    ((Nat.dvd_prime hp).mp χ.conductor_dvd_level).resolve_left
      (fun e => Minus.ne_one hχ (eq_one_iff_conductor_eq_one.mpr e))
  rw [norm_div,norm_mul,norm_neg,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,
    Complex.norm_of_nonneg Real.pi_pos.le,Complex.norm_natCast,norm_gaussSum_stdAddChar ht]
  have hz : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  field_simp
  rw [Real.sq_sqrt hz.le]

/-- Real-valued form, with the full phase-free normalization. -/
theorem prime_odd_product_real [Fact q.Prime] (hq : 2 < q) :
    (∏ χ ∈ oddCharacters q, χ.LFunction 1) =
      (((2*Real.pi / Real.sqrt q)^((q-1)/2) * ‖minusBernoulli q‖ : ℝ) : ℂ) := by
  rw [Minus.product_real _ (Subset.refl _) (fun _ h => Minus.mem_inv h),
    prime_odd_product, norm_mul,minusGauss_norm q hq]

theorem prime_primitiveL [Fact q.Prime] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    primitiveL χ 1 = χ.LFunction 1 := by
  have hq : χ.conductor = q := ((Nat.dvd_prime (Fact.out : q.Prime)).mp
    χ.conductor_dvd_level).resolve_left (fun e => hχ (eq_one_iff_conductor_eq_one.mpr e))
  have he (m : ℕ) [NeZero m] (hm : m = q) (ψ : DirichletCharacter ℂ m)
      (he : changeLevel (dvd_of_eq hm) ψ = χ) : ψ.LFunction 1 = χ.LFunction 1 := by
    subst m
    rw [changeLevel_self] at he
    rw [he]
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact he _ hq _ (changeLevel_primitiveCharacter χ)

/-- Even nonprincipal factors of the residue. -/
def evenFactors : Finset (DirichletCharacter ℂ q) :=
  (univ.erase 1) \ oddCharacters q

theorem even_real :
    (∏ χ ∈ evenFactors q, χ.LFunction 1) =
      (‖∏ χ ∈ evenFactors q, χ.LFunction 1‖ : ℂ) := by
  apply Minus.product_norm _ (fun _ h => (mem_erase.mp (mem_sdiff.mp h).1).1)
  intro χ h
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨inv_ne_one.mpr (mem_erase.mp ha).1, mem_univ _⟩, ?_⟩
  intro he
  exact hb (by simpa using Minus.mem_inv he)

open scoped ComplexOrder in
/-- The odd product is an actual ratio of the Dedekind residue to the
positive even factor. This also gives its sign without taking an absolute
value of the numerator. -/
theorem prime_odd_residue [Fact q.Prime] :
    (∏ χ ∈ oddCharacters q, χ.LFunction 1) =
      (dedekindZeta_residue K:ℂ) / ∏ χ ∈ evenFactors q, χ.LFunction 1 ∧
      0 < ∏ χ ∈ oddCharacters q, χ.LFunction 1 := by
  have h : oddCharacters q ⊆ (univ.erase (1 : DirichletCharacter ℂ q)) :=
    fun _ h => mem_erase.mpr ⟨Minus.ne_one h,mem_univ _⟩
  have hn : (∏ χ ∈ evenFactors q, χ.LFunction 1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun χ hχ =>
      χ.LFunction_apply_one_ne_zero (mem_erase.mp (mem_sdiff.mp hχ).1).1
  have he : (∏ χ ∈ oddCharacters q, χ.LFunction 1) =
      (dedekindZeta_residue K:ℂ) / ∏ χ ∈ evenFactors q, χ.LFunction 1 := by
    rw [eq_div_iff hn,mul_comm,cyclotomic_residue K q,cyclotomicResidue,evenFactors,
      prod_sdiff h]
    exact prod_congr rfl fun χ hχ => (prime_primitiveL q χ (mem_erase.mp hχ).1).symm
  refine ⟨he,?_⟩
  rw [he,even_real, ← Complex.ofReal_div]
  exact Complex.zero_lt_real.mpr (div_pos (dedekindZeta_residue_pos K) (norm_pos_iff.mpr hn))

open IsCyclotomicExtension.Rat in
/-- In the analytic class-number formula the odd factor contributes exactly
`2 q` times the absolute value of the generalized Bernoulli product. -/
theorem prime_class_number_factors [Fact q.Prime] (hq : 2 < q) :
    NumberField.Units.regulator K * classNumber K =
      (2 * (q:ℝ) * ‖minusBernoulli q‖) *
        ((Real.sqrt q)^((q-1)/2 - 1) * ‖∏ χ ∈ evenFactors q, χ.LFunction 1‖) := by
  have hp : q.Prime := Fact.out
  have hodd : ¬Even q := Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two hq.ne')
  have hq' : 0 < (q:ℝ) := by positivity
  have hn : (∏ χ ∈ evenFactors q, χ.LFunction 1) ≠ 0 :=
    prod_ne_zero_iff.mpr fun χ hχ =>
      χ.LFunction_apply_one_ne_zero (mem_erase.mp (mem_sdiff.mp hχ).1).1
  have h := congrArg norm ((eq_div_iff hn).mp (prime_odd_residue K q).1).symm
  rw [Complex.norm_of_nonneg (dedekindZeta_residue_pos K).le, norm_mul, prime_odd_product,
    norm_mul, minusGauss_norm q hq, dedekindZeta_residue_def, nrRealPlaces_eq_zero K hq,
    nrComplexPlaces_eq_totient_div_two q, Nat.totient_prime hp, torsionOrder_eq (n := q),
    ite_eq_right hodd, Nat.cast_mul, Nat.cast_ofNat, pow_zero, one_mul, discr_prime q K] at h
  have hs : Real.sqrt |(((-1:ℤ)^((q-1)/2) * (q:ℤ)^(q-2) : ℤ) : ℝ)| =
      Real.sqrt q ^ ((q-1)/2) * Real.sqrt q ^ ((q-1)/2 - 1) := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two hq.ne'
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
      ← pow_add, show (q-1)/2 + ((q-1)/2 - 1) = q-2 by omega]
    conv_lhs => rw [← Real.sq_sqrt hq'.le, ← pow_mul, mul_comm, pow_mul,
      Real.sqrt_sq (by positivity)]
  rw [hs,div_pow] at h
  have hπ := Real.pi_pos
  field_simp at h
  linarith only [h]

end
end GRHSynthesisV2
