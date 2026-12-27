module

public import EffectiveRothLehmerAndPisot.AbelianDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

open NumberField Height Height.AdmissibleAbsValues

variable {K : Type*} [Field K] [NumberField K]

open IntermediateField

variable (L : Type*) [Field L] [NumberField L] [Algebra K L]

lemma abelian_arch_extension {ι : Type*} [Finite ι] (f : ι → K) :
    (∏ w : InfinitePlace L, (⨆ i, w (algebraMap K L (f i))) ^ w.mult) =
      (∏ w : InfinitePlace K, (⨆ i, w (f i)) ^ w.mult) ^ Module.finrank K L := by
  classical
  rw [abelian_infinite_prod (fun i => algebraMap K L (f i)), abelian_infinite_prod f,
    Fintype.prod_equiv (RingHom.equivRatAlgHom L ℂ)
      (fun φ => ⨆ i, ‖φ (algebraMap K L (f i))‖)
      (fun φ => ⨆ i, ‖φ (algebraMap K L (f i))‖) (fun _ => rfl),
    Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ => ⨆ i, ‖φ (f i)‖)
      (fun φ => ⨆ i, ‖φ (f i)‖) (fun _ => rfl)]
  rw [Fintype.prod_equiv algHomEquivSigma (fun φ : L →ₐ[ℚ] ℂ => ⨆ i, ‖φ (algebraMap K L (f i))‖) (fun σ => ⨆ i, ‖σ.1 (f i)‖),
    ← Finset.univ_sigma_univ, Finset.prod_sigma, ← Finset.prod_pow]
  · refine Finset.prod_congr rfl fun σ _ => ?_
    let : Algebra K ℂ := σ.toRingHom.toAlgebra
    simp_rw [Finset.prod_const]
    congr
    exact AlgHom.card K L ℂ
  · intro σ
    rfl

lemma abelian_finite_extension {ι : Type*} [Finite ι] (f : ι → 𝓞 K) (hf : f ≠ 0) :
    (∏ᶠ v : FinitePlace L, ⨆ i, v (algebraMap K L (f i))) =
      (∏ᶠ v : FinitePlace K, ⨆ i, v (f i)) ^ Module.finrank K L := by
  let g := (algebraMap (𝓞 K) (𝓞 L)) ∘ f
  have hg : g ≠ 0 := by
    intro h
    apply hf
    funext i
    apply RingOfIntegers.algebraMap.injective K L
    rw [Pi.zero_apply,map_zero]
    exact congrFun h i
  have ha := NumberField.absNorm_mul_finprod_finitePlace_eq_one hf
  have hb := NumberField.absNorm_mul_finprod_finitePlace_eq_one hg
  have he : Ideal.span (Set.range g) =
      Ideal.map (algebraMap (𝓞 K) (𝓞 L)) (Ideal.span (Set.range f)) := by
    rw [Ideal.map_span, Set.range_comp]
  rw [he, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
      Nat.cast_pow] at hb
  have hu := congrArg (fun b : ℝ => b ^ Module.finrank K L) ha
  rw [mul_pow, one_pow] at hu
  exact mul_left_cancel₀ (left_ne_zero_of_mul (hb.trans_ne one_ne_zero)) (hb.trans hu.symm)

theorem abelian_height_extension (x : K) :
    logHeight₁ (algebraMap K L x) / (Module.finrank ℚ L : ℝ) =
      logHeight₁ x / (Module.finrank ℚ K : ℝ) := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  let f : Fin 2 → 𝓞 K := ![a,b]
  have h : f ≠ 0 := fun hf => nonZeroDivisors.ne_zero hb (congrFun hf 1)
  have hc : (fun i => (f i : K)) ≠ 0 := by
    intro h'
    exact h (funext fun i => RingOfIntegers.coe_injective (congrFun h' i))
  have hd : (fun i => algebraMap K L (f i)) ≠ 0 := by
    intro h'
    exact hc (funext fun i => (algebraMap K L).injective
      (by rw [Pi.zero_apply, map_zero]; exact congrFun h' i))
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, map_div₀,
    Height.mulHeight₁_div_eq_mulHeight, Height.mulHeight₁_div_eq_mulHeight]
  have hm : ![algebraMap K L (a : K), algebraMap K L (b : K)] = (fun i => algebraMap K L (f i)) :=
    by funext i; fin_cases i <;> rfl
  have hn : ![(a : K), (b : K)] = (fun i => (f i : K)) := by funext i; fin_cases i <;> rfl
  rw [hm, hn, NumberField.mulHeight_eq hd, NumberField.mulHeight_eq hc,
    abelian_arch_extension L (fun i => (f i : K)), abelian_finite_extension L f h,
    ← mul_pow, Real.log_pow, ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm
      (Module.finrank ℚ K : ℝ), mul_div_mul_left _ _ (by exact_mod_cast
        (Module.finrank_pos (R := K) (M := L)).ne')]

theorem abelian_absolute_formula {F : Type*} [Field F] [CharZero F]
    (E : IntermediateField ℚ F) [NumberField E] {x : F} (hx : x ∈ E) :
    absLogHeight₁ x = logHeight₁ (⟨x,hx⟩ : E) / (Module.finrank ℚ E : ℝ) := by
  have hi : IsIntegral ℚ x := by
    have hh := Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x,hx⟩ : E)
    exact hh.map E.val
  have hf := IntermediateField.adjoin.finiteDimensional hi
  have : NumberField ℚ⟮x⟯ := {}
  let : Algebra ℚ⟮x⟯ E := (inclusion (adjoin_simple_le_iff.mpr hx)).toRingHom.toAlgebra
  have h := abelian_height_extension E (AdjoinSimple.gen ℚ x)
  rw [absLogHeight₁, absMulHeight₁, dite_eq_left hi, Real.log_rpow (mulHeight₁_pos _), inv_mul_eq_div]
  exact h.symm

theorem amoroso_dvornicich_absolute {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 0 < n) {ζ x : F} (hz : IsPrimitiveRoot ζ n) (hx : x ∈ ℚ⟮ζ⟯)
    (h0 : x ≠ 0) (hnt : ¬ IsOfFinOrder x) : Real.log 5 / 12 ≤ absLogHeight₁ x := by
  let : NeZero n := ⟨hn.ne'⟩
  let E := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {n} ℚ E := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField E := IsCyclotomicExtension.numberField {n} ℚ E
  rw [abelian_absolute_formula E hx]
  apply amoroso_dvornicich (n := n)
  · exact fun h => h0 (congrArg (algebraMap E F) h)
  · intro ht
    obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
    apply hnt
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,?_⟩
    have h := congrArg (algebraMap E F) he
    rw [map_pow, map_one] at h
    exact h

#print axioms abelian_arch_extension
#print axioms abelian_finite_extension
#print axioms abelian_height_extension
#print axioms abelian_absolute_formula
#print axioms amoroso_dvornicich_absolute

end EffectiveRothLehmerAndPisot

