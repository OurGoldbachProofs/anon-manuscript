module

public import EffectiveRothLehmerAndPisot.AbelianFrobenius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

open NumberField Height Height.AdmissibleAbsValues

variable {K : Type*} [Field K] [NumberField K]

open IntermediateField

lemma abelian_seventh {K : Type*} [Field K] {z : K} (hz : IsPrimitiveRoot z 7) :
    (1 + 2*(z+z^2+z^4))^2 = -7 ∧
    (z+z^6)^3 + (z+z^6)^2 - 2*(z+z^6) - 1 = 0 := by
  have h := hz.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
  constructor
  · linear_combination (4*z^2 - 4*z + 8)*h
  · linear_combination (z^12 - z^11 + 3*z^7 - 2*z^6 - z^4 + 3*z^2 - z - 1)*h

lemma abelian_third {K : Type*} [Field K] {w : K} (hw : IsPrimitiveRoot w 3) :
    w^2 + w + 1 = 0 ∧ (1+3*w)*(2+3*w) = -7 := by
  have h := hw.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
  constructor
  · linear_combination h
  · linear_combination 9*h

set_option maxHeartbeats 800000 in
lemma abelian_gauss_sum_cube {K : Type*} [Field K] {u w : K} (hu : u^3 + u^2 - 2*u - 1 = 0)
    (hw : w^2 + w + 1 = 0) :
    (-u^2 + u + 2 + w*(-2*u^2 - u + 3))^3 = -7*(1+3*w) := by
  linear_combination (u^3*(6*w+3) + u^2*(3*w-12) + u*(-27*w-18) - 3*w+12)*hu -
    (u-1)^2*(2*u+3)^2*(2*u^2*w + u^2 + u*w - 4*u - 3*w - 3)*hw

lemma abelian_example_value {ζ : K} (hz : IsPrimitiveRoot ζ 21) :
    ∃ x : K, x ^ 6 = (1 + 3 * ζ^7) / (2 + 3 * ζ^7) := by
  let z := ζ^3
  let w := ζ^7
  let u := z+z^6
  let D := 1 + 2*(z+z^2+z^4)
  let G := -u^2 + u + 2 + w*(-2*u^2 - u + 3)
  have h7 : IsPrimitiveRoot z 7 := hz.pow (by decide) (by decide)
  have h3 : IsPrimitiveRoot w 3 := hz.pow (by decide) (by decide)
  obtain ⟨hD,hu⟩ := abelian_seventh h7
  obtain ⟨hw,hab⟩ := abelian_third h3
  have hG : G ^ 3 = -7*(1+3*w) := abelian_gauss_sum_cube hu hw
  have hn : 2 + 3*w ≠ 0 := right_ne_zero_of_mul (hab.trans_ne (by norm_num))
  refine ⟨G / D, ?_⟩
  change (G / D) ^ 6 = (1 + 3*w)/(2 + 3*w)
  rw [div_pow, show G^6 = (G^3)^2 by ring, show D^6 = (D^2)^3 by ring, hG,
    show D^2 = -7 from hD, div_eq_div_iff (by norm_num) hn]
  linear_combination (49*(1+3*w))*hab

lemma abelian_example_arch {K : Type*} [Field K] {w : K} (hw : IsPrimitiveRoot w 3) (v : InfinitePlace K) :
    max (v (1+3*w)) (v (2+3*w)) ^ 2 = 7 := by
  have he := hw.map_of_injective v.embedding.injective
  have h1 : v.embedding w * starRingEnd ℂ (v.embedding w) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he.norm'_eq_one (by decide)]
    norm_num
  have h2 : starRingEnd ℂ (v.embedding w) = (v.embedding w)^2 := by
    apply mul_left_cancel₀ (he.ne_zero (by decide))
    rw [h1, ← pow_succ', he.pow_eq_one]
  have hh : starRingEnd ℂ (v.embedding (1+3*w)) = -v.embedding (2+3*w) := by
    rw [map_add, map_mul, map_add, map_mul, map_one, map_ofNat, map_ofNat,
      map_add, map_mul, map_one, map_ofNat, h2, map_ofNat]
    linear_combination 3*(abelian_third he).1
  have hv : v (1+3*w) = v (2+3*w) := by
    rw [← v.norm_embedding_eq, ← v.norm_embedding_eq, ← Complex.norm_conj, hh, norm_neg]
  rw [max_eq_left hv.ge, sq]
  nth_rw 2 [hv]
  rw [← map_mul, (abelian_third hw).2, ← v.norm_embedding_eq]
  rw [map_neg, map_ofNat, norm_neg, Complex.norm_ofNat]

lemma abelian_example_finite {w : K} (hw : IsPrimitiveRoot w 3) (v : FinitePlace K) :
    max (v (1+3*w)) (v (2+3*w)) = 1 := by
  have hv (t : K) (ht : IsIntegral ℤ t) : v t ≤ 1 := by
    rw [← v.norm_embedding_eq]
    exact FinitePlace.norm_le_one (R := 𝓞 K) K v.maximalIdeal ⟨t,ht⟩
  have ha := hw.isIntegral (by decide)
  have h3 : IsIntegral ℤ (3:K) := by exact_mod_cast isIntegral_natCast (R := ℤ) (B := K) 3
  have h2 : IsIntegral ℤ (2:K) := by exact_mod_cast isIntegral_natCast (R := ℤ) (B := K) 2
  have hi := h3.mul ha
  apply le_antisymm (max_le (hv _ (isIntegral_one.add hi)) (hv _ (h2.add hi)))
  have h := v.add_le (-(1+3*w)) (2+3*w)
  rw [show -(1+3*w) + (2+3*w) = 1 by ring, map_one,
    show v (-(1+3*w)) = v (1+3*w) from v.val.map_neg _] at h
  exact h

lemma abelian_example_height {w x : K} (hw : IsPrimitiveRoot w 3)
    (hx : x ^ 6 = (1+3*w)/(2+3*w)) :
    logHeight₁ x / (Module.finrank ℚ K : ℝ) = Real.log 7 / 12 := by
  have hM (v : AbsoluteValue K ℝ) (a b : K) : (⨆ i, v (![a,b] i)) = max (v a) (v b) := by
    have h (i : Fin 2) : v (![a,b] i) = ![v a,v b] i := by fin_cases i <;> rfl
    exact eq_of_forall_ge_iff (by simp [h, ciSup_le_iff, Fin.forall_fin_two])
  have hb : ![1+3*w, 2+3*w] ≠ 0 := by
    intro h
    exact left_ne_zero_of_mul ((abelian_third hw).2.trans_ne (by norm_num)) (congrFun h 0)
  have he : mulHeight₁ (x ^ 6) ^ 2 = 7 ^ Module.finrank ℚ K := by
    rw [hx, mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq hb]
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply, hM]
    have hf : ∀ v : FinitePlace K, max (v.val (1+3*w)) (v.val (2+3*w)) = 1 :=
      abelian_example_finite hw
    have hi (v : InfinitePlace K) :
        (max (v.val (1+3*w)) (v.val (2+3*w)) ^ v.mult) ^ 2 = 7 ^ v.mult := by
      rw [pow_right_comm]
      exact congrArg (· ^ v.mult) (abelian_example_arch hw v)
    simp_rw [hf, finprod_one, mul_one, ← Finset.prod_pow, hi,
      Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  apply_fun Real.log at he
  rw [Real.log_pow, Real.log_pow, ← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow] at he
  norm_num at he
  have hK : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  exact (div_eq_div_iff hK (by norm_num)).mpr (by linarith only [he])

theorem abelian_torsion_height {F : Type*} [Field F] [CharZero F] {x : F}
    (hx : IsOfFinOrder x) : absLogHeight₁ x = 0 := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hi : IsIntegral ℚ x := by
    exact IsIntegral.of_pow hn (by rw [he]; exact isIntegral_one)
  have := IntermediateField.adjoin.finiteDimensional hi
  have : NumberField ℚ⟮x⟯ := {}
  have hp : AdjoinSimple.gen ℚ x ^ n = 1 := by
    apply (algebraMap ℚ⟮x⟯ F).injective
    rw [map_pow, map_one, AdjoinSimple.algebraMap_gen, he]
  have h := logHeight₁_pow (AdjoinSimple.gen ℚ x) n
  rw [hp, logHeight₁_one] at h
  have hh := (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  rw [abelian_absolute_formula ℚ⟮x⟯ (mem_adjoin_simple_self _ _)]
  exact (congrArg (· / (Module.finrank ℚ ℚ⟮x⟯ : ℝ)) hh).trans (zero_div _)

theorem abelian_upper_witness {ζ : ℂ} (hz : IsPrimitiveRoot ζ 21) :
    ∃ x : ℂ, x ∈ ℚ⟮ζ⟯ ∧ x ≠ 0 ∧ ¬IsOfFinOrder x ∧ absLogHeight₁ x = Real.log 7 / 12 := by
  let E := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {21} ℚ E := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField E := IsCyclotomicExtension.numberField {21} ℚ E
  have hr : IsPrimitiveRoot (AdjoinSimple.gen ℚ ζ) 21 :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap E ℂ) hz (algebraMap E ℂ).injective
  obtain ⟨x,hx⟩ := abelian_example_value hr
  have hw := hr.pow (a := 7) (b := 3) (by decide) (by decide)
  have hl : absLogHeight₁ (x : ℂ) = Real.log 7 / 12 := by
    rw [abelian_absolute_formula E x.prop]
    exact abelian_example_height hw hx
  have hgt : 0 < Real.log 7 / 12 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨x,x.prop,?_,?_,hl⟩
  · intro he
    have hy : x = 0 := Subtype.ext he
    have h := abelian_example_height hw hx
    rw [hy, logHeight₁_zero, zero_div] at h
    exact hgt.ne' h.symm
  · exact fun h => hgt.ne' (hl.symm.trans (abelian_torsion_height h))

#print axioms abelian_seventh
#print axioms abelian_third
#print axioms abelian_gauss_sum_cube
#print axioms abelian_example_value
#print axioms abelian_example_arch
#print axioms abelian_example_finite
#print axioms abelian_example_height
#print axioms abelian_torsion_height
#print axioms abelian_upper_witness

end EffectiveRothLehmerAndPisot

