module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

open NumberField Height Height.AdmissibleAbsValues

variable {K : Type*} [Field K] [NumberField K]

lemma abelian_infinite_prod {ι : Type*} [Finite ι] (f : ι → K) :
    (∏ w : InfinitePlace K, (⨆ i, w (f i)) ^ w.mult) =
      ∏ φ : K →+* ℂ, ⨆ i, ‖φ (f i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ⨆ i, ‖φ (f i)‖)]
  have he (w : InfinitePlace K) (φ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
      (⨆ i, ‖φ (f i)‖) = ⨆ i, w (f i) := by
    rw [← (Finset.mem_filter.mp hφ).2]
    rfl
  simp_rw [Finset.prod_congr rfl (he _), Finset.prod_const, InfinitePlace.card_filter_mk_eq]

lemma abelian_arch_conjugate {ι : Type*} [Finite ι] (σ : K ≃ₐ[ℚ] K) (f : ι → K) :
    (∏ w : InfinitePlace K, (⨆ i, w (σ (f i))) ^ w.mult) =
      ∏ w : InfinitePlace K, (⨆ i, w (f i)) ^ w.mult := by
  classical
  let e : (K →+* ℂ) ≃ (K →+* ℂ) :=
    { toFun := fun φ => φ.comp σ.toRingEquiv.toRingHom
      invFun := fun φ => φ.comp σ.symm.toRingEquiv.toRingHom
      left_inv := fun φ => by ext x; simp
      right_inv := fun φ => by ext x; simp }
  rw [abelian_infinite_prod (fun i => σ (f i)), abelian_infinite_prod f]
  exact Equiv.prod_comp e (fun φ => ⨆ i, ‖φ (f i)‖)

lemma abelian_finite_conjugate {ι : Type*} [Finite ι] (σ : K ≃ₐ[ℚ] K) (f : ι → 𝓞 K)
    (hf : f ≠ 0) :
    (∏ᶠ v : FinitePlace K, ⨆ i, v (σ (f i))) = ∏ᶠ v : FinitePlace K, ⨆ i, v (f i) := by
  let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let g := e ∘ f
  have hg : g ≠ 0 := by
    intro h
    apply hf
    funext i
    exact e.injective (show e (f i) = e 0 by rw [map_zero]; exact congrFun h i)
  have he : Ideal.span (Set.range g) = Ideal.map (e : 𝓞 K →+* 𝓞 K) (Ideal.span (Set.range f)) := by
    rw [Ideal.map_span, Set.range_comp]
    rfl
  have hin : Ideal.absNorm (Ideal.span (Set.range f)) = Ideal.absNorm (Ideal.span (Set.range g)) := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv _ _ e he).toEquiv
  have ha := NumberField.absNorm_mul_finprod_finitePlace_eq_one hf
  have hb := NumberField.absNorm_mul_finprod_finitePlace_eq_one hg
  rw [← hin] at hb
  exact mul_left_cancel₀ (left_ne_zero_of_mul (ha.trans_ne one_ne_zero)) (hb.trans ha.symm)

theorem abelian_height_conjugate (σ : K ≃ₐ[ℚ] K) (x : K) :
    logHeight₁ (σ x) = logHeight₁ x := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  let f : Fin 2 → 𝓞 K := ![a,b]
  have h : f ≠ 0 := fun hf => nonZeroDivisors.ne_zero hb (congrFun hf 1)
  have hc : (fun i => (f i : K)) ≠ 0 := by
    intro h'
    exact h (funext fun i => RingOfIntegers.coe_injective (congrFun h' i))
  have hd : (fun i => σ (f i)) ≠ 0 := by
    intro h'
    exact hc (funext fun i => σ.injective (by rw [Pi.zero_apply, map_zero]; exact congrFun h' i))
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, map_div₀,
    Height.mulHeight₁_div_eq_mulHeight, Height.mulHeight₁_div_eq_mulHeight]
  have hm : ![σ (a : K), σ (b : K)] = (fun i => σ (f i)) := by funext i; fin_cases i <;> rfl
  have hn : ![(a : K), (b : K)] = (fun i => (f i : K)) := by funext i; fin_cases i <;> rfl
  rw [hm, hn, NumberField.mulHeight_eq hd, NumberField.mulHeight_eq hc,
    abelian_arch_conjugate σ (fun i => (f i : K)), abelian_finite_conjugate σ f h]

theorem abelian_product_bound {x y z : K} {k : ℝ} (hk : 0 < k) (hz : z ≠ 0)
    (ha : ∀ v : InfinitePlace K, k * v z ≤ max (v x) 1 * max (v y) 1)
    (hf : ∀ v : FinitePlace K, v z ≤ max (v x) 1 * max (v y) 1) :
    (Module.finrank ℚ K : ℝ) * Real.log k ≤ logHeight₁ x + logHeight₁ y := by
  have hA : (archAbsVal.map (fun v => k * v z)).prod ≤
      (archAbsVal.map (fun v => max (v x) 1 * max (v y) 1)).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity)
      (fun v hv => ha ⟨v, (NumberField.mem_multisetInfinitePlace).mp hv⟩)
  have hS (a : K) : (fun v : nonarchAbsVal => max (v.val a) 1).HasFiniteMulSupport := by
    rcases eq_or_ne a 0 with rfl | h
    · simp [Function.HasFiniteMulSupport]
    exact (hasFiniteMulSupport h).max Function.hasFiniteMulSupport_one
  have hF : (∏ᶠ v : nonarchAbsVal, v.val z) ≤
      ∏ᶠ v : nonarchAbsVal, max (v.val x) 1 * max (v.val y) 1 :=
    finprod_le_finprod₀ (hasFiniteMulSupport hz) (fun v => by positivity)
      ((hS x).mul (hS y)) hf
  rw [Multiset.prod_map_mul, Multiset.prod_map_mul, show (fun _ : AbsoluteValue K ℝ => k) = Function.const _ k from rfl, Multiset.map_const,
    Multiset.prod_replicate] at hA
  rw [finprod_mul_distrib (hS x) (hS y)] at hF
  have hu : k ^ totalWeight K ≤ mulHeight₁ x * mulHeight₁ y := by
    rw [Height.mulHeight₁_eq, Height.mulHeight₁_eq, mul_mul_mul_comm,
        ← mul_one (k ^ totalWeight K)]
    conv_lhs => rw [← product_formula hz, ← mul_assoc]
    exact mul_le_mul hA hF (finprod_nonneg fun _ => by positivity)
      (mul_nonneg (Multiset.prod_map_nonneg fun _ _ => by positivity)
        (Multiset.prod_map_nonneg fun _ _ => by positivity))
  rw [NumberField.totalWeight_eq_finrank] at hu
  have hlog := Real.log_le_log (by positivity) hu
  rw [Real.log_pow, Real.log_mul (mulHeight₁_ne_zero x) (mulHeight₁_ne_zero y)] at hlog
  exact hlog

#print axioms abelian_infinite_prod
#print axioms abelian_arch_conjugate
#print axioms abelian_finite_conjugate
#print axioms abelian_height_conjugate
#print axioms abelian_product_bound

end EffectiveRothLehmerAndPisot

