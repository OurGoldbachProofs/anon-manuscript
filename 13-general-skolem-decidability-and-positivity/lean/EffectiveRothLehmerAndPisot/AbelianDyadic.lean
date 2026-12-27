module

public import EffectiveRothLehmerAndPisot.AbelianLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

open NumberField Height Height.AdmissibleAbsValues

variable {K : Type*} [Field K] [NumberField K]

open IntermediateField

lemma abelian_frobenius_ring {R S : Type*} [CommRing R] [CommRing S]
    (g f : R →+* S) {t : ℕ} (ht : t = 1 ∨ t = 2)
    (u : R) (hu : Algebra.adjoin ℤ {u} = ⊤)
    (hs : 2 ∣ g u ^ t - f u) (a : R) : 2 ∣ g a ^ t - f a := by
  have ha : a ∈ Algebra.adjoin ℤ {u} := by rw [hu]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => simpa only [Set.mem_singleton_iff.mp hx] using hs
  | algebraMap r =>
    simp only [algebraMap_int_eq, eq_intCast, map_intCast]
    rcases ht with rfl | rfl
    · simp
    have hh := (Int.even_mul_succ_self (r - 1)).two_dvd
    have h' : (2:ℤ) ∣ r ^ 2 - r := by
      rwa [show r ^ 2 - r = (r-1)*(r-1+1) by ring]
    simpa using map_dvd (Int.castRingHom S) h'
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    have h' : 2 ∣ (g x + g y) ^ t - (g x ^ t + g y ^ t) := by
      rcases ht with rfl | rfl
      · simp
      exact ⟨g x * g y, by ring⟩
    convert dvd_add h' (dvd_add hx hy) using 1
    ring
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, mul_pow]
    convert dvd_add (dvd_mul_of_dvd_left hx (g y ^ t)) (dvd_mul_of_dvd_right hy (f x)) using 1
    ring

lemma abelian_integral_dyadic (v : FinitePlace K) {a b : 𝓞 K} (h : 2 ∣ a - b) :
    v ((a : K) - b) ≤ v 2 := by
  obtain ⟨r,hr⟩ := h
  have hn : v (r : K) ≤ 1 := by
    rw [← v.norm_embedding_eq]
    exact FinitePlace.norm_le_one K _ _
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← map_sub, hr,
      map_mul, map_ofNat, map_mul]
  exact mul_le_of_le_one_right (v.val.nonneg _) hn

lemma abelian_local_denominator (v : FinitePlace K) (E : IntermediateField ℚ K) (x : E) :
    ∃ a b : 𝓞 E, (x : K) * algebraMap (𝓞 E) K b = algebraMap (𝓞 E) K a ∧
      v (algebraMap (𝓞 E) K b) * max (v x) 1 = 1 := by
  let P := IsDedekindDomain.HeightOneSpectrum.under (𝓞 E) v.maximalIdeal
  obtain ⟨n,d,hm⟩ := P.exists_primeCompl_mul_eq_or_mul_eq x
  have hd : v (algebraMap (𝓞 E) K d.val) = 1 := by
    rw [← v.norm_embedding_eq]
    exact (FinitePlace.norm_eq_one_iff_notMem K _ (algebraMap (𝓞 E) (𝓞 K) d.val)).mpr d.prop
  have hn : v (algebraMap (𝓞 E) K n) ≤ 1 := by
    rw [← v.norm_embedding_eq]
    exact FinitePlace.norm_le_one K _ (algebraMap (𝓞 E) (𝓞 K) n)
  have hmap (a b : 𝓞 E) (h : x * algebraMap (𝓞 E) E b = algebraMap (𝓞 E) E a) :
      (x : K) * algebraMap (𝓞 E) K b = algebraMap (𝓞 E) K a := by
    have hh := congrArg (algebraMap E K) h
    rw [map_mul] at hh
    exact hh
  have hmax (a b : 𝓞 E) (h : (x : K) * algebraMap (𝓞 E) K b = algebraMap (𝓞 E) K a) :
      v (algebraMap (𝓞 E) K b) * max (v x) 1 =
        max (v (algebraMap (𝓞 E) K a)) (v (algebraMap (𝓞 E) K b)) := by
    rw [mul_max_of_nonneg _ _ (show 0 ≤ v (algebraMap (𝓞 E) K b) from v.val.nonneg _), mul_comm, ← map_mul, h, mul_one]
  rcases hm with h|h
  · refine ⟨n,d.val,hmap _ _ h,?_⟩
    rw [hmax _ _ (hmap _ _ h), hd, max_eq_right hn]
  · refine ⟨d.val,n,hmap _ _ h,?_⟩
    rw [hmax _ _ (hmap _ _ h), hd, max_eq_left hn]

lemma abelian_dyadic_transfer (v : FinitePlace K) (σ : K ≃ₐ[ℚ] K)
    (t : ℕ) (x a b : K) (hab : x * b = a)
    (hb : v b * max (v x) 1 = 1)
    (ha1 : v (a ^ t - σ a) ≤ v 2) (hb1 : v (b ^ t - σ b) ≤ v 2) :
    v (x ^ t - σ x) ≤ v 2 * (max (v (x ^ t)) 1 * max (v (σ x)) 1) := by
  have hid : (x ^ t - σ x) * b ^ t = a ^ t - σ a + (-(b ^ t - σ b)) * σ x := by
    rw [← hab, map_mul, mul_pow]
    ring
  have h : v (x ^ t - σ x) * v b ^ t ≤ v 2 * max (v (σ x)) 1 := by
    rw [← map_pow, ← map_mul, hid]
    apply (v.add_le ..).trans
    rw [map_mul, show v (-(b ^ t - σ b)) = v (b ^ t - σ b) from v.val.map_neg _]
    exact max_le (ha1.trans (le_mul_of_one_le_right (v.val.nonneg _) (le_max_right ..)))
      (mul_le_mul hb1 (le_max_left ..) (v.val.nonneg _) (v.val.nonneg _))
  have hh := mul_le_mul_of_nonneg_right h (pow_nonneg (show 0 ≤ max (v x) 1 from
    le_trans zero_le_one (le_max_right ..)) t)
  rw [mul_assoc, ← mul_pow, hb, one_pow, mul_one, mul_assoc, mul_comm (max (v (σ x)) 1),
    max_pow_of_nonneg (show 0 ≤ v x from v.val.nonneg x) zero_le_one, one_pow] at hh
  rw [map_pow]
  exact hh

theorem abelian_dyadic {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (σ : K ≃ₐ[ℚ] K) {t : ℕ} (ht : t = 1 ∨ t = 2)
    (hs : σ ζ = ζ ^ t ∨ σ ζ = -(ζ ^ t))
    {x : K} (hx : x ∈ ℚ⟮ζ⟯) (v : FinitePlace K) :
    v (x ^ t - σ x) ≤ v 2 * (max (v (x ^ t)) 1 * max (v (σ x)) 1) := by
  let E := ℚ⟮ζ⟯
  let : IsCyclotomicExtension {n} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hr : IsPrimitiveRoot (AdjoinSimple.gen ℚ ζ) n :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap E K) hζ (algebraMap E K).injective
  let g := algebraMap (𝓞 E) (𝓞 K)
  let f := (RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom).comp g
  have hroot : (2 : 𝓞 K) ∣ g hr.toInteger ^ t - f hr.toInteger := by
    rcases hs with h|h
    · suffices g hr.toInteger ^ t - f hr.toInteger = 0 from this ▸ dvd_zero _
      apply sub_eq_zero.mpr
      apply RingOfIntegers.coe_injective
      rw [map_pow]
      exact h.symm
    · refine ⟨g hr.toInteger ^ t, RingOfIntegers.coe_injective ?_⟩
      rw [map_sub, map_mul, map_ofNat, map_pow]
      change ζ ^ t - σ ζ = 2 * ζ ^ t
      rw [h]
      ring
  have hv (a : 𝓞 E) :
      v (algebraMap (𝓞 E) K a ^ t - σ (algebraMap (𝓞 E) K a)) ≤ v 2 := by
    have he := abelian_integral_dyadic v (abelian_frobenius_ring g f ht hr.toInteger
      (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hr) hroot a)
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow] at he
    exact he
  obtain ⟨a,b,hab,hb⟩ := abelian_local_denominator v E ⟨x,hx⟩
  exact abelian_dyadic_transfer v σ t x _ _ hab hb (hv a) (hv b)

#print axioms abelian_frobenius_ring
#print axioms abelian_integral_dyadic
#print axioms abelian_local_denominator
#print axioms abelian_dyadic_transfer
#print axioms abelian_dyadic

end EffectiveRothLehmerAndPisot

