module

public import EffectiveRothLehmerAndPisot.AbelianMahler

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

open NumberField Height Height.AdmissibleAbsValues

variable {K : Type*} [Field K] [NumberField K]

lemma abelian_prime_power_sum {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p)
    {q : ℕ} (hq : q = 1 ∨ q = p) (x y : R) :
    (p : R) ∣ (x+y) ^ q - (x ^ q + y ^ q) := by
  rcases hq with rfl|rfl
  · simp
  rw [add_pow_prime_eq hp, add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

lemma abelian_prime_ring {R : Type*} [CommRing R] {p q : ℕ} (hp : Nat.Prime p)
    (hq : q = 1 ∨ q = p) (f : R →+* R) (u : R)
    (hu : Algebra.adjoin ℤ {u} = ⊤) (hs : u ^ p = f u ^ q)
    (a : R) : (p:R) ∣ a ^ p - f a ^ q := by
  have ha : a ∈ Algebra.adjoin ℤ {u} := by rw [hu]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => simp [Set.mem_singleton_iff.mp hx, hs]
  | algebraMap r =>
    simp only [algebraMap_int_eq, eq_intCast, map_intCast]
    rcases hq with rfl|rfl
    · rw [pow_one]
      have : Fact p.Prime := ⟨hp⟩
      have hh : (p:ℤ) ∣ r ^ p - r := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [ZMod.pow_card]
      simpa using map_dvd (Int.castRingHom R) hh
    · simp
  | add x y _ _ hx hy =>
    rw [map_add]
    have ha := abelian_prime_power_sum hp (.inr rfl) x y
    have hb := abelian_prime_power_sum hp hq (f x) (f y)
    convert dvd_sub (dvd_add ha (dvd_add hx hy)) hb using 1
    ring
  | mul x y _ _ hx hy =>
    rw [map_mul, mul_pow, mul_pow]
    convert dvd_add (dvd_mul_of_dvd_left hx (y ^ p)) (dvd_mul_of_dvd_right hy (f x ^ q)) using 1
    ring

lemma abelian_prime_nonzero {p : ℕ} (hp : Nat.Prime p) (σ : K ≃ₐ[ℚ] K)
    {x : K} (hx : x ≠ 0) (hnt : ¬ IsOfFinOrder x) : x ^ p ≠ σ x := by
  intro he
  have hpow (j : ℕ) : (σ ^ j) x = x ^ (p ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, ← he, ← pow_mul, pow_succ']
  have hf := hpow (orderOf σ)
  rw [pow_orderOf_eq_one, AlgEquiv.one_apply] at hf
  have hm : 1 < p ^ orderOf σ := one_lt_pow₀ hp.one_lt (orderOf_pos σ).ne'
  apply hnt
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ orderOf σ - 1, Nat.sub_pos_of_lt hm, ?_⟩
  apply mul_right_cancel₀ hx
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hm.le, ← hf]

lemma abelian_prime_transfer (v : FinitePlace K) (σ : K ≃ₐ[ℚ] K)
    (p q : ℕ) (x a b : K) (hab : x * b = a)
    (hb : v b * max (v x) 1 = 1)
    (ha1 : v (a ^ p - σ a ^ q) ≤ v p) (hb1 : v (b ^ p - σ b ^ q) ≤ v p) :
    v (x ^ p - σ x ^ q) ≤ v p * (max (v (x ^ p)) 1 * max (v (σ x ^ q)) 1) := by
  have hid : (x ^ p - σ x ^ q) * b ^ p =
      a ^ p - σ a ^ q + (-(b ^ p - σ b ^ q)) * σ x ^ q := by
    rw [← hab, map_mul, mul_pow, mul_pow]
    ring
  have h : v (x ^ p - σ x ^ q) * v b ^ p ≤ v p * max (v (σ x ^ q)) 1 := by
    rw [← map_pow v b p, ← map_mul, hid]
    apply (v.add_le ..).trans
    rw [map_mul, show v (-(b ^ p - σ b ^ q)) = v (b ^ p - σ b ^ q) from v.val.map_neg _]
    exact max_le (ha1.trans (le_mul_of_one_le_right (v.val.nonneg _) (le_max_right ..)))
      (mul_le_mul hb1 (le_max_left ..) (v.val.nonneg _) (v.val.nonneg _))
  have hh := mul_le_mul_of_nonneg_right h (pow_nonneg (show 0 ≤ max (v x) 1 from
    le_trans zero_le_one (le_max_right ..)) p)
  rw [mul_assoc, ← mul_pow, hb, one_pow, mul_one, mul_assoc, mul_comm (max (v (σ x ^ q)) 1),
    max_pow_of_nonneg (show 0 ≤ v x from v.val.nonneg x) zero_le_one, one_pow] at hh
  rw [map_pow v x]
  exact hh

lemma abelian_prime_bound {p : ℕ} (hp : 0 < p) {x y : K} (hd : x ≠ y)
    (hv : ∀ v : FinitePlace K, v (x - y) ≤ v p * (max (v x) 1 * max (v y) 1)) :
    (Module.finrank ℚ K : ℝ) * Real.log ((p:ℝ) / 2) ≤ logHeight₁ x + logHeight₁ y := by
  have hz : (x - y) / (p:K) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hd) (Nat.cast_ne_zero.mpr hp.ne')
  refine abelian_product_bound (by positivity) hz ?_ ?_
  · intro v
    rw [map_div₀, v.map_natCast, div_mul_div_comm, div_le_iff₀ (by positivity)]
    have ht : v (x - y) ≤ v x + v y := by
      rw [← v.norm_embedding_eq, ← v.norm_embedding_eq x, ← v.norm_embedding_eq y, map_sub]
      exact norm_sub_le ..
    obtain ⟨ha,hb⟩ := abelian_max_bound v.val x y
    simp only [InfinitePlace.coe_apply] at ht ⊢
    have hl := mul_le_mul_of_nonneg_left (ht.trans (add_le_add ha hb)) (Nat.cast_nonneg (α:=ℝ) p)
    linarith only [hl]
  · intro v
    rw [map_div₀, div_le_iff₀ (v.pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne')), mul_comm]
    exact hv v

theorem abelian_prime_frobenius {n p q : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    (hp : Nat.Prime p) (hq : q = 1 ∨ q = p) {ζ : K} (hz : IsPrimitiveRoot ζ n)
    (σ : K ≃ₐ[ℚ] K) (hs : ζ ^ p = σ ζ ^ q) {x : K} (hd : x ^ p ≠ σ x ^ q) :
    (Module.finrank ℚ K : ℝ) * Real.log ((p:ℝ)/2) ≤ ((p:ℝ) + q) * logHeight₁ x := by
  let f := RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom
  have he : hz.toInteger ^ p = f hz.toInteger ^ q := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_pow]
    exact hs
  have hv (v : FinitePlace K) (a : 𝓞 K) : v ((a : K)^p - σ a ^ q) ≤ v p := by
    obtain ⟨r,hr⟩ := abelian_prime_ring hp hq f _ (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hz) he a
    have hh := congrArg (algebraMap (𝓞 K) K) hr
    rw [map_sub, map_pow, map_pow, map_mul, map_natCast] at hh
    have hn : v (r : K) ≤ 1 := by
      rw [← v.norm_embedding_eq]
      exact FinitePlace.norm_le_one K _ _
    change v (algebraMap (𝓞 K) K a ^ p - algebraMap (𝓞 K) K (f a) ^ q) ≤ _
    rw [hh, map_mul]
    exact mul_le_of_le_one_right (v.val.nonneg _) hn
  have ht (v : FinitePlace K) : v (x ^ p - σ x ^ q) ≤
      v p * (max (v (x ^ p)) 1 * max (v (σ x ^ q)) 1) := by
    obtain ⟨a,b,hab,hb⟩ := abelian_local_denominator v (⊤ : IntermediateField ℚ K) ⟨x,by trivial⟩
    exact abelian_prime_transfer v σ p q x _ _ hab hb
      (hv v (algebraMap _ (𝓞 K) a)) (hv v (algebraMap _ (𝓞 K) b))
  have h := abelian_prime_bound hp.pos hd ht
  rw [logHeight₁_pow, logHeight₁_pow, abelian_height_conjugate, ← add_mul] at h
  exact h

theorem abelian_unramified_prime {n p : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    (hp : Nat.Prime p) (hc : ¬ p ∣ n) {x : K} (hx : x ≠ 0) (hnt : ¬ IsOfFinOrder x) :
    (Module.finrank ℚ K : ℝ) * Real.log ((p:ℝ)/2) ≤ ((p:ℝ)+1) * logHeight₁ x := by
  have := IsCyclotomicExtension.isGalois {n} ℚ K
  have hz := IsCyclotomicExtension.zeta_spec n ℚ K
  obtain ⟨σ,hσ⟩ := abelian_cyclotomic_action (NeZero.pos n) hz (hp.coprime_iff_not_dvd.mpr hc)
  have he := abelian_prime_frobenius hp (.inl rfl) hz σ
    (by rw [pow_one, hσ]) (x := x) (by rw [pow_one]; exact abelian_prime_nonzero hp σ hx hnt)
  simpa using he

#print axioms abelian_prime_power_sum
#print axioms abelian_prime_ring
#print axioms abelian_prime_nonzero
#print axioms abelian_prime_transfer
#print axioms abelian_prime_bound
#print axioms abelian_prime_frobenius
#print axioms abelian_unramified_prime

end EffectiveRothLehmerAndPisot

