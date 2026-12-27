module
public import QuarticAndSexticTwistsMordell.QstSexticClass
public import QuarticAndSexticTwistsMordell.QstSigns

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

/-- The same prime-power convention as the sign tables. -/
lemma sFree_powerFree {k : ℤ} (hk : PowerFree 6 k) : sFree k := by
  intro d hd
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
  have hp' : (p : ℤ) ∣ d := by rw [← Int.natAbs_dvd_natAbs]; exact hpd
  exact hk.2 p hp ((pow_dvd_pow_of_dvd hp' 6).trans hd)

lemma cubic_exponent_lt {k : ℤ} {p e : ℕ} (hk : PowerFree e k) (hp : p.Prime) :
    k.natAbs.factorization p < e := by
  by_contra! h
  apply hk.2 p hp
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hk.1)).mpr h

lemma cubic_n_lt {n p : ℕ} (hn : PowerFree 3 n) (hp : p.Prime) : n.factorization p < 3 := by
  simpa using cubic_exponent_lt hn hp

lemma cubic_v432 (p : ℕ) : Nat.factorization 432 p =
    (if p = 2 then 4 else 0) + (if p = 3 then 3 else 0) := by
  rw [show 432 = 2 ^ 4 * 3 ^ 3 by rfl, Nat.factorization_mul (by decide) (by decide),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp [eq_comm]

lemma cubic_scale_nonzero {n : ℕ} (hn : n ≠ 0) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) :
    k < 0 ∧ d ≠ 0 := by
  have h : k * d ^ 6 < 0 := by
    rw [he]
    exact mul_neg_of_neg_of_pos (by decide) (by positivity)
  constructor
  · by_contra! hk
    exact h.not_ge (mul_nonneg hk (by positivity))
  · rintro rfl
    norm_num at h

lemma cubic_scale_val {n : ℕ} (hn : n ≠ 0) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) (p : ℕ) :
    k.natAbs.factorization p + 6 * d.natAbs.factorization p =
      Nat.factorization 432 p + 2 * n.factorization p := by
  obtain ⟨hk, hd⟩ := cubic_scale_nonzero hn he
  have he' := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
    Int.natAbs_natCast, show (-432 : ℤ).natAbs = 432 by rfl] at he'
  have h := congrArg (fun a => Nat.factorization a p) he'
  rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hk.ne)
      (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hd)),
    Nat.factorization_mul (by decide) (pow_ne_zero _ hn),
    Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul] at h
  exact h

lemma cubic_scale_unique {n : ℕ} (hn : n ≠ 0) {k d k' d' : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) (hk : PowerFree 6 k)
    (he' : k' * d' ^ 6 = -432 * (n : ℤ) ^ 2) (hk' : PowerFree 6 k') : k = k' := by
  have h : k.natAbs = k'.natAbs := by
    apply Nat.eq_of_factorization_eq (Int.natAbs_ne_zero.mpr hk.1) (Int.natAbs_ne_zero.mpr hk'.1)
    intro p
    by_cases hp : Nat.Prime p
    · have h₁ := cubic_scale_val hn he p
      have h₂ := cubic_scale_val hn he' p
      have h₃ := cubic_exponent_lt hk hp
      have h₄ := cubic_exponent_lt hk' hp
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  have h₁ := (cubic_scale_nonzero hn he).1
  have h₂ := (cubic_scale_nonzero hn he').1
  omega

lemma cubic_free432 : PowerFree 6 (-432) := by
  refine ⟨by decide, fun p hp hd => ?_⟩
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at hd
  have h := (hp.pow_dvd_iff_le_factorization (by decide : 432 ≠ 0)).mp hd
  rw [cubic_v432] at h
  split_ifs at h <;> omega

lemma cubic_exceptional {n : ℕ} (hn : PowerFree 3 n) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) (hk : PowerFree 6 k) :
    k = -432 ↔ n = 1 := by
  have hn' : n ≠ 0 := by exact_mod_cast hn.1
  constructor
  · rintro rfl
    apply Nat.eq_of_factorization_eq hn' (by decide)
    intro p
    rw [Nat.factorization_one, Finsupp.zero_apply]
    by_cases hp : Nat.Prime p
    · have h := cubic_scale_val hn' he p
      rw [show (-432 : ℤ).natAbs = 432 by rfl] at h
      have h₁ := cubic_n_lt hn hp
      omega
    · exact Nat.factorization_eq_zero_of_not_prime _ hp
  · rintro rfl
    exact cubic_scale_unique hn' he hk (d' := 1) (by norm_num) cubic_free432

lemma cubic_cube {n : ℕ} (hn : PowerFree 3 n) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) (hk : PowerFree 6 k) :
    sCu k ↔ n = 2 := by
  have hn' : n ≠ 0 := by exact_mod_cast hn.1
  constructor
  · rintro ⟨m, hm⟩
    apply Nat.eq_of_factorization_eq hn' (by decide)
    intro p
    by_cases hp : Nat.Prime p
    · have h := cubic_scale_val hn' he p
      rw [hm, Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply,
        smul_eq_mul, cubic_v432] at h
      have h₁ := cubic_n_lt hn hp
      rw [Nat.prime_two.factorization, Finsupp.single_apply]
      split_ifs at * <;> omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  · rintro rfl
    have h := cubic_scale_unique hn' he hk (k' := -27) (d' := 2) (by norm_num)
      (small_free (by decide) (by decide))
    exact ⟨-3, by rw [h]; norm_num⟩

/-- The two exceptional positive cube-free parameters have different torsion. -/
theorem cubic_torsion {n : ℕ} (hn : PowerFree 3 n) {k d : ℤ}
    (he : k * d ^ 6 = -432 * (n : ℤ) ^ 2) (hk : PowerFree 6 k) :
    sIso k (if n = 1 then 3 else if n = 2 then 2 else 1) := by
  have hn' : n ≠ 0 := by exact_mod_cast hn.1
  have hk' := (cubic_scale_nonzero hn' he).1
  have hf := sFree_powerFree hk
  split
  · rename_i h
    exact (sThree_iff hk.1 hf).mpr (.inl ((cubic_exceptional hn he hk).mpr h))
  rename_i h₁
  split
  · rename_i h
    exact sCyclicCube hk.1 hf (by omega) ((cubic_cube hn he hk).mpr h)
  rename_i h₂
  apply sTrivial hk.1 hf (by omega) (fun h => h₁ ((cubic_exceptional hn he hk).mp h)) _
    (fun h => h₂ ((cubic_cube hn he hk).mp h))
  rintro ⟨m, hm⟩
  exact hk'.not_ge (hm.symm ▸ sq_nonneg m)

end QuarticAndSexticTwistsMordell

