module

public import EffectiveMordellLangAndChabauty.ZagierReduction
public import EffectiveMordellLangAndChabauty.ZagierDichotomy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

open NumberField Real

variable {ι : Type} {K : Type*} [Field K] [NumberField K]

theorem placeHeight_support (x : K) :
    ∃ S : Finset (FinitePlace K), ∀ F : Finset (FinitePlace K), S ⊆ F →
      placeSum F (fun v ↦ log (max (v x) 1)) = Height.logHeight₁ x := by
  classical
  rcases eq_or_ne x 0 with h | h
  · exact ⟨∅, fun F _ ↦ by simp [h, placeSum]⟩
  have hfin : {v : FinitePlace K | v x ≠ 1}.Finite := FinitePlace.hasFiniteMulSupport h
  refine ⟨hfin.toFinset, fun F hF ↦ placeSum_height fun v hv ↦ ?_⟩
  by_contra hn
  exact hv (hF (hfin.mem_toFinset.mpr hn))

omit [NumberField K] in
theorem primeLocalLog (v : AbsoluteValue K ℝ) (x y z : K) (hz : z ≠ 0)
    (N : ℕ) {c : ℝ} (hc : 0 < c)
    (h : c * v z ≤ (max (v x) 1 * max (v y) 1) ^ N) :
    log c ≤ N * (log (max (v x) 1) + log (max (v y) 1)) - log (v z) := by
  have h0 := (v.pos_iff.mpr hz)
  have ht := log_le_log (mul_pos hc h0) h
  rw [log_mul hc.ne' h0.ne', log_pow, log_mul (lt_max_of_lt_right zero_lt_one).ne'
    (lt_max_of_lt_right zero_lt_one).ne'] at ht
  exact le_sub_iff_add_le.mpr ht

theorem primeGlobalLog (x y z : K) (hz : z ≠ 0) (N : ℕ)
    (hi : ∀ v : InfinitePlace K, 2 * v z ≤ (max (v x) 1 * max (v y) 1) ^ N)
    (hf : ∀ v : FinitePlace K, v z ≤ (max (v x) 1 * max (v y) 1) ^ N) :
    log 2 ≤ N * (weilLog x + weilLog y) := by
  classical
  obtain ⟨X, hX⟩ := placeHeight_support x
  obtain ⟨Y, hY⟩ := placeHeight_support y
  have hs : {v : FinitePlace K | v z ≠ 1}.Finite := FinitePlace.hasFiniteMulSupport hz
  let F := X ∪ Y ∪ hs.toFinset
  have hF : ∀ v : FinitePlace K, v ∉ F → v z = 1 := by
    intro v hv
    by_contra hn
    exact hv (Finset.mem_union_right _ (hs.mem_toFinset.mpr hn))
  let f : AbsoluteValue K ℝ → ℝ :=
    (N : ℝ) • ((fun v ↦ log (max (v x) 1)) + (fun v ↦ log (max (v y) 1))) -
      (fun v ↦ log (v z))
  have h : (Module.finrank ℚ K : ℝ) * log 2 ≤ placeSum F f := by
    refine placeSum_lower (fun v ↦ primeLocalLog v.val x y z hz N zero_lt_two (hi v)) ?_
    intro v
    have he := primeLocalLog v.val x y z hz N zero_lt_one (by rw [one_mul]; exact hf v)
    rw [log_one] at he
    exact he
  dsimp only [f] at h
  have hXF : X ⊆ F := (Finset.subset_union_left.trans Finset.subset_union_left)
  have hYF : Y ⊆ F := (Finset.subset_union_right.trans Finset.subset_union_left)
  rw [map_sub, map_smul, map_add, hX F hXF, hY F hYF, placeSum_log hz hF,
    sub_zero, smul_eq_mul] at h
  have hd : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast (totalWeight_eq_finrank K) ▸ totalWeight_pos K
  rw [weilLog, weilLog, ← add_div, ← mul_div_assoc, le_div_iff₀ hd, mul_comm]
  exact h

/-- A prime power substitution preserves a zero of sufficiently small height. -/
theorem primePowerTransport {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (c : ι → ℤ) (a b : ι → ℕ) (D L : ℕ)
    (ha : ∀ i ∈ s, a i ≤ D) (hb : ∀ i ∈ s, b i ≤ D)
    (hc : ∑ i ∈ s, (c i).natAbs ≤ L) (hL : 2*L ≤ p)
    (x y : K) (h : ∑ i ∈ s, (c i : K) * x ^ a i * y ^ b i = 0)
    (hh : ((D*p : ℕ) : ℝ) * (weilLog x + weilLog y) < log 2) :
    ∑ i ∈ s, (c i : K) * (x ^ p) ^ a i * (y ^ p) ^ b i = 0 := by
  by_contra hn
  exact (not_le.mpr hh) (primeGlobalLog x y _
    (div_ne_zero hn (Nat.cast_ne_zero.mpr hp.ne_zero)) (D*p)
    (primeInfiniteBound hp s c a b D L ha hb hc hL x y)
    (primeFiniteBound hp s c a b D ha hb x y h))

theorem roughExponentTransport (s : Finset ι) (c : ι → ℤ) (a b : ι → ℕ) (D L : ℕ)
    (ha : ∀ i ∈ s, a i ≤ D) (hb : ∀ i ∈ s, b i ≤ D)
    (hc : ∑ i ∈ s, (c i).natAbs ≤ L)
    (x y : K) (h : ∑ i ∈ s, (c i : K) * x ^ a i * y ^ b i = 0) (n : ℕ)
    (hn : 0 < n) (hr : ∀ p : ℕ, p.Prime → p ∣ n → 2*L ≤ p)
    (hh : ((D*n : ℕ) : ℝ) * (weilLog x + weilLog y) < log 2) :
    ∑ i ∈ s, (c i : K) * (x ^ n) ^ a i * (y ^ n) ^ b i = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | h1
    · simpa only [pow_one] using h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    have ht := Nat.div_lt_self hn hp.one_lt
    have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have he := Nat.div_mul_cancel hd
    have hv : n / p ∣ n := ⟨p, he.symm⟩
    have hl : ((D * (n / p) : ℕ) : ℝ) * (weilLog x + weilLog y) < log 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_left D ht.le))
        (add_nonneg (weilLog_nonneg x) (weilLog_nonneg y))) hh
    have hw := ih (n / p) ht hq (fun q hpq hdq ↦ hr q hpq (hdq.trans hv)) hl
    have hh' : ((D*p : ℕ) : ℝ) * (weilLog (x ^ (n/p)) + weilLog (y ^ (n/p))) < log 2 := by
      rw [weilLog_pow, weilLog_pow, ← mul_add, ← mul_assoc, ← Nat.cast_mul,
        Nat.mul_assoc, Nat.mul_comm p, he]
      exact hh
    have hi := primePowerTransport hp s c a b D L ha hb hc (hr p hp hd) _ _ hw hh'
    simpa only [← pow_mul, he] using hi

/-- A full arithmetic progression of zeros. Every prime dividing any of the
exponents is larger than twice the coefficient sum. -/
theorem tiny_orbit (s : Finset ι) (c : ι → ℤ) (a b : ι → ℕ) (D L : ℕ)
    (ha : ∀ i ∈ s, a i ≤ D) (hb : ∀ i ∈ s, b i ≤ D)
    (hc : ∑ i ∈ s, (c i).natAbs ≤ L)
    (x y : K) (h : ∑ i ∈ s, (c i : K) * x ^ a i * y ^ b i = 0)
    (hh : ((D : ℝ) * (1 + s.card * (2 * L).factorial : ℕ)) * (weilLog x + weilLog y) < log 2)
    (j : ℕ) (hj : j ≤ s.card) :
    ∑ i ∈ s, (c i : K) * (x ^ (1 + j * (2 * L).factorial)) ^ a i *
      (y ^ (1 + j * (2 * L).factorial)) ^ b i = 0 := by
  refine roughExponentTransport s c a b D L ha hb hc x y h _ (by positivity) ?_ ?_
  · intro p hp hd
    by_contra! hlt
    have hd' := Nat.dvd_factorial hp.pos hlt.le
    exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hd' j)).mp hd)
  · rw [Nat.cast_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _))
        (Nat.cast_nonneg D))
      (add_nonneg (weilLog_nonneg x) (weilLog_nonneg y))) hh

#print axioms placeHeight_support
#print axioms primeLocalLog
#print axioms primeGlobalLog
#print axioms primePowerTransport
#print axioms roughExponentTransport
#print axioms tiny_orbit

end EffectiveMordellLangAndChabauty
