import Mathlib
import OddCoveringSystemsDistortion.CoverCounting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

/-- Multiplying the summand by X − y updates the moments by a first difference. -/
def shiftedMoment {K : Type*} [Field K] (xs ys : List K) (k : ℕ) : K :=
  (xs.map fun x => ((ys.map (fun y => x - y)).prod * x ^ k)).sum

theorem shiftedMoment_cons {K : Type*} [Field K] (xs ys : List K) (y : K) (k : ℕ) :
    shiftedMoment xs (y :: ys) k =
      shiftedMoment xs ys (k + 1) + (-y) * shiftedMoment xs ys k := by
  unfold shiftedMoment
  rw [← List.sum_map_mul_left, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [List.map_cons, List.prod_cons, pow_succ]
  ring

theorem shiftedMoment_vanishing {K : Type*} [Field K] (xs : List K) (b : ℕ)
    (hv : ∀ i, 0 < i → i ≤ b → (xs.map (fun x => x ^ i)).sum = 0)
    (ys : List K) (k : ℕ) (hk : k + ys.length ≤ b) :
    shiftedMoment xs ys k =
      (ys.map (fun y => -y)).prod * (xs.map (fun x => x ^ k)).sum := by
  induction ys generalizing k with
  | nil => simp [shiftedMoment]
  | cons y ys ih =>
    rw [List.length_cons] at hk
    rw [shiftedMoment_cons, ih (k + 1) (by omega), hv (k + 1) (by omega) (by omega),
      ih k (by omega), mul_zero, zero_add, List.map_cons, List.prod_cons, mul_assoc]

/-- A nonempty list of r nonzero field elements has a nonvanishing power sum
    among the first r powers. Multiplicities are allowed. -/
theorem short_power_sum {K : Type*} [Field K] [CharZero K] (xs : List K)
    (hn : 0 < xs.length) (hz : ∀ x ∈ xs, x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ xs.length ∧ (xs.map (fun x => x ^ k)).sum ≠ 0 := by
  by_contra! h
  have he := shiftedMoment_vanishing xs xs.length h xs 0 (by simp)
  have h0 : shiftedMoment xs xs 0 = 0 := by
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact mul_eq_zero_of_left (List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, sub_self x⟩)) _
  have hp : (xs.map (fun y => -y)).prod ≠ 0 := by
    intro hh
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hh)
    exact hz x hx (neg_eq_zero.mp heq)
  have hq : (xs.map (fun x => x ^ 0)).sum ≠ 0 := by
    simp [List.map_const', hn.ne']
  exact mul_ne_zero hp hq (he.symm.trans h0)

/-- Use the reduced residues as exponents for a fixed modulus M. -/
def modulusPhases {K : Type*} [Field K] (z : K) (M : ℕ) (L : List Class) : List K :=
  (L.filter (fun c => c.2 == M)).map (fun c => z ^ (c.1 % M))

theorem modulusPhases_length {K : Type*} [Field K] (z : K) (M : ℕ) (L : List Class) :
    (modulusPhases z M L).length = (L.map Prod.snd).count M := by
  rw [modulusPhases, List.length_map, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter]
  rfl

theorem modulusPhases_ne_zero {K : Type*} [Field K] {z : K} (hz : z ≠ 0)
    (M : ℕ) (L : List Class) : ∀ x ∈ modulusPhases z M L, x ≠ 0 := by
  intro x hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  exact pow_ne_zero _ hz

theorem classMoment_of_dvd {K : Type*} [Field K] {z : K} {M Q : ℕ} {c : Class}
    (hz : IsPrimitiveRoot z M) (hm : 0 < c.2) (hd : c.2 ∣ Q) (hc : c.2 = M) :
    classMoment z Q c = (↑(Q / M) : K) * z ^ (c.1 % M) := by
  rw [classMoment_formula _ hm hd, hc, hz.pow_eq_one]
  simp [mul_comm]

theorem classMoment_of_not_dvd {K : Type*} [Field K] {z : K} {M Q : ℕ} {c : Class}
    (hz : IsPrimitiveRoot z M) (hm : 0 < c.2) (hd : c.2 ∣ Q) (hQ : M ∣ Q) (hc : ¬M ∣ c.2) :
    classMoment z Q c = 0 := by
  have hw : z ^ c.2 ≠ 1 := mt (hz.pow_eq_one_iff_dvd _).mp hc
  rw [classMoment_formula _ hm hd, geom_sum_eq hw, ← pow_mul, Nat.mul_div_cancel' hd,
    (hz.pow_eq_one_iff_dvd Q).mpr hQ, sub_self, zero_div, mul_zero]

/-- With M maximal in divisibility order, only its own terms survive the transform. -/
theorem extract_maximal_modulus {K : Type*} [Field K] {z : K} {M Q : ℕ}
    (hz : IsPrimitiveRoot z M) (hQ : M ∣ Q) {L : List Class}
    (hp : Proper L) (hd : ∀ c ∈ L, c.2 ∣ Q) (hm : ∀ c ∈ L, M ∣ c.2 → c.2 = M) :
    (L.map (classMoment z Q)).sum = (↑(Q / M) : K) * (modulusPhases z M L).sum := by
  induction L with
  | nil => simp [modulusPhases]
  | cons c L ih =>
    have ht : Proper L := fun d h => hp d (List.mem_cons_of_mem _ h)
    have hdt : ∀ d ∈ L, d.2 ∣ Q := fun d h => hd d (List.mem_cons_of_mem _ h)
    have hmt : ∀ d ∈ L, M ∣ d.2 → d.2 = M := fun d h => hm d (List.mem_cons_of_mem _ h)
    have hc : 0 < c.2 := lt_of_lt_of_le (by decide) (hp c List.mem_cons_self)
    have hdc := hd c List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih ht hdt hmt]
    by_cases hs : c.2 = M
    · rw [classMoment_of_dvd hz hc hdc hs]
      simp [modulusPhases, hs, mul_add]
    · have hn : ¬ M ∣ c.2 := mt (hm c List.mem_cons_self) hs
      rw [classMoment_of_not_dvd hz hc hdc hQ hn, zero_add]
      simp [modulusPhases, hs]

theorem phases_power {K : Type*} [Field K] (z : K) (M : ℕ) (L : List Class) (i : ℕ) :
    ((modulusPhases z M L).map (fun x => x ^ i)) = modulusPhases (z ^ i) M L := by
  unfold modulusPhases
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, ← pow_mul, Nat.mul_comm i]

theorem phases_zero_of_constant {K : Type*} [Field K] [CharZero K] {z : K} {M : ℕ}
    (hz : IsPrimitiveRoot z M) (hM : 1 < M) {L : List Class} (hp : Proper L)
    (hd : M ∣ period L) (hm : ∀ c ∈ L, M ∣ c.2 → c.2 = M)
    {k : ℕ} (h : ∀ n, classCount L n = k) : (modulusPhases z M L).sum = 0 := by
  have ht : (↑(period L / M) : K) ≠ 0 := by
    have hpM : 0 < M := lt_trans Nat.one_pos hM
    exact Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (period_pos hp) hd) hpM).ne'
  apply (mul_eq_zero_iff_left ht).mp
  rw [← extract_maximal_modulus hz hd hp (fun _ hc => modulus_dvd_period hc) hm,
    classMoment_sum]
  simp_rw [h]
  rw [← Finset.sum_mul, geom_sum_eq (hz.ne_one hM),
    (hz.pow_eq_one_iff_dvd _).mpr hd, sub_self, zero_div, zero_mul]

theorem member_modulus_facts {L : List Class} (hp : Proper L) {M : ℕ}
    (h : M ∈ L.map Prod.snd) : 1 < M ∧ M ∣ period L := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  exact ⟨hp c hc, modulus_dvd_period hc⟩

theorem phases_norm_singleton {L : List Class} {M : ℕ} (z : ℂ) (hz : ‖z‖ = 1)
    (h : (L.map Prod.snd).count M = 1) : ‖(modulusPhases z M L).sum‖ = 1 := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp ((modulusPhases_length z M L).trans h)
  have hm : x ∈ modulusPhases z M L := hx.symm ▸ List.mem_singleton.mpr rfl
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
  rw [hx, List.sum_singleton, norm_pow, hz, one_pow]

theorem classCount_transform {L : List Class} (hp : Proper L) {M : ℕ} {z : ℂ}
    (hz : IsPrimitiveRoot z M) (hm : ∀ c ∈ L, M ∣ c.2 → c.2 = M)
    (hs : (L.map Prod.snd).count M = 1) (b : ℂ) :
    ‖∑ n ∈ Finset.range (period L), z ^ n * ((classCount L n : ℂ) - b)‖ =
      (period L : ℝ) / M := by
  have hin : M ∈ L.map Prod.snd := List.count_pos_iff.mp (by omega)
  obtain ⟨hM, hd⟩ := member_modulus_facts hp hin
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by omega)
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, geom_sum_eq (hz.ne_one hM),
    (hz.pow_eq_one_iff_dvd _).mpr hd, sub_self, zero_div, zero_mul, sub_zero,
    ← classMoment_sum, extract_maximal_modulus hz hd hp (fun _ h => modulus_dvd_period h) hm,
    norm_mul, phases_norm_singleton _ hnorm hs, mul_one, Complex.norm_natCast,
    Nat.cast_div_charZero hd]

theorem deviations_bound {L : List Class} (hp : Proper L) {M : ℕ}
    (hm : ∀ c ∈ L, M ∣ c.2 → c.2 = M) (hs : (L.map Prod.snd).count M = 1)
    (k : ℕ) :
    (period L : ℚ) / M ≤
      ∑ n ∈ Finset.range (period L), |(classCount L n : ℚ) - (k : ℚ)| := by
  have hin : M ∈ L.map Prod.snd := List.count_pos_iff.mp (by omega)
  have hM := (member_modulus_facts hp hin).1
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z M :=
    ⟨_, Complex.isPrimitiveRoot_exp M (by omega)⟩
  have hu := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by omega)
  have h : (period L : ℝ) / M ≤
      ∑ n ∈ Finset.range (period L), |(classCount L n : ℝ) - (k : ℝ)| := by
    rw [← classCount_transform hp hz hm hs (k : ℂ)]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun n _ => ?_
    rw [norm_mul, norm_pow, hu, one_pow, one_mul]
    rw [← Complex.ofReal_natCast (classCount L n), ← Complex.ofReal_natCast k,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_sum, Rat.cast_abs, Rat.cast_sub] using h

theorem unique_maximal_modulus {L : List Class} (hp : Proper L) (hd : Distinct L)
    {M : ℕ} (hM : M ∈ L.map Prod.snd)
    (hm : ∀ c ∈ L, M ∣ c.2 → c.2 = M) (k : ℕ) :
    (period L : ℚ) / M ≤
      ∑ n ∈ Finset.range (period L), |(classCount L n : ℚ) - (k : ℚ)| := by
  have h1 := List.count_pos_iff.mpr hM
  have h2 := List.nodup_iff_count_le_one.mp hd M
  exact deviations_bound hp hm (by omega) k

/-- Newman–Znám for a constant covering multiplicity, at any modulus maximal
    under divisibility. -/
theorem znam_minFac {L : List Class} (hp : Proper L) {k M : ℕ}
    (h : ∀ n, classCount L n = k) (hin : M ∈ L.map Prod.snd)
    (hm : ∀ c ∈ L, M ∣ c.2 → c.2 = M) :
    M.minFac ≤ (L.map Prod.snd).count M := by
  obtain ⟨hM, hd⟩ := member_modulus_facts hp hin
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z M :=
    ⟨_, Complex.isPrimitiveRoot_exp M (by omega)⟩
  have hlen : 0 < (modulusPhases z M L).length := by
    rw [modulusPhases_length]
    exact List.count_pos_iff.mpr hin
  have hn := modulusPhases_ne_zero (hz.ne_zero (by omega)) M L
  obtain ⟨i, hi, hi', hsum⟩ := short_power_sum _ hlen hn
  rw [modulusPhases_length] at hi'
  rw [phases_power] at hsum
  by_contra! hlt
  have hcop := Nat.coprime_of_lt_minFac hi.ne' (lt_of_le_of_lt hi' hlt)
  exact hsum (phases_zero_of_constant (hz.pow_of_coprime i hcop.symm) hM hp hd hm h)

theorem maximal_of_largest {L : List Class} (hp : Proper L) {M : ℕ}
    (hM : (L.map Prod.snd).max? = some M) :
    ∀ c ∈ L, M ∣ c.2 → c.2 = M := by
  intro c hc hd
  have hle : c.2 ≤ M :=
    (List.max?_eq_some_iff.mp hM).2 _ (List.mem_map_of_mem hc)
  exact le_antisymm hle (Nat.le_of_dvd (lt_of_lt_of_le (by decide) (hp c hc)) hd)

theorem largest_modulus_exists {L : List Class} (h : Covers L) :
    ∃ M, (L.map Prod.snd).max? = some M := by
  obtain ⟨c, hc, _⟩ := h 0
  have hn : L.map Prod.snd ≠ [] := by
    simpa only [Ne, List.map_eq_nil_iff] using List.ne_nil_of_mem hc
  exact ⟨_, List.max?_eq_some_max hn⟩

theorem largest_modulus_repeated {L : List Class} (hp : Proper L) (he : ExactCover L) :
    ∃ M, (L.map Prod.snd).max? = some M ∧ 2 ≤ (L.map Prod.snd).count M := by
  obtain ⟨M, hM⟩ := largest_modulus_exists ((exactCover_iff L).mp he).1
  have hin := (List.max?_eq_some_iff.mp hM).1
  have hmin := (Nat.minFac_prime (member_modulus_facts hp hin).1.ne').two_le
  exact ⟨M, hM, hmin.trans (znam_minFac hp he hin (maximal_of_largest hp hM))⟩

theorem no_exact_distinct {L : List Class} (hp : Proper L) (hd : Distinct L) :
    ¬ExactCover L := by
  intro he
  obtain ⟨M, _, hh⟩ := largest_modulus_repeated hp he
  exact (by decide : ¬2 ≤ 1) (hh.trans (List.nodup_iff_count_le_one.mp hd M))

theorem distinct_cover_reciprocalSum {L : List Class} (hp : Proper L)
    (hd : Distinct L) (h : Covers L) : 1 < reciprocalSum L :=
  lt_of_le_of_ne (one_le_reciprocalSum hp h)
    (fun he => no_exact_distinct hp hd (exactCover_of_sum_one hp h he.symm))

theorem disjoint_distinct_reciprocalSum {L : List Class} (hp : Proper L)
    (hd : Distinct L) (h : DisjointClasses L) : reciprocalSum L < 1 := by
  have hle := reciprocalSum_upper hp (k := 1) h
  have hn : reciprocalSum L ≠ ((1 : ℕ) : ℚ) := fun he =>
    no_exact_distinct hp hd (constantCount_of_upper hp h he)
  simpa using lt_of_le_of_ne hle hn

/-- A quantitative reciprocal gap at any modulus maximal under divisibility. -/
theorem reciprocalSum_gap {L : List Class} (hp : Proper L) (hd : Distinct L)
    (h : Covers L) {M : ℕ} (hin : M ∈ L.map Prod.snd)
    (hm : ∀ c ∈ L, M ∣ c.2 → c.2 = M) :
    1 + 1 / (M : ℚ) ≤ reciprocalSum L := by
  have hdev := unique_maximal_modulus hp hd hin hm 1
  have haux (n : ℕ) : |(classCount L n : ℚ) - ((1 : ℕ) : ℚ)| =
      (classCount L n : ℚ) - 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ((covers_iff_count L).mp h n))),
      Nat.cast_one]
  simp_rw [haux] at hdev
  rw [Finset.sum_sub_distrib, total_classCount hp (fun _ hc => modulus_dvd_period hc),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hdev
  have hQ : (0 : ℚ) < period L := by exact_mod_cast period_pos hp
  apply le_of_mul_le_mul_left _ hQ
  rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
  exact (add_comm _ _).le.trans (le_sub_iff_add_le.mp hdev)

theorem largest_modulus_gap {L : List Class} (hp : Proper L) (hd : Distinct L)
    (h : Covers L) {M : ℕ} (hM : (L.map Prod.snd).max? = some M) :
    1 + 1 / (M : ℚ) ≤ reciprocalSum L :=
  reciprocalSum_gap hp hd h (List.max?_eq_some_iff.mp hM).1 (maximal_of_largest hp hM)

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.shiftedMoment_cons
#print axioms OddCoveringSystemsDistortion.shiftedMoment_vanishing
#print axioms OddCoveringSystemsDistortion.short_power_sum
#print axioms OddCoveringSystemsDistortion.modulusPhases_length
#print axioms OddCoveringSystemsDistortion.modulusPhases_ne_zero
#print axioms OddCoveringSystemsDistortion.classMoment_of_dvd
#print axioms OddCoveringSystemsDistortion.classMoment_of_not_dvd
#print axioms OddCoveringSystemsDistortion.extract_maximal_modulus
#print axioms OddCoveringSystemsDistortion.phases_power
#print axioms OddCoveringSystemsDistortion.phases_zero_of_constant
#print axioms OddCoveringSystemsDistortion.member_modulus_facts
#print axioms OddCoveringSystemsDistortion.phases_norm_singleton
#print axioms OddCoveringSystemsDistortion.classCount_transform
#print axioms OddCoveringSystemsDistortion.deviations_bound
#print axioms OddCoveringSystemsDistortion.unique_maximal_modulus
#print axioms OddCoveringSystemsDistortion.znam_minFac
#print axioms OddCoveringSystemsDistortion.maximal_of_largest
#print axioms OddCoveringSystemsDistortion.largest_modulus_exists
#print axioms OddCoveringSystemsDistortion.largest_modulus_repeated
#print axioms OddCoveringSystemsDistortion.no_exact_distinct
#print axioms OddCoveringSystemsDistortion.distinct_cover_reciprocalSum
#print axioms OddCoveringSystemsDistortion.disjoint_distinct_reciprocalSum
#print axioms OddCoveringSystemsDistortion.reciprocalSum_gap
#print axioms OddCoveringSystemsDistortion.largest_modulus_gap
