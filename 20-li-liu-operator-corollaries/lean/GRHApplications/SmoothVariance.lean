module

public import GRHApplications.SmoothRamp
public import GRHApplications.ProgressionVariance

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications.Smooth
noncomputable section
open GRHPillars GRHPillars.Sharp Finset ArithmeticFunction Linnik
open scoped Classical

variable {q : ℕ} [NeZero q] {X x y : ℝ}

def deviation (q : ℕ) (X : ℝ) (z : ZMod q) : ℂ :=
  if IsUnit z then (∑ n ∈ Ioc 0 ⌊2*X⌋₊,
    if n.Prime ∧ (n : ZMod q) = z then (vonMangoldt n : ℂ) * weight X n else 0) -
    ((3*X/4:ℝ):ℂ) / q.totient else 0

theorem transform (χ : DirichletCharacter ℂ q) (X : ℝ) :
    ∑ z, deviation q X z * χ z =
      ((∑ n ∈ Ioc 0 ⌊2*X⌋₊, twist χ n * weight X n) -
        (if χ = 1 then (1:ℂ) else 0) * ((3*X/4 : ℝ) : ℂ)) -
      ∑ n ∈ Ioc 0 ⌊2*X⌋₊ with ¬n.Prime, twist χ n * weight X n := by
  let w (n : ℕ) (z : ZMod q) := if n.Prime ∧ (n:ZMod q) = z then
    (vonMangoldt n : ℂ) * weight X n else 0
  let c := ((3*X/4:ℝ):ℂ) / q.totient
  have he (z : ZMod q) : deviation q X z * χ z =
      (∑ n ∈ Ioc 0 ⌊2*X⌋₊, w n z * χ z) - c * (if IsUnit z then χ z else 0) := by
    rw [← sum_mul, deviation]
    by_cases h : IsUnit z
    · simp only [h, ↓reduceIte, sub_mul, w, c]
    · simp [h, χ.map_nonunit h]
  have hw (n : ℕ) : ∑ z, w n z * χ z =
      if n.Prime then twist χ n * weight X n else 0 := by
    by_cases h : n.Prime <;> simp [w, h, ite_mul, twist, mul_comm, mul_assoc]
  simp_rw [he]
  rw [sum_sub_distrib, sum_comm, ← mul_sum]
  unfold c
  rw [Ar.char_centre, sub_right_comm _ _ (∑ n ∈ Ioc 0 ⌊2*X⌋₊ with ¬n.Prime, twist χ n * weight X n),
    sum_filter, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [hw]
  by_cases h : n.Prime <;> simp [h]

theorem transform_bound (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (hq : (q:ℝ) ≤ X) :
    ‖∑ z, deviation q X z * χ z‖ ≤ 10^18 * Real.sqrt X * L X := by
  have h0 : 0 < X := by linarith
  have hl : 0 < L X := zero_lt_one.trans_le (one_L hX)
  have hb : ‖∑ n ∈ Ioc 0 ⌊2*X⌋₊ with ¬n.Prime, twist χ n * weight X n‖ ≤
      2 * (2 * Real.sqrt (2*X) * Real.log (2*X)) := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (Chebyshev.psi_sub_theta_le (by linarith : 1 ≤ 2*X)) (by norm_num : (0:ℝ) ≤ 2)))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, mul_sum]
    refine sum_le_sum fun n _ => ?_
    have hw : ‖weight X n‖ ≤ 2 := (norm_sub_le _ _).trans (by
      linarith [ramp_norm X n h0, ramp_norm (X/2) n (by positivity)])
    rw [twist, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg, mul_comm 2]
    exact mul_le_mul (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _))
      hw (norm_nonneg _) vonMangoldt_nonneg
  have hs : Real.sqrt (2*X) ≤ 2*Real.sqrt X := by
    rw [Real.sqrt_mul (by norm_num)]
    gcongr
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hlog : Real.log (2*X) ≤ L X := Real.log_le_log (by positivity) (by linarith)
  have hh : 0 ≤ Real.log (2*X) := Real.log_nonneg (by linarith)
  rw [transform]
  refine (norm_sub_le _ _).trans ((add_le_add (weight_bound hg χ hX hq) hb).trans ?_)
  calc
    _ ≤ 2 * 10^17 * Real.sqrt X * L X + 2 * (2 * (2*Real.sqrt X) * L X) := by gcongr
    _ ≤ _ := by linarith only [show 0 ≤ Real.sqrt X * L X by positivity]

theorem variance (hg : PrimitiveGRH) (hX : 8 ≤ X) (hq : (q:ℝ) ≤ X) :
    ∑ a ∈ range q, ‖deviation q X a‖^2 ≤ 10^36 * X * L X ^ 2 := by
  have hsup : ∀ z, deviation q X z ≠ 0 → IsUnit z := by
    intro z h
    by_contra hn
    exact h (by simp [deviation, hn])
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [Ar.sum_range_zmod (q := q) (fun z => ‖deviation q X z‖^2)]
  apply le_of_mul_le_mul_left _ ht
  rw [← Ar.mul_energy _ hsup]
  refine (sum_le_card_nsmul _ _ ((10^18 * Real.sqrt X * L X)^2)
    (fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (transform_bound hg χ hX hq) 2)).trans ?_
  rw [card_univ, Fintype.card_eq_nat_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
  exact le_of_eq (by ring)

omit [NeZero q] in
/-- No primes on (x,y] means that all the prime terms vanish, since
the two ramps coincide up to X/2 and the upper support is at most 2X. -/
theorem absent (hX : 8 ≤ X) (hx : x ≤ X/2) (hy : 2*X ≤ y) {a : ℕ}
    (ha : a ∈ missing q x y) :
    ‖deviation q X a‖ = (3*X/4) / q.totient := by
  obtain ⟨_, hc, hn⟩ := mem_filter.mp ha
  have h0 : 0 < X := by linarith
  rw [deviation, ite_eq_left ((ZMod.isUnit_iff_coprime a q).mpr hc)]
  rw [sum_eq_zero, zero_sub, norm_neg, norm_div, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  intro n h
  split
  · next he =>
    have ht : (n:ℝ) ≤ x := le_of_not_gt fun hl =>
      hn ⟨n, he.1, (ZMod.natCast_eq_natCast_iff' _ _ _).mp he.2, hl,
        (Nat.cast_le.mpr (mem_Ioc.mp h).2).trans ((Nat.floor_le (by positivity)).trans hy)⟩
    rw [weight, ramp_one (by linarith) h0, ramp_one (ht.trans hx) (by positivity), sub_self,
      mul_zero]
  · rfl

theorem missing_mass (hg : PrimitiveGRH) (hX : 8 ≤ X) (hq : (q:ℝ) ≤ X)
    (hx : x ≤ X/2) (hy : 2*X ≤ y) :
    ((missing q x y).card : ℝ) * X ≤ 10^37 * L X^2 * (q.totient : ℝ)^2 := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have h0 : 0 < X := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < (3/4:ℝ)^2 * X by positivity)
  calc
    _ = (∑ a ∈ missing q x y, ‖deviation q X a‖^2) * (q.totient:ℝ)^2 := by
      rw [sum_congr rfl (fun a ha => congrArg (fun t : ℝ => t^2) (absent hX hx hy ha)),
        sum_const, nsmul_eq_mul]
      field_simp
    _ ≤ 10^36 * X * L X^2 * (q.totient:ℝ)^2 :=
      mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
          (variance hg hX hq)) (sq_nonneg _)
    _ ≤ _ := by linarith only [show 0 ≤ X * L X ^ 2 * (q.totient:ℝ)^2 by positivity]

end
end GRHApplications.Smooth
