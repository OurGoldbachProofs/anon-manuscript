module

public import GRHApplications.Linnik
public import GRHPillars.ArParseval

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications.Linnik
noncomputable section
open GRHPillars Finset

open ArithmeticFunction
open scoped Classical
variable {q : ℕ}

/-- Center the actual prime weights, supported on units modulo q. -/
def fluctuation (q l u : ℕ) (z : ZMod q) : ℂ :=
  if IsUnit z then (∑ n ∈ Ioc l u,
    if n.Prime ∧ (n : ZMod q) = z then (vonMangoldt n : ℂ) else 0) -
    ((u:ℂ)-l) / q.totient else 0

theorem fluctuation_transform [NeZero q] (χ : DirichletCharacter ℂ q) {l u : ℕ} (hl : l ≤ u) :
    ∑ z, fluctuation q l u z * χ z =
      (∑ n ∈ Ioc l u, charCoeff χ n) -
      ∑ n ∈ Ioc l u with ¬n.Prime, χ n * (vonMangoldt n : ℂ) := by
  let w (n : ℕ) (z : ZMod q) := if n.Prime ∧ (n:ZMod q) = z then (vonMangoldt n : ℂ) else 0
  let c := ((u:ℂ)-l) / q.totient
  have he (z : ZMod q) : fluctuation q l u z * χ z =
      (∑ n ∈ Ioc l u, w n z * χ z) - c * (if IsUnit z then χ z else 0) := by
    rw [← sum_mul, fluctuation]
    by_cases h : IsUnit z
    · simp only [h, ↓reduceIte, sub_mul, w, c]
    · simp [h, χ.map_nonunit h]
  have hw (n : ℕ) : ∑ z, w n z * χ z =
      if n.Prime then χ n * (vonMangoldt n : ℂ) else 0 := by
    by_cases h : n.Prime <;> simp [w, h, ite_mul, mul_comm]
  simp_rw [he]
  rw [sum_sub_distrib, sum_comm, ← mul_sum]
  unfold c
  rw [Ar.char_centre]
  simp_rw [hw]
  simp only [charCoeff, sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul,
    Nat.cast_sub hl, sum_filter]
  rw [sub_right_comm, ← sum_sub_distrib]
  rw [mul_comm (if χ = 1 then (1:ℂ) else 0)]
  congr 1
  · refine sum_congr rfl fun n _ => ?_
    by_cases h : n.Prime <;> simp [h]
  · by_cases h : χ = 1 <;> simp [h]

theorem fluctuation_bound [NeZero q] (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    {l u : ℕ} (hl : l ≤ u) (hu : 4 ≤ u) (hq : q ≤ u) :
    ‖∑ z, fluctuation q l u z * χ z‖ ≤
      10^18 * Real.sqrt u * Real.log (3 * (u:ℝ))^2 := by
  have hu' : (4:ℝ) ≤ u := by exact_mod_cast hu
  have he : Ioc l u = Icc 1 u \ Icc 1 l := by
    ext n
    simp only [mem_Ioc, mem_sdiff, mem_Icc]
    omega
  have ha : ‖∑ n ∈ Ioc l u, charCoeff χ n‖ ≤
      2 * (psiConstant * Real.sqrt u * Real.log (3 * (u:ℝ))^2) := by
    rw [he, sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hl), two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (character_bound hg u q u hu hq le_rfl χ)
      (character_bound hg u q l hu hq hl χ))
  have hb : ‖∑ n ∈ Ioc l u with ¬n.Prime, χ n * (vonMangoldt n : ℂ)‖ ≤
      2 * Real.sqrt u * Real.log u := by
    refine (norm_sum_le _ _).trans (le_trans ?_
      (Chebyshev.psi_sub_theta_le (by linarith : (1:ℝ) ≤ u)))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
      (Ioc_subset_Ioc (Nat.zero_le l) le_rfl)) (fun _ _ _ => vonMangoldt_nonneg))
    refine sum_le_sum fun n _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
  have hlog : Real.log u ≤ Real.log (3 * (u:ℝ))^2 :=
    (Real.log_le_log (by positivity) (by linarith : (u:ℝ) ≤ 3 * u)).trans
      (le_self_pow₀ (one_le_log (by linarith)) (by decide))
  rw [fluctuation_transform χ hl]
  refine (norm_sub_le _ _).trans ((add_le_add ha hb).trans ?_)
  calc
    _ ≤ 2 * (10^17 * Real.sqrt u * Real.log (3 * (u:ℝ))^2) +
        2 * Real.sqrt u * Real.log (3 * (u:ℝ))^2 := by gcongr; exact psiConstant_le
    _ ≤ _ := by linarith only [show 0 ≤ Real.sqrt u * Real.log (3 * (u:ℝ))^2 by positivity]

theorem prime_variance [NeZero q] (hg : PrimitiveGRH) {l u : ℕ}
    (hl : l ≤ u) (hu : 4 ≤ u) (hq : q ≤ u) :
    ∑ a ∈ range q, ‖fluctuation q l u a‖^2 ≤
      10^36 * (u:ℝ) * Real.log (3 * (u:ℝ))^4 := by
  have hsup : ∀ z, fluctuation q l u z ≠ 0 → IsUnit z := by
    intro z h
    by_contra hn
    exact h (by simp [fluctuation, hn])
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [Ar.sum_range_zmod (q := q) (fun z => ‖fluctuation q l u z‖^2)]
  apply le_of_mul_le_mul_left _ ht
  rw [← Ar.mul_energy _ hsup]
  refine (sum_le_card_nsmul _ _ ((10^18 * Real.sqrt u * Real.log (3 * (u:ℝ))^2)^2)
    (fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (fluctuation_bound hg χ hl hu hq) 2)).trans ?_
  rw [card_univ, Fintype.card_eq_nat_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

/-- Representatives of unit classes missing from a real interval (x,y]. -/
def missing (q : ℕ) (x y : ℝ) :=
  (range q).filter (fun a => a.Coprime q ∧
    ¬ ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ x < p ∧ (p:ℝ) ≤ y)

theorem fluctuation_missing {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {a : ℕ}
    (ha : a ∈ missing q x y) :
    ‖fluctuation q ⌊x⌋₊ ⌊y⌋₊ a‖ = ((⌊y⌋₊:ℝ) - ⌊x⌋₊) / q.totient := by
  obtain ⟨_, hc, hn⟩ := mem_filter.mp ha
  have hz (n : ℕ) (h : n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊) :
      ¬ (n.Prime ∧ (n:ZMod q) = a) := by
    rintro ⟨hp, he⟩
    obtain ⟨hl, hu⟩ := mem_Ioc.mp h
    exact hn ⟨n, hp, (ZMod.natCast_eq_natCast_iff' _ _ _).mp he,
      (Nat.floor_lt hx).mp hl, (Nat.cast_le.mpr hu).trans (Nat.floor_le (hx.trans hxy))⟩
  have ht : (⌊x⌋₊:ℝ) ≤ ⌊y⌋₊ := Nat.cast_le.mpr (Nat.floor_mono hxy)
  rw [fluctuation, ite_eq_left ((ZMod.isUnit_iff_coprime a q).mpr hc),
    sum_eq_zero (fun n h => ite_eq_right (hz n h)), zero_sub, norm_neg, norm_div,
    Complex.norm_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)]

theorem missing_bound [NeZero q] (hg : PrimitiveGRH) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 4 ≤ y) (hq : (q:ℝ) ≤ y) :
    ((missing q x y).card:ℝ) * ((⌊y⌋₊:ℝ) - ⌊x⌋₊)^2 ≤
      10^36 * y * Real.log (3*y)^4 * (q.totient:ℝ)^2 := by
  have hu : 4 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa)
  have hm := prime_variance hg (Nat.floor_mono hxy) hu (Nat.le_floor hq)
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hl : 0 ≤ Real.log (3 * (⌊y⌋₊:ℝ)) :=
    (by norm_num : (0:ℝ) ≤ 1).trans (one_le_log_three_mul (by exact_mod_cast
      (show 1 ≤ ⌊y⌋₊ by omega)))
  calc
    _ = (∑ a ∈ missing q x y, ‖fluctuation q ⌊x⌋₊ ⌊y⌋₊ a‖^2) * (q.totient:ℝ)^2 := by
      rw [sum_congr rfl (fun a ha => congrArg (fun t : ℝ => t^2) (fluctuation_missing hx hxy ha)),
        sum_const, nsmul_eq_mul, div_pow, mul_assoc, div_mul_cancel₀ _ (by positivity)]
    _ ≤ 10^36 * (⌊y⌋₊:ℝ) * Real.log (3 * (⌊y⌋₊:ℝ))^4 * (q.totient:ℝ)^2 :=
      mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans hm)
        (sq_nonneg _)
    _ ≤ _ := by
      have h := Nat.floor_le (hx.trans hxy)
      gcongr

end
end GRHApplications.Linnik
