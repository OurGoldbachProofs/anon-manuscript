module

public import GRHPillars.TwistProjection
public import GRHPillars.TwistTail

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Finset ArithmeticFunction Filter
open scoped Topology

/-- The vertical shift costs d in the abscissa and at most 2d in the integral.
The conductor contributes a separate factor q^d. -/
theorem mertens_character (hg : PrimitiveGRH) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 1 ≤ X →
      ‖∑ n ∈ Icc 1 X, χ n * (moebius n : ℂ)‖ ≤ C * (q : ℝ)^ε * (X : ℝ)^(1/2+ε) := by
  let d := min (ε/3) (1/4)
  let c := 1/2 + d
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/4 := min_le_right _ _
  have hdε : d ≤ ε/3 := min_le_left _ _
  have hc : 1/2 < c := by unfold c; linarith
  have hc' : c ≤ 3/4 := by unfold c; linarith
  obtain ⟨C, hC, hB⟩ := charInv_growth hg d d hd hd
  refine ⟨(1 / (2 * Real.pi)) * (36 * C * (2:ℝ)^(c+2*d) * (2/d)), by positivity, ?_⟩
  intro q _ χ X hX
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hbound (s : ℂ) (hs : c ≤ s.re) (_ : s.re ≤ 2) :
      ‖charInv χ s‖ ≤ C * (q : ℝ)^ε * (2 + |s.im|)^d := by
    have hb := hB q χ s hs
    rw [Real.mul_rpow (Nat.cast_nonneg q) (by positivity), ← mul_assoc] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq (by linarith)) hC.le) (by positivity))
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hp : ((X : ℝ)+1)^(c+2*d) ≤ (2:ℝ)^(c+2*d) * (X : ℝ)^(1/2+ε) := by
    refine (Real.rpow_le_rpow (by positivity) (by linarith : (X : ℝ)+1 ≤ 2*X)
      (by linarith : 0 ≤ c+2*d)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
      (by unfold c; linarith)) (by positivity)
  refine (Twist.summatory_bound χ hg hc (by linarith) hd (by linarith)
    (by positivity : 0 < C * (q : ℝ)^ε) hbound hX).trans ?_
  calc
    _ ≤ (1 / (2 * Real.pi)) * (36 * (C * (q : ℝ)^ε) *
        ((2:ℝ)^(c+2*d) * (X : ℝ)^(1/2+ε)) * (2/d)) := by gcongr
    _ = _ := by ring

/-- Mertens in arbitrary reduced residue classes, including q > X. -/
theorem mertens_ap (hg : PrimitiveGRH) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 1 ≤ q → a.Coprime q → 1 ≤ X →
      |∑ n ∈ Icc 1 X with n % q = a % q, (moebius n : ℝ)| ≤
        C * (q : ℝ)^ε * (X : ℝ)^(1/2+ε) := by
  obtain ⟨C,hC,h⟩ := mertens_character hg ε he
  refine ⟨C,hC,?_⟩
  intro q a X hq ha hX
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  exact Twist.projection ha fun χ => h q χ X hX

theorem mertens_ap_le (hg : PrimitiveGRH) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 1 ≤ q → q ≤ X → a.Coprime q →
      |∑ n ∈ Icc 1 X with n % q = a % q, (moebius n : ℝ)| ≤ C * (X : ℝ)^(1/2+2*ε) := by
  obtain ⟨C,hC,h⟩ := mertens_ap hg ε he
  refine ⟨C,hC,?_⟩
  intro q a X hq hqX ha
  have hx : 0 < (X : ℝ) := by exact_mod_cast hq.trans hqX
  refine (h q a X hq ha (hq.trans hqX)).trans ?_
  rw [show 1/2+2*ε = ε+(1/2+ε) by ring, Real.rpow_add hx ε (1/2+ε), ← mul_assoc]
  gcongr

/-- The same approximation holds at the removable point of the principal
reciprocal. Its value there is zero. -/
theorem moebius_char_regularized_tail (hg : PrimitiveGRH) (σ ε : ℝ)
    (hs : 0 < σ) (hu : σ < 1/2) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℕ), 1 ≤ Y →
      ‖charInv χ 1 - ∑ n ∈ Icc 1 Y, χ n * (moebius n : ℂ) / n‖ ≤
        C * (q : ℝ)^ε * (Y : ℝ)^(-σ) := by
  let d := min ε ((1/2-σ)/2)
  let η := 1/2-σ-d
  have hd : 0 < d := by unfold d; exact lt_min he (by linarith)
  have hdε : d ≤ ε := min_le_left _ _
  have hη : 0 < η := by unfold η; linarith [show d ≤ (1/2-σ)/2 from min_le_right _ _]
  obtain ⟨C,hC,h⟩ := mertens_character hg d hd
  refine ⟨Twist.tailCost η * C,mul_pos (Twist.tailCost_pos hη) hC,?_⟩
  intro q _ χ Y hY
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  rw [mul_assoc (Twist.tailCost η) C]
  refine Twist.tail_at_one χ hg (by positivity) hs hη ?_ hY
  intro n hn
  rw [show 1-σ-η = 1/2+d by unfold η; ring]
  exact (h q χ n hn).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq hdε) hC.le) (by positivity))

theorem moebius_char_regularized_one (hg : PrimitiveGRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    Tendsto (fun K : ℕ => ∑ n ∈ Icc 1 K, χ n * (moebius n : ℂ) / n)
      atTop (𝓝 (charInv χ 1)) := by
  obtain ⟨C,_,h⟩ := moebius_char_regularized_tail hg (1/4) 1
    (by norm_num) (by norm_num) zero_lt_one
  have ht : Tendsto (fun n : ℕ => C * (q : ℝ)^(1:ℝ) * (n : ℝ)^(-(1/4) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
        tendsto_natCast_atTop_atTop).const_mul (C * (q : ℝ)^(1:ℝ))
  apply tendsto_sub_nhds_zero_iff.mp
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop 1] with K hK
  rw [norm_sub_rev]
  exact h q χ K hK

/-- Ordered convergence, with a nonprincipal character to avoid evaluating
the unregularized L-function at its pole. -/
theorem moebius_char_series_one (hg : PrimitiveGRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    Tendsto (fun K : ℕ => ∑ n ∈ Icc 1 K, χ n * (moebius n : ℂ) / n)
      atTop (𝓝 (χ.LFunction 1)⁻¹) := by
  rw [← charInv_eq χ (.inl hχ)]
  exact moebius_char_regularized_one hg χ

theorem moebius_principal_series_one (hg : PrimitiveGRH) (q : ℕ) [NeZero q] :
    Tendsto (fun K : ℕ => ∑ n ∈ Icc 1 K,
      (1 : DirichletCharacter ℂ q) n * (moebius n : ℂ) / n) atTop (𝓝 0) := by
  simpa only [charInv_pole] using
    moebius_char_regularized_one hg (1 : DirichletCharacter ℂ q)

/-- The tail from Y+1 is the ordered limit of finite intervals. -/
theorem moebius_char_series_one_tail (hg : PrimitiveGRH) (σ ε : ℝ)
    (hs : 0 < σ) (hu : σ < 1/2) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ Y : ℕ, 1 ≤ Y →
      let t := (χ.LFunction 1)⁻¹ - ∑ n ∈ Icc 1 Y, χ n * (moebius n : ℂ) / n
      Tendsto (fun K : ℕ => ∑ n ∈ Icc (Y+1) K, χ n * (moebius n : ℂ) / n) atTop (𝓝 t) ∧
        ‖t‖ ≤ C * (q : ℝ)^ε * (Y : ℝ)^(-σ) := by
  obtain ⟨C,hC,h⟩ := moebius_char_regularized_tail hg σ ε hs hu he
  refine ⟨C,hC,?_⟩
  intro q _ χ hχ Y hY
  constructor
  · apply ((moebius_char_series_one hg χ hχ).sub_const _).congr'
    filter_upwards [eventually_ge_atTop Y] with K hk
    have hi : Icc 1 K \ Icc 1 Y = Icc (Y+1) K := by
      ext n
      simp only [Finset.mem_sdiff, Finset.mem_Icc]
      omega
    rw [← hi, eq_comm, eq_sub_iff_add_eq]
    exact sum_sdiff (fun n hn => mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans hk⟩)
  · simpa only [charInv_eq χ (.inl hχ)] using h q χ Y hY

end
end GRHPillars
