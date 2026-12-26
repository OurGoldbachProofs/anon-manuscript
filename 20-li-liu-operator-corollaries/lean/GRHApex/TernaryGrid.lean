module

/- Adapts GRHPillars.Abel, GridTask, CoDerivative and GRHDeepExt.GoldbachGrid
   (Apache-2.0). Normalize derivatives on the scale 10 X. -/
public import GRHApex.TernaryProfile
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp MeasureTheory

section
open Set
variable {a b X Δ : ℝ} {G D : ℝ → ℂ} {w : ℕ → ℂ}

/-- Abel summation and two applications of ordinary Plancherel.
Only the error transform is multiplied by the small frequency. -/
theorem sum_energy (hX : 8 ≤ X) (hd : 0 < Δ) (hab : a ≤ b)
    (ha : X/8 ≤ a) (hb : b ≤ 2*X) (p : Profile w X (X*Δ) (1600000 * L X^6) G D)
    (pl : (∫ x in Ioc (X/8) (2*X), ‖D x‖^2) ≤ 5000 * L X^6 * (X*Δ))
    (ph : (∫ x in Ioc (X/8) (2*X), ‖cumul w x - G x‖^2) ≤
        5000 * L X^6 * X^2 / (X*Δ)) :
    (∫ β in -Δ..Δ, ‖∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, w k * phase (k*β)‖^2) ≤
      26900000 * L X^6 * X * Δ := by
  let E := fun x => cumul w x - G x
  have hx : 0 < X := by linarith
  have sub := Ioc_subset_Ioc ha hb
  have hie := err_int (w := w) hX p.cont_G
  have hse := p.err_sq_int hX
  have hdc := p.cont.mono (left_pos hX)
  have hid := (hdc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hsd : IntegrableOn (fun x => ‖D x‖^2) (Ioc (X/8) (2*X)) :=
    (hdc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨he,hE⟩ := arc_energy hd (f := E) (hie.mono_set sub) (hse.mono_set sub)
  obtain ⟨hd',hD⟩ := arc_energy hd (hid.mono_set sub) (hsd.mono_set sub)
  have e := hE.trans ((restrict_energy hse ha hb).trans ph)
  have d := hD.trans ((restrict_energy hsd ha hb).trans pl)
  have hi : IntervalIntegrable (fun _ => 2*(1600000*L X^6)*X) volume (-Δ) Δ := intervalIntegrable_const
  have hce := he.const_mul ((8*Δ)^2)
  refine (intervalIntegral.integral_mono_on (neg_le_self hd.le)
    ((sum_cont w a b).intervalIntegrable _ _) (((hi.add hce).add hd').const_mul 4)
    (fun _ hβ => sum_bound p hX hab ha hb hβ)).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi.add hce) hd',
    intervalIntegral.integral_add hi hce, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (le_refl _) (mul_le_mul_of_nonneg_left e (sq_nonneg _))) d) (by norm_num : (0:ℝ) ≤ 4)) ?_
  exact le_of_eq (by field_simp; ring)

lemma sharp_interval {l r : ℕ} {X Δ : ℝ} {w : ℕ → ℂ} {G D : ℝ → ℂ}
    (hX : 8 ≤ X) (hd : 0 < Δ) (hl : X/4 ≤ l) (hr : (r:ℝ) ≤ 2*X)
    (hlr : l ≤ r) (p : Profile w X (X*Δ) (1600000 * L X^6) G D)
    (pl : (∫ x in Ioc (X/8) (2*X), ‖D x‖^2) ≤ 5000 * L X^6 * (X*Δ))
    (ph : (∫ x in Ioc (X/8) (2*X), ‖cumul w x - G x‖^2) ≤
        5000 * L X^6 * X^2 / (X*Δ)) :
    (∫ β in -Δ..Δ, ‖∑ k ∈ Finset.Icc l r, w k * phase (k*β)‖^2) ≤ 26900000*L X^6*X*Δ := by
  have hl1 : 1 ≤ l := by exact_mod_cast (show 1 ≤ (l:ℝ) by linarith)
  have ha : X/8 ≤ ((l-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hl1, Nat.cast_one]
    linarith
  have hab : ((l-1 : ℕ) : ℝ) ≤ (r:ℝ) := Nat.cast_le.mpr ((Nat.sub_le _ _).trans hlr)
  have h := sum_energy hX hd hab ha hr p pl ph
  have e : Finset.Ioc (l-1) r = Finset.Icc l r := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  simpa only [Nat.floor_natCast, e] using h

end

theorem char_value (hg : PrimitiveGRH) (X : ℝ) (hX : 100 ≤ X) (hL : 132 ≤ L X)
    (l r q : ℕ) [NeZero q] (hl : X/4 ≤ l) (hr : (r:ℝ) ≤ 2*X) (hq : (q:ℝ) ≤ X)
    (χ : DirichletCharacter ℂ q) (Δ : ℝ) (hd : 1/X ≤ Δ) (hu : Δ ≤ 1/2) :
    (∫ β in -Δ..Δ, ‖charPoly χ l r β‖^2) ≤ 26900000 * L X^6 * X * Δ := by
  have hx : 0 < X := by linarith
  have hd' : 0 < Δ := lt_of_lt_of_le (by positivity) hd
  by_cases hlr : l ≤ r
  · have hT : 1 ≤ X*Δ := by rw [mul_comm]; exact (div_le_iff₀ hx).mp hd
    have htu : X*Δ ≤ X := mul_le_of_le_one_right hx.le (by linarith)
    obtain ⟨G,D,hp,pl,ph⟩ := profile hg X (X*Δ) hX hL hT htu q hq χ
    exact sharp_interval (by linarith) hd' hl hr hlr hp pl ph
  · simp only [charPoly, Finset.Icc_eq_empty_of_lt (lt_of_not_ge hlr), Finset.sum_empty,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero]
    positivity

open GRHPillars.Derivative Finset
section
variable {q : ℕ} (χ : DirichletCharacter ℂ q) (l r : ℕ)

theorem integral_d {X Δ K : ℝ} (hx : 0 < X) (hr : (r:ℝ) ≤ 3 * X / 20)
    (hΔ : 0 ≤ Δ) (hK : 0 ≤ K) (hb : ∀ j : ℕ,
      (∫ β in -Δ..Δ, ‖charPoly χ (max l (j+1)) r β‖ ^ 2) ≤ K) :
    (∫ β in -Δ..Δ, ‖deriv (charPoly χ l r) β / (X:ℂ)‖ ^ 2) ≤
      1 * K := by
  let f := fun (j : ℕ) (β : ℝ) => ‖charPoly χ (max l (j+1)) r β‖ ^ 2
  let A := (2 * Real.pi / X)^2 * r
  have hA : 0 ≤ A := by unfold A; positivity
  have hf (j : ℕ) : Continuous (f j) := continuous_sq χ _ _
  have hc := (continuous_finsetSum (range r) (fun j _ => hf j)).const_mul A
  refine (intervalIntegral.integral_mono_on (neg_le_self hΔ)
    ((continuous_d χ l r X).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (fun β _ => point χ l r hx β)).trans ?_
  change (∫ β in -Δ..Δ, A * ∑ j ∈ range r, f j β) ≤ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun j _ => (hf j).intervalIntegrable _ _)]
  have hs : (∑ j ∈ range r, ∫ β in -Δ..Δ, f j β) ≤ ∑ _ ∈ range r, K :=
    sum_le_sum fun j _ => hb j
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  refine (mul_le_mul_of_nonneg_left hs hA).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hK
  unfold A
  calc
    _ ≤ (2 * Real.pi / X)^2 * (3 * X / 20) * (3 * X / 20) := by gcongr
    _ = (3 * Real.pi / 10)^2 := by field_simp; ring
    _ ≤ 1 := (pow_le_pow_left₀ (by positivity)
      (by linarith [Real.pi_lt_d2] : 3 * Real.pi / 10 ≤ 1) 2).trans (by norm_num)

end

theorem char_energy (hg : PrimitiveGRH) (X : ℝ) (hX : 100 ≤ X) (hL : 132 ≤ L X)
    (l r q : ℕ) [NeZero q] (hl : X/4 ≤ l) (hr : (r:ℝ) ≤ 3*X/2) (hq : (q:ℝ) ≤ X)
    (χ : DirichletCharacter ℂ q) (Δ : ℝ) (hlo : 1/X ≤ Δ) (hhi : Δ ≤ 1/2) :
    (∫ β in -Δ..Δ, Ar.energy (10*X) (charPoly χ l r) β) ≤
      (53800000 * L X^2) * Real.log (3*X)^4 * X * Δ := by
  unfold Ar.energy
  have hx : 0 < X := by linarith
  have hd : 0 ≤ Δ := le_trans (by positivity) hlo
  have hsum := char_value hg X hX hL l r q hl (by linarith) hq χ Δ hlo hhi
  have hder := integral_d χ l r (K := 26900000 * L X^6 * X * Δ) (by positivity : 0 < 10*X) (by linarith) hd (by positivity)
    (fun j => char_value hg X hX hL _ r q
      (hl.trans (Nat.cast_le.mpr (le_max_left l (j+1)))) (by linarith) hq χ Δ hlo hhi)
  rw [intervalIntegral.integral_add ((continuous_sq χ l r).intervalIntegrable _ _)
    ((continuous_d χ l r (10*X)).intervalIntegrable _ _)]
  refine (add_le_add hsum hder).trans_eq ?_
  unfold L
  ring

open GRHPillars.Ar in
theorem grid (hg : PrimitiveGRH) (X : ℝ) (hX : 100 ≤ X) (hL : 132 ≤ L X) :
    ∀ (l r q : ℕ), X/4 ≤ l → (r:ℝ) ≤ 3*X/2 → 1 ≤ q → (q:ℝ) ≤ X →
    ∀ Δ : ℝ, 1/X ≤ Δ → Δ ≤ 1/2 →
    (∑ a ∈ range q, ∫ β in -Δ..Δ, energy (10*X) (gridSum l r q a) β) ≤
      108000000 * L X^6 * q * X * Δ := by
  intro l r q hl hr hq hqx Δ hΔ hu
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hx : 0 < X := by linarith
  have hd : 0 ≤ Δ := le_trans (by positivity) hΔ
  have hb := integrate_energy (Finset.range q) (fun a => energy (10*X) (gridSum l r q a))
    (fun χ : DirichletCharacter ℂ q => energy (10*X) (charPoly χ l r))
    (fun _ => energy_cont _ _ _) (fun _ => energy_cont _ _ _) hd (by positivity)
    (grid_pointwise (l := l) (r := r) (q := q) (by linarith : 8 ≤ 10*X) (by linarith) (by linarith))
    (fun χ => char_energy hg X hX hL l r q hl hr hqx χ Δ hΔ hu)
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at hb
  have hL' : 0 ≤ L X := by linarith
  have ht : Real.log (3 * (10 * X)) ≤ 2 * L X := by
    rw [show 3*(10*X) = 10*(3*X) by ring,Real.log_mul (by norm_num) (by positivity)]
    unfold L at *
    linarith only [hL, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have ht' := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) ht 4
  have hφ : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hp : L X ^ 4 ≤ L X ^ 6 * X :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ L X) (by decide : 4 ≤ 6)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  refine hb.trans ?_
  rw [← mul_assoc, mul_assoc 2 ((q : ℝ) / q.totient), div_mul_cancel₀ _ hφ]
  change 2 * (q:ℝ) * (53800000 * L X ^ 2 * L X ^ 4 * X * Δ) + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ Δ * q),
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ Δ * q),
    show 0 ≤ L X ^ 6 * X * Δ * q by positivity]

end
end GRHApex.Ternary
