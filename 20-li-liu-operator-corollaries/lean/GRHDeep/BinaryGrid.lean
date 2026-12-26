module

/- Weighted grid projection and Sobolev restriction, using the orthogonality
   and non-unit estimates of GRHPillars.ArGrid (Apache-2.0). -/
public import GRHDeep.BinaryEnergy
public import GRHDeep.BinaryFarey

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep.Weighted
noncomputable section
open GRHPillars GRHPillars.Ar GRHApplications MeasureTheory Finset

variable {N q : ℕ} {v d : ℝ → ℂ} {Δ : ℝ}

def addWeight (q a n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * phase (n * ((a:ℝ)/q)) - centre q a

def grid (N q a : ℕ) (v : ℝ → ℂ) := weightedPoly N v (addWeight q a)

theorem grid_pay (hN : 16 ≤ N) (p : Taper N v d)
    [NeZero q] (hq : (q:ℝ) ≤ 4*N) (β : ℝ) :
    (∑ a ∈ range q, ‖grid N q a v β‖^2) ≤
      2*((q:ℝ)/q.totient) * (∑ χ : DirichletCharacter ℂ q,
        ‖weightedPoly N v (charCoeff χ) β‖^2) + 2048*q*Real.log (3*(4*(N:ℝ)))^4 := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  apply all_energy (l := N) (r := 6*N) (by linarith : 8 ≤ 4*(N:ℝ))
    (by push_cast; linarith) hq (fun n => v n * phase (n*β))
  intro n hn
  rw [norm_mul, norm_phase, mul_one]
  exact p.bound n ⟨by exact_mod_cast (mem_Icc.mp hn).1, by exact_mod_cast (mem_Icc.mp hn).2⟩

theorem log_cost (hN : 16 ≤ N) :
    Real.log (3*(4*(N:ℝ)))^4 ≤ 192 * Real.log (3*(N:ℝ))^2 * N := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have h := Real.log_le_rpow_div (by positivity : 0 ≤ 3*(N:ℝ)) (by norm_num : (0:ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at h
  have hl := Real.log_nonneg (show 1 ≤ 3*(N:ℝ) by linarith)
  have hb : Real.log (3*(N:ℝ))^2 ≤ 12*N :=
    (pow_le_pow_left₀ hl h 2).trans_eq (by rw [div_pow, Real.sq_sqrt (by positivity)]; ring)
  calc
    _ ≤ (2 * Real.log (3*(N:ℝ)))^4 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Arc.log_bound hN) _
    _ = 16 * Real.log (3*(N:ℝ))^2 * Real.log (3*(N:ℝ))^2 := by ring
    _ ≤ 16 * Real.log (3*(N:ℝ))^2 * (12*N) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem grid_value (hg : PrimitiveGRH) (hN : 16 ≤ N) (p : Taper N v d)
    [NeZero q] (hq : (q:ℝ) ≤ 4*N) (hΔ : 1/(4*(N:ℝ)) ≤ Δ) (hu : Δ ≤ 1/2) :
    (∑ a ∈ range q, ∫ β in -Δ..Δ, ‖grid N q a v β‖^2) ≤
      25 * 10^47 * Real.log (3*(N:ℝ))^2 * q * (4*N) * Δ := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hd : 0 ≤ Δ := le_trans (by positivity) hΔ
  have hb := integrate_energy (range q) (fun a β => ‖grid N q a v β‖^2)
    (fun χ : DirichletCharacter ℂ q => fun β => ‖weightedPoly N v (charCoeff χ) β‖^2)
    (fun _ => (weighted_cont _ _ _).norm.pow 2)
    (fun _ => (weighted_cont _ _ _).norm.pow 2) hd (by positivity)
    (grid_pay hN p hq) (fun χ => char_value hg hN p hq χ hΔ hu)
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at hb
  refine hb.trans ?_
  have hφ : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [← mul_assoc, mul_assoc 2 ((q:ℝ) / q.totient), div_mul_cancel₀ _ hφ]
  linarith only [mul_le_mul_of_nonneg_left (log_cost hN) (show 0 ≤ Δ * q by positivity),
    show 0 ≤ Real.log (3*(N:ℝ))^2 * q * (4*N) * Δ by positivity]

theorem grid_differentiable (N q a : ℕ) : ContDiff ℝ 1 (grid N q a (taper N)) := by
  unfold grid weightedPoly phase
  have hc : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  simp only [Complex.ofReal_mul]
  fun_prop

theorem grid_deriv (N q a : ℕ) (β : ℝ) :
    deriv (grid N q a (taper N)) β / ((4*(N:ℝ):ℝ):ℂ) = grid N q a (tangent N) β := by
  unfold grid weightedPoly
  simp_rw [← mul_assoc]
  rw [deriv_poly]
  refine sum_congr rfl fun n _ => ?_
  rw [tangent, dWeight, scale]
  push_cast
  ring

theorem grid_energy (hg : PrimitiveGRH) (hN : 16 ≤ N) [NeZero q] (hq : (q:ℝ) ≤ 4*N)
    (hΔ : 1/(4*(N:ℝ)) ≤ Δ) (hu : Δ ≤ 1/2) :
    (∑ a ∈ range q, ∫ β in -Δ..Δ, energy (4*N) (grid N q a (taper N)) β) ≤
      5 * 10^48 * Real.log (3*(N:ℝ))^2 * q * (4*N) * Δ := by
  have h₀ := grid_value hg hN (base_taper hN) hq hΔ hu
  have h₁ := grid_value hg hN (derivative_taper hN) hq hΔ hu
  have h (a : ℕ) : (∫ β in -Δ..Δ, energy (4*N) (grid N q a (taper N)) β) =
      (∫ β in -Δ..Δ, ‖grid N q a (taper N) β‖^2) +
      (∫ β in -Δ..Δ, ‖grid N q a (tangent N) β‖^2) := by
    simp only [energy, grid_deriv]
    exact intervalIntegral.integral_add (((weighted_cont _ _ _).norm.pow 2).intervalIntegrable _ _)
      (((weighted_cont _ _ _).norm.pow 2).intervalIntegrable _ _)
  simp_rw [h, sum_add_distrib]
  exact (add_le_add h₀ h₁).trans_eq (by ring)

theorem single_arc (hg : PrimitiveGRH) (hN : 16 ≤ N) [NeZero q] (hq : (q:ℝ) ≤ 4*N)
    {a : ℕ} (ha : a < q) {β : ℝ} (hβ : |β| + 1/(4*(N:ℝ)) ≤ Δ) (hu : Δ ≤ 1/2) :
    ‖grid N q a (taper N) β‖^2 ≤
      2 * (5*10^48 * Real.log (3*(N:ℝ))^2 * q * (4*N) * Δ) * (4*N) := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hδ : 1/(4*(N:ℝ)) ≤ Δ := by linarith only [hβ, abs_nonneg β]
  have hδ0 : 0 ≤ Δ := le_trans (by positivity) hδ
  refine Arc.energy_translate (grid_differentiable N q a) (by positivity) hβ ?_
  refine le_trans ?_ (grid_energy hg hN hq hδ hu)
  exact single_le_sum (f := fun b => ∫ t in -Δ..Δ, energy (4*N) (grid N q b (taper N)) t)
    (fun _ _ => intervalIntegral.integral_nonneg (neg_le_self hδ0)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) (mem_range.mpr ha)

theorem gridded (hg : PrimitiveGRH) {r b : ℕ} {β : ℝ} (hN : 16 ≤ N)
    (hr : 1 ≤ r) (hu : r ≤ 2 * Nat.sqrt N) (hb : b < r)
    (hβ : |β| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r)) :
    ‖grid N r b (taper N) β‖ ^ 2 ≤
      256 * 10 ^ 49 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by
  have hQ : (4:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr hN : 4 ≤ Nat.sqrt N)
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hQp : (0:ℝ) < Nat.sqrt N := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrp : (0:ℝ) < r := by linarith
  have hQR : (Nat.sqrt N : ℝ)*r ≤ 2 * (N:ℝ) := by
    have ha : (r:ℝ) ≤ 2 * Nat.sqrt N := by exact_mod_cast hu
    have hs : (Nat.sqrt N : ℝ)*Nat.sqrt N ≤ N := by exact_mod_cast Nat.sqrt_le N
    linarith only [mul_le_mul_of_nonneg_left ha hQp.le, hs]
  have hδ : 1 / (4 * (N:ℝ)) ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hδ' : |β| + 1 / (4 * (N:ℝ)) ≤ 1 / ((Nat.sqrt N : ℝ) * r) := by
    refine (add_le_add hβ hδ).trans_eq ?_
    field_simp
    ring
  have hδu : 1 / ((Nat.sqrt N : ℝ) * r) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hQ, hr'])
  have hrx : (r:ℝ) ≤ 4 * N := by
    exact_mod_cast (show r ≤ 4 * N by have := Nat.sqrt_le_self N; omega)
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  refine (single_arc hg hN hrx hb hδ' hδu).trans ?_
  calc
    _ = 16 * 10^49 * (N:ℝ)^2 * Real.log (3 * (N:ℝ))^2 / Nat.sqrt N := by
      field_simp
      ring
    _ ≤ 16 * 10^49 * (4 * (Nat.sqrt N : ℝ)^2)^2 * Real.log (3 * (N:ℝ))^2 /
        Nat.sqrt N := by
      have hs := Arc.scale (show 1 ≤ N by omega)
      gcongr
    _ = _ := by field_simp; ring

theorem grid_identity (N r b : ℕ) (α : ℝ) (k : ℤ) :
    mangoldt N α - model N r b α =
      grid N r b (taper N) (α - (b:ℝ)/r - k) := by
  have h1 (n : ℕ) : phase (n * (α - (b:ℝ)/r - k)) = phase (n * (α - (b:ℝ)/r)) := by
    rw [mul_sub, show (n:ℝ)*k = ((↑n * k : ℤ) : ℝ) by push_cast; rfl, Farey.phase_shift]
  have h2 (n : ℕ) : phase (n * ((b:ℝ)/r)) * phase (n * (α - (b:ℝ)/r)) = phase (n * α) := by
    rw [← phase_plus, ← mul_add, add_sub_cancel]
  rw [mangoldt, model, linearSum, mul_sum, ← sum_sub_distrib, grid, weightedPoly]
  apply sum_congr rfl
  intro n _
  rw [addWeight, taper, h1, ← h2]
  ring


/-- Approximation on a full Dirichlet arc with a two-logarithm square loss. -/
theorem arc_explicit (hg : PrimitiveGRH) (N : ℕ) (hN : 16 ≤ N)
    (α : ℝ) (r b : ℕ) (k : ℤ) (hr : 1 ≤ r) (hu : r ≤ 2 * Nat.sqrt N)
    (hb : b ∈ residues r) (hβ : |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r)) :
    ‖primeSum N α - model N r b α‖^2 ≤
      6 * 10^51 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by
  have hG := gridded hg hN hr hu (mem_range.mp (mem_filter.mp hb).1) hβ
  rw [← grid_identity] at hG
  have hq : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.mpr (show 0 < N by omega)
  have hp : ‖primeSum N α - mangoldt N α‖^2 ≤
      384 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by
    refine (power_error hN α).trans ?_
    gcongr
    norm_num
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub _ (mangoldt N α) _) 2).trans ?_
  have h0 : 0 ≤ (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by positivity
  linarith only [hG, hp, h0, sq_nonneg
    (‖primeSum N α - mangoldt N α‖ - ‖mangoldt N α - model N r b α‖)]

end
end GRHDeep.Weighted
