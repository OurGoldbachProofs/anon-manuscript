module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Reworked for the fourth-power estimate. -/

public import GRHPillars.ArTail

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open scoped Classical
open Finset MeasureTheory

namespace Ar

def dWeight (X β : ℝ) (n : ℕ) : ℂ :=
  phase (n * β) * (2 * Real.pi * Complex.I * n) / (X : ℂ)

theorem dWeight_bound {X : ℝ} (hX : 8 ≤ X) {n : ℕ} (hn : (n : ℝ) ≤ 2 * X)
    (β : ℝ) : ‖dWeight X β n‖ ≤ 16 := by
  have hx : 0 < X := by linarith
  simp only [dWeight, norm_div, norm_mul, norm_phase, Complex.norm_I, Complex.norm_real,
    Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hx, abs_of_pos Real.pi_pos, one_mul,
    mul_one, Complex.norm_ofNat]
  apply (div_le_iff₀ hx).mpr
  linarith only [hn, mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg n)]

theorem wave_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun z : ℝ => phase (n * z)) (phase (n * t) * (2 * Real.pi * Complex.I * n)) t := by
  simpa [phase] using
    ((((hasDerivAt_id' t).const_mul (n:ℝ)).ofReal_comp).const_mul
      (2 * (Real.pi : ℂ) * Complex.I)).cexp

theorem deriv_poly (S : Finset ℕ) (c : ℕ → ℂ) (X β : ℝ) :
    deriv (fun t : ℝ => ∑ n ∈ S, c n * phase (n * t)) β / (X:ℂ) =
      ∑ n ∈ S, c n * dWeight X β n := by
  have hd := HasDerivAt.sum (u := S) (A := fun n t => c n * phase (n * t))
    (fun n _ => (wave_deriv n β).const_mul (c n))
  simp only [sum_fn] at hd
  rw [hd.deriv, sum_div]
  exact sum_congr rfl fun n _ => mul_div_assoc _ _ _

def energy (X : ℝ) (P : ℝ → ℂ) (β : ℝ) : ℝ := ‖P β‖ ^ 2 + ‖deriv P β / (X:ℂ)‖ ^ 2

theorem energy_cont (S : Finset ℕ) (c : ℕ → ℂ) (X : ℝ) :
    Continuous (energy X (fun β => ∑ n ∈ S, c n * phase (n * β))) := by
  unfold energy
  simp_rw [deriv_poly]
  have hp (n : ℕ) : Continuous (fun β : ℝ => phase (n * β)) :=
    continuous_iff_continuousAt.mpr fun β => (wave_deriv n β).continuousAt
  have hd (n : ℕ) : Continuous (fun β => dWeight X β n) :=
    ((hp n).mul_const _).div_const _
  exact ((continuous_finsetSum S (fun n _ => (hp n).const_mul (c n))).norm.pow 2).add
    ((continuous_finsetSum S (fun n _ => (hd n).const_mul (c n))).norm.pow 2)

theorem grid_d (l r q a : ℕ) (X β : ℝ) :
    deriv (gridSum l r q a) β / (X:ℂ) = allSum q l r (dWeight X β) a :=
  deriv_poly _ _ _ _

theorem char_d {q : ℕ} (χ : DirichletCharacter ℂ q) (l r : ℕ) (X β : ℝ) :
    deriv (charPoly χ l r) β / (X:ℂ) =
      ∑ n ∈ Icc l r, charCoeff χ n * dWeight X β n :=
  deriv_poly _ _ _ _

theorem grid_pointwise {X : ℝ} (hX : 8 ≤ X) {l r q : ℕ} [NeZero q]
    (hr : (r : ℝ) ≤ 2 * X) (hq : (q : ℝ) ≤ X) (β : ℝ) :
    (∑ a ∈ range q, energy X (gridSum l r q a) β) ≤
      2 * ((q : ℝ) / q.totient) * (∑ χ : DirichletCharacter ℂ q, energy X (charPoly χ l r) β) +
        4096 * q * Real.log (3 * X) ^ 4 := by
  have h0 := all_energy (l := l) hX hr hq (fun n => phase (n * β))
    (fun _ _ => by rw [norm_phase]; norm_num)
  have h1 := all_energy (l := l) hX hr hq (dWeight X β)
    (fun _ hn => dWeight_bound hX ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hr) β)
  simp only [energy, grid_d, char_d, sum_add_distrib]
  refine (add_le_add h0 h1).trans ?_
  unfold charPoly
  exact le_of_eq (by ring)


theorem integrate_energy {ι α : Type*} [Fintype α] (S : Finset ι) (g : ι → ℝ → ℝ)
    (t : α → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) (ht : ∀ j, Continuous (t j))
    {B E Δ K : ℝ} (hΔ : 0 ≤ Δ) (hB : 0 ≤ B)
    (h : ∀ β, (∑ i ∈ S, g i β) ≤ B * (∑ j, t j β) + E)
    (hk : ∀ j, (∫ β in -Δ..Δ, t j β) ≤ K) :
    (∑ i ∈ S, ∫ β in -Δ..Δ, g i β) ≤ B * (Nat.card α * K) + 2 * Δ * E := by
  have cg : Continuous (fun β => ∑ i ∈ S, g i β) := continuous_finsetSum S (fun i _ => hg i)
  have ct : Continuous (fun β => ∑ j, t j β) := continuous_finsetSum univ (fun j _ => ht j)
  have cb := ct.const_mul B
  rw [← intervalIntegral.integral_finsetSum (fun i _ => (hg i).intervalIntegrable _ _)]
  refine (intervalIntegral.integral_mono_on (neg_le_self hΔ) (cg.intervalIntegrable _ _)
    ((cb.add continuous_const).intervalIntegrable _ _) (fun β _ => h β)).trans ?_
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (cb.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    sub_neg_eq_add, ← two_mul, intervalIntegral.integral_finsetSum
      (fun j _ => (ht j).intervalIntegrable _ _)]
  gcongr
  exact (sum_le_sum fun j (_ : j ∈ (univ : Finset α)) => hk j).trans_eq
    (by rw [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card])

theorem combine {X Δ : ℝ} (hX : 8 ≤ X) (hΔ : 0 ≤ Δ) (q : ℕ) [NeZero q] (C : ℝ) :
    2 * ((q : ℝ) / q.totient) * ((q.totient : ℝ) * (C * Real.log (3*X)^4 * X * Δ)) +
      2 * Δ * (4096 * q * Real.log (3 * X) ^ 4) ≤
      (2 * C + 8192) * Real.log (3*X)^4 * q * X * Δ := by
  have hφ : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hpow : Real.log (3 * X) ^ 4 ≤ Real.log (3 * X) ^ 4 * X :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  rw [← mul_assoc, mul_assoc 2 ((q : ℝ) / q.totient), div_mul_cancel₀ _ hφ]
  linarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ Δ * q by positivity)]

end Ar

open Ar in
theorem grid_of_charEnergy (h : CharEnergyFour) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 8 ≤ X → Grid X (C*Real.log (3*X)^4) := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨2 * C + 8192, by positivity, ?_⟩
  intro X hX l r q hl hr hq hqx Δ hΔ hu
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hx : 0 < X := by linarith
  have hd : 0 ≤ Δ := le_trans (by positivity) hΔ
  have hb := integrate_energy (range q) (fun a => energy X (gridSum l r q a))
    (fun χ : DirichletCharacter ℂ q => energy X (charPoly χ l r))
    (fun _ => energy_cont _ _ _) (fun _ => energy_cont _ _ _) hd (by positivity)
    (grid_pointwise (l := l) hX hr hqx)
    (fun χ => hc X hX l r q hl hr hqx χ Δ hΔ hu)
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at hb
  exact hb.trans (combine hX hd q C)

end
end GRHPillars
