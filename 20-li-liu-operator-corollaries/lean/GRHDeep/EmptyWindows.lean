module

public import GRHDeep.PrimeVariance

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars MeasureTheory Set Filter
open scoped Classical

open Chebyshev Local
open scoped Topology

/-- Bad starting points, with the left endpoint excluded from the prime search. -/
def emptyWindows (a b h : ℝ) : Set ℝ :=
  {x ∈ Icc a b | ¬ ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) ≤ x+h}

lemma emptyWindows_measurable (a b h : ℝ) : MeasurableSet (emptyWindows a b h) := by
  have he : emptyWindows a b h = Icc a b ∩
      (⋃ p : ℕ, ⋃ _ : p.Prime, Ico ((p:ℝ)-h) p)ᶜ := by
    ext x
    simp only [emptyWindows,mem_ofPred_eq,mem_inter_iff,mem_compl_iff,mem_iUnion,mem_Ico]
    congr! 2
    exact exists_congr fun p => by
      simp only [exists_prop,sub_le_iff_le_add]
      tauto
  rw [he]
  exact measurableSet_Icc.inter (MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => measurableSet_Ico).compl

namespace Local

lemma theta_static {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h)
    (he : ¬ ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) ≤ x+h) : theta (x+h) = theta x := by
  unfold theta
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter,Finset.mem_Ioc,Nat.le_floor_iff (add_nonneg hx hh),
    Nat.le_floor_iff hx]
  constructor
  · rintro ⟨⟨hp,hp'⟩,hr⟩
    exact ⟨⟨hp,le_of_not_gt fun h => he ⟨p,hr,h,hp'⟩⟩,hr⟩
  · rintro ⟨⟨hp,hp'⟩,hr⟩
    exact ⟨⟨hp,by linarith⟩,hr⟩

lemma empty_energy {a b h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 ≤ h) :
    volume.real (emptyWindows a b h) * h^2 ≤
      ∫ x in a..b, (theta (x+h) - theta x - h)^2 := by
  have hs : emptyWindows a b h ⊆ Icc a b := fun _ hx => hx.1
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
    (square_int theta_mono hab h h)
  have hlo := setIntegral_ge_of_const_le (c := h^2) (emptyWindows_measurable a b h)
    (ne_of_lt ((measure_mono hs).trans_lt measure_Icc_lt_top))
    (fun x hx => by rw [theta_static (ha.trans hx.1.1) hh hx.2]; simp) (hi.mono_set hs)
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact hlo.trans (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => hs hx))

lemma global_energy (hg : PrimitiveGRH) (h : ℝ) (hh : 4 ≤ h)
    (Y : ℝ) (hy : h ≤ Y) :
    (∫ x in h..Y, (theta (x+h) - theta x - h)^2) ≤ 2*10^42*h*Y*Real.log (3*Y)^2 := by
  have h₀ : 0 < h := by linarith
  have h₁ : 1 ≤ h := by linarith
  suffices step : ∀ k : ℕ, ∀ y : ℝ, h ≤ y → y ≤ k →
      (∫ x in h..y, (theta (x+h) - theta x - h)^2) ≤ 2*10^42*h*y*Real.log (3*y)^2 from
    step ⌈Y⌉₊ Y hy (Nat.le_ceil Y)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hhy hyk
    have hyl : 0 < y := h₀.trans_le hhy
    by_cases hb : y ≤ 2*h
    · have hn : 0 ≤ᵐ[volume.restrict (Ioc h (2*h))]
          (fun x => (theta (x+h)-theta x-h)^2) := Eventually.of_forall fun _ => sq_nonneg _
      refine (intervalIntegral.integral_mono_interval le_rfl hhy hb hn
        (square_int theta_mono (by linarith) h h)).trans
          ((selberg_prime_variance hg h h hh h₁ le_rfl).trans ?_)
      have hl : 0 ≤ Real.log (3*h) := Real.log_nonneg (by linarith)
      gcongr
      norm_num
    have hp : h ≤ y/2 := by linarith
    have hm : ⌈y/2⌉₊ < k := by
      have hx := Nat.ceil_lt_add_one (by positivity : 0 ≤ y/2)
      exact_mod_cast (by linarith : (⌈y/2⌉₊:ℝ) < k)
    have ha := ih _ hm (y/2) hp (Nat.le_ceil _)
    have hc := selberg_prime_variance hg (y/2) h (by linarith) h₁ hp
    rw [show 2*(y/2) = y by ring] at hc
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (square_int theta_mono hp h h) (square_int theta_mono (by linarith : y/2 ≤ y) h h)]
    refine (add_le_add ha hc).trans ?_
    have hl : 0 ≤ Real.log (3*(y/2)) := Real.log_nonneg (by linarith)
    have hl' := Real.log_le_log (by positivity : 0 < 3*(y/2)) (by linarith : 3*(y/2) ≤ 3*y)
    have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hl' 2) (by positivity : 0 ≤ h*y)
    linarith only [hw,show 0 ≤ h*y*Real.log (3*y)^2 by positivity]

end Local

/-- No upper restriction on H. The very long case follows from Bertrand. -/
theorem empty_windows_bound (hg : PrimitiveGRH) (X H : ℝ) (hX : 4 ≤ X) (hH : 2 ≤ H) :
    volume.real (emptyWindows X (2*X) H) * H ≤ 2*10^42 * X * Real.log (3*X)^2 := by
  have h₀ : 0 < X := by linarith
  have hp : 0 < H := by linarith
  by_cases hb : H ≤ 2*X
  · have hs : emptyWindows X (2*X) H ⊆ emptyWindows X (2*X) (H/2) := by
      rintro x ⟨hx, hn⟩
      refine ⟨hx,?_⟩
      rintro ⟨p,ha,hy,hu⟩
      exact hn ⟨p,ha,hy,by linarith⟩
    have hf : volume (emptyWindows X (2*X) (H/2)) ≠ ⊤ :=
      ne_of_lt ((measure_mono (show emptyWindows X (2*X) (H/2) ⊆ Icc X (2*X) from
        fun _ hx => hx.1)).trans_lt measure_Icc_lt_top)
    have he := (empty_energy h₀.le (by linarith : X ≤ 2*X)
      (by positivity : 0 ≤ H/2)).trans (selberg_prime_variance hg X (H/2) hX
        (by linarith) (by linarith))
    apply le_of_mul_le_mul_right _ hp
    linarith only [he, mul_le_mul_of_nonneg_right (measureReal_mono hs hf) (sq_nonneg H)]
  have he : emptyWindows X (2*X) H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hn⟩
    have hx0 := h₀.trans_le hx.1
    obtain ⟨p,hr,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊
      (Nat.floor_pos.mpr (by linarith [hx.1])).ne'
    refine hn ⟨p,hr,(Nat.floor_lt hx0.le).mp hl,?_⟩
    have hu' : (p:ℝ) ≤ 2*(⌊x⌋₊:ℝ) := by exact_mod_cast hu
    linarith [hx.2,Nat.floor_le hx0.le]
  rw [he,measureReal_empty,zero_mul]
  positivity

/-- Almost every real starting point in [X,2X] admits a prime in (x,x+H]. -/
theorem almost_all_short_intervals (hg : PrimitiveGRH) (H : ℝ → ℝ)
    (hH : Tendsto (fun X => H X / Real.log (3*X)^2) atTop atTop) :
    Tendsto (fun X => volume.real (emptyWindows X (2*X) (H X)) / X) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hH.const_div_atTop (2*10^42)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with X hX
    exact div_nonneg measureReal_nonneg hX
  filter_upwards [eventually_ge_atTop (4:ℝ), hH.eventually_ge_atTop 2] with X hX h
  have h₀ : 0 < X := by linarith
  have hl : 1 ≤ Real.log (3*X) := one_le_log (by linarith)
  have hl' : 0 < Real.log (3*X) := by linarith
  have hh := (le_div_iff₀ (by positivity : 0 < Real.log (3*X)^2)).mp h
  have hp : 2 ≤ H X := by nlinarith only [hl,hh]
  have hp' : 0 < H X := by linarith
  rw [div_div_eq_mul_div, div_le_div_iff₀ h₀ hp']
  linarith only [empty_windows_bound hg X (H X) hX hp]

end
end GRHDeep
