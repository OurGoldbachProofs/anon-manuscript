module

/- Short intervals adapt GRHDeep.BinaryGaps (Apache-2.0) to errors in
   the ordinary count. The length has no upper restriction. -/
public import GRHApex.GoldbachThree

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open Finset GRHPillars GRHDeep.Binary Filter
open scoped Classical Topology

def goodPairs (X H ε : ℝ) : Finset ℕ :=
  (evens X H).filter fun m => pairError m ≤ ε

namespace Full

variable {ε : ℝ}

theorem interval_bound (hg : PrimitiveGRH) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, 1 ≤ H →
      (((evens X H).filter fun m => ε < pairError m).card : ℝ) ≤
      (16 * (2049 * 10^59 / ε^2)) * (scale 3 X + scale 3 H) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (eventual_bound (by norm_num : (1:ℝ) ≤ 10^59)
    (goldbach_prefix_variance_three hg) (by decide) hε)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (n:ℝ)] with X hx hxn
  intro H hh
  let u := ⌊X+H⌋₊
  have hu : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from Nat.le_floor (by push_cast; linarith))
  have hf : (u:ℝ) ≤ X+H := Nat.floor_le (by linarith)
  have hsub : evens X H ⊆ evenPrefix u :=
    filter_subset_filter _ (Icc_subset_Icc
      (by exact_mod_cast (hx.trans (Nat.le_ceil X))) le_rfl)
  have hc : scale 3 u ≤ 16 * (scale 3 X + scale 3 H) := by
    rcases le_total H X with h|h
    · refine (scale_double 3 hx hu (by linarith)).trans ?_
      norm_num
      linarith [scale_one 3 hh]
    · refine (scale_double 3 hh hu (by linarith)).trans ?_
      norm_num
      linarith [scale_one 3 hx]
  calc
    _ ≤ ((pairExceptions u ε).card:ℝ) :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hsub))
    _ ≤ 2049 * 10^59 / ε^2 * scale 3 u := hn u (Nat.le_floor (by linarith))
    _ ≤ 2049 * 10^59 / ε^2 * (16 * (scale 3 X + scale 3 H)) := by gcongr
    _ = _ := by ring

theorem short_bad (hg : PrimitiveGRH) (hε : 0 < ε) {H : ℝ → ℝ}
    (hh : Tendsto (fun X => H X / scale 3 X) atTop atTop) :
    Tendsto (fun X => (((evens X (H X)).filter fun m => ε < pairError m).card:ℝ) /
      (evens X (H X)).card) atTop (𝓝 0) := by
  let C := 16 * (2049 * 10^59 / ε^2)
  have hh' := growing_length hh
  have h := (hh.inv_tendsto_atTop.add ((scale_ratio 3).comp hh')).const_mul (4*C)
  rw [add_zero,mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ h
  filter_upwards [eventually_ge_atTop 8, hh'.eventually (eventually_ge_atTop 4),
    interval_bound hg hε] with X hx hu hi
  have hs := even_count (by linarith : 0 ≤ X) hu
  have hh0 : 0 < H X := by linarith
  have hc : (0:ℝ) < (evens X (H X)).card := by linarith
  have hm := hi (H X) (by linarith)
  change _ ≤ 4 * C * ((H X / scale 3 X)⁻¹ + scale 3 (H X) / H X)
  rw [inv_div]
  calc
    _ ≤ (((evens X (H X)).filter fun m => ε < pairError m).card:ℝ) / (H X / 4) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    _ ≤ C * (scale 3 X + scale 3 (H X)) / (H X / 4) := by
      exact div_le_div_of_nonneg_right hm (by positivity)
    _ = _ := by ring

end Full

/-- Density one among all even integers of the closed real window. -/
theorem goldbach_short_asymptotic (hg : PrimitiveGRH) {ε : ℝ} (hε : 0 < ε)
    (H : ℝ → ℝ)
    (hh : Tendsto (fun X => H X / (Real.sqrt X * Real.log (3*X)^3)) atTop atTop) :
    Tendsto (fun X => ((goodPairs X (H X) ε).card:ℝ) /
      (evens X (H X)).card) atTop (𝓝 1) := by
  have ht := (Full.short_bad hg hε hh).const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 8, (growing_length (k := 3) hh).eventually
    (eventually_ge_atTop 4)] with X hx hu
  have hs := even_count (by linarith : 0 ≤ X) hu
  have hc : (0:ℝ) < (evens X (H X)).card := by linarith
  have ht' : ((goodPairs X (H X) ε).card:ℝ) +
      ((evens X (H X)).filter fun m => ε < pairError m).card =
      (evens X (H X)).card := by
    have h := card_filter_add_card_filter_not (s := evens X (H X)) (fun m => pairError m ≤ ε)
    simp only [not_le] at h
    exact_mod_cast h
  field_simp
  linarith only [ht']

theorem even_prefix_lower {X : ℕ} (hx : 4 ≤ X) :
    (X:ℝ) ≤ 4 * (evenPrefix X).card := by
  have ht : (Icc 1 (X/2)).card ≤ (evenPrefix X).card := by
    apply card_le_card_of_injOn (fun n => 2*n)
    · intro n hn
      obtain ⟨h1,h2⟩ := mem_Icc.mp hn
      change 2*n ∈ evenPrefix X
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),⟨n,two_mul n⟩⟩
    intro n _ m _ he
    exact Nat.eq_of_mul_eq_mul_left (by decide) he
  rw [Nat.card_Icc, Nat.add_sub_cancel] at ht
  exact_mod_cast (show X ≤ 4 * (evenPrefix X).card by omega)

/-- A fixed relative tolerance, with the denominator counting only evens. -/
theorem goldbach_asymptotic (hg : PrimitiveGRH) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun X : ℕ => ((pairExceptions X ε).card:ℝ) / (evenPrefix X).card)
      atTop (𝓝 0) := by
  let C := 2049 * 10^59 / ε^2
  have ht := ((scale_ratio 3).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (4*C)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ ht
  filter_upwards [eventually_ge_atTop 4,Full.eventual_bound (by norm_num : (1:ℝ) ≤ 10^59)
    (goldbach_prefix_variance_three hg) (by decide) hε] with X hx hb
  have hl := even_prefix_lower hx
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  calc
    _ ≤ ((pairExceptions X ε).card:ℝ) / ((X:ℝ)/4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ C * scale 3 X / ((X:ℝ)/4) := div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by simp only [Function.comp_apply]; ring

end
end GRHApex
