module

public import GRHApplicationsSuite
public import GRHDeep.ShortIntervals
public import GRHDeep.ExplicitTernary
public import GRHDeep.BinaryGaps
public import GRHDeep.APMertens
public import GRHDeep.TuranLinnik
public import GRHDeep.LogLEuler
public import GRHDeep.LogLSymbol

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
open GRHPillars GRHApplications Finset Real
open scoped Classical

/-- A simultaneous bound, retaining the smaller constant before the crossover. -/
theorem binary_goldbach_min (hg : PrimitiveGRH) (X : ℕ) (hx : 8 ≤ X) :
    ((exceptions 4 X).card : ℝ) ≤ √(X:ℝ) * log (3*(X:ℝ))^3 *
      min (10^45 * log (3*(X:ℝ))^2) (10^62) := by
  have hl := log_scale (show 1 ≤ X by omega)
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min ((binary_goldbach_exceptional_explicit hg X hx).trans_eq (by ring))
    ((binary_goldbach_exceptional_three hg X hx).trans_eq (by ring))

/-- At least half the even integers are represented on every such closed
interval. Here the endpoint X and length H may both be nonintegral. -/
theorem binary_goldbach_half (hg : PrimitiveGRH) (X H : ℝ) (hx : 8 ≤ X)
    (hl : 2 * 10^64 * √X * log (3*X)^3 ≤ H) (hu : H ≤ X) :
    (Binary.evens X H).card ≤ 2 * (Binary.represented X H).card := by
  let y := ⌊X+H⌋₊
  have hs := Binary.scale_one 3 (show 1 ≤ X by linarith)
  have hl' : 2 * 10^64 * Binary.scale 3 X ≤ H := by
    unfold Binary.scale
    linarith only [hl]
  have hh : 4 ≤ H := by linarith only [hl',hs]
  have he := Binary.even_count (by linarith : 0 ≤ X) hh
  have h8 : 8 ≤ y := Nat.le_floor (by push_cast; linarith)
  have hy : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hxy : (y:ℝ) ≤ 2*X := (Nat.floor_le (by linarith : 0 ≤ X+H)).trans (by linarith)
  have h4 : 4 ≤ ⌈X⌉₊ := by exact_mod_cast (by linarith [Nat.le_ceil X] : (4:ℝ) ≤ ⌈X⌉₊)
  have hsub : exceptions ⌈X⌉₊ y ⊆ exceptions 4 y :=
    filter_subset_filter _ (Icc_subset_Icc h4 le_rfl)
  have hb : ((exceptions ⌈X⌉₊ y).card:ℝ) ≤ 10^62 * Binary.scale 3 y := by
    unfold Binary.scale
    rw [← mul_assoc]
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (binary_goldbach_exceptional_three hg y h8)
  have hc := Binary.scale_double 3 (by linarith : 1 ≤ X) hy hxy
  have hle : 2 * (exceptions ⌈X⌉₊ y).card ≤ (Binary.evens X H).card := by
    have h : 2 * ((exceptions ⌈X⌉₊ y).card:ℝ) ≤ (Binary.evens X H).card := by
      linarith only [he,hl',hb,hc,hs]
    exact_mod_cast h
  have ht : (Binary.represented X H).card + (exceptions ⌈X⌉₊ y).card =
      (Binary.evens X H).card := Binary.count_partition X H
  omega

end GRHDeep
