import TwistCompatibility.Genus2.Curves.Encoding
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace TwistCompatibility.Genus2.Curves

open Polynomial

/-- Lift the correction polynomial. The same proof handles 2 and odd primes. -/
theorem correction {p : ℕ} [Fact p.Prime] (c k : ℤ) (hu : c % p ≠ 0) :
    ∃ z : ℚ_[p], z^2 + c*z = p*k := by
  let F : Polynomial ℤ := X^2 + C c * X - C ((p : ℤ)*k)
  have h0 : F.aeval (0 : ℤ_[p]) = -(((p : ℤ)*k : ℤ) : ℤ_[p]) := by simp [F]
  have h1 : F.derivative.aeval (0 : ℤ_[p]) = (c : ℤ_[p]) := by simp [F, derivative_pow]
  have hh : ‖F.aeval (0 : ℤ_[p])‖ < ‖F.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    have hc : ‖(c : ℤ_[p])‖ = 1 :=
      (PadicInt.norm_le_one _).antisymm (le_of_not_gt fun h =>
        hu (Int.dvd_iff_emod_eq_zero.mp (PadicInt.norm_intCast_lt_one_iff.mp h)))
    rw [h0, h1, hc, one_pow, norm_neg, PadicInt.norm_int_lt_one_iff_dvd]
    exact dvd_mul_right _ _
  obtain ⟨z, hz, _⟩ := hensels_lemma hh
  have hz' : z^2 + c*z = p*k := by simpa [F, sub_eq_zero] using hz
  exact ⟨z, by simpa using congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hz'⟩

theorem affine_square {p : ℕ} [Fact p.Prime] {E : Curve} {w : Point} {d : ℤ}
    (hw : pointOK E p d w = true) :
    w.den ≠ 0 ∧ ∃ y : ℚ_[p], y^2 = (rhs E d w : ℚ_[p]) := by
  have hp := (Fact.out : Nat.Prime p).ne_zero
  simp [pointOK, hp] at hw
  obtain ⟨hd, ⟨hc, he⟩, hr⟩ := hw
  obtain ⟨z,hz⟩ := correction (p := p) w.c w.k hc
  refine ⟨hd, w.a + w.b*z, ?_⟩
  rw [hr]
  have he' : (w.b : ℚ_[p])^2 * w.c = 2 * w.a * w.b := by exact_mod_cast he
  push_cast
  linear_combination (w.b : ℚ_[p])^2 * hz - z * he'

/-- The abscissa is the rational recorded in the table. -/
def OnCurve (K : Type) [Field K] (E : Curve) (d : ℤ) (w : Point) : Prop :=
  w.den ≠ 0 ∧ ∃ y : K, y^2 = E.lead * (d : K) *
    (E.roots.map fun (a : ℤ) => (w.num : K) / w.den - (a : K)).prod

theorem cleared {K : Type} [Field K] [CharZero K] {E : Curve} {w : Point} {d : ℤ}
    (h5 : E.roots.length = 5) (hd : w.den ≠ 0) (h : ∃ y : K, y^2 = (rhs E d w : K)) :
    OnCurve K E d w := by
  have hn : (w.den : K) ≠ 0 := by exact_mod_cast hd
  have hprod (l : List ℤ) :
      (((l.map fun a => w.num - w.den*a).prod : ℤ) : K) =
        (w.den : K)^l.length * (l.map fun (a : ℤ) => (w.num : K) / w.den - (a : K)).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Int.cast_mul, ih,
        Int.cast_sub, pow_succ]
      field_simp
  obtain ⟨y, hy⟩ := h
  refine ⟨hd, y / (w.den : K)^3, ?_⟩
  rw [div_pow, hy, rhs, Int.cast_mul, hprod, h5]
  push_cast
  field_simp

theorem points_valid {E : Curve} {table : List Chart} (h : cover E table = true)
    {l : Chart} (hl : l ∈ table) {w : Point} (hw : w ∈ l.pts) :
    pointOK E l.p l.d w = true := by
  simp only [cover, Bool.and_eq_true] at h
  have h' := List.all_eq_true.mp h.1 l hl
  simp only [Chart.valid, Bool.and_eq_true, List.all_eq_true] at h'
  exact (h'.1.2 w hw).1.1

theorem local_points {E : Curve} {table : List Chart} (h5 : E.roots.length = 5)
    (h : cover E table = true) {l : Chart} (hl : l ∈ table) {w : Point} (hw : w ∈ l.pts) :
    (l.p = 0 → OnCurve ℝ E l.d w) ∧
    (∀ [Fact l.p.Prime], OnCurve ℚ_[l.p] E l.d w) := by
  have hp := points_valid h hl hw
  constructor
  · intro hr
    simp [pointOK, hr] at hp
    exact cleared h5 hp.1 ⟨0, by simp [hp.2]⟩
  · intro _
    exact cleared h5 (affine_square hp).1 (affine_square hp).2

end TwistCompatibility.Genus2.Curves
