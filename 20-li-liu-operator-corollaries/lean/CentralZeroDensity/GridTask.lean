module

public import CentralZeroDensity.Abel
public import CentralZeroDensity.ArGrid
public import CentralZeroDensity.CoDerivative
public import CentralZeroDensity.CoShift
public import CentralZeroDensity.MeSplit

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CentralZeroDensity.Inputs
noncomputable section
namespace Sharp

open MeasureTheory Complex Set
open scoped Classical


lemma sharp_interval {l r : ℕ} {X Δ R : ℝ} {w : ℕ → ℂ} {G D : ℝ → ℂ}
    (hX : 8 ≤ X) (hd : 0 < Δ) (hl : X/4 ≤ l) (hr : (r:ℝ) ≤ 2*X)
    (hlr : l ≤ r) (p : Profile w X (X*Δ) R G D) :
    (∫ β in -Δ..Δ, ‖∑ k ∈ Finset.Icc l r, w k * phase (k*β)‖^2) ≤ 276*R*X*Δ := by
  have hl1 : 1 ≤ l := by exact_mod_cast (show 1 ≤ (l:ℝ) by linarith)
  have ha : X/8 ≤ ((l-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hl1, Nat.cast_one]
    linarith
  have hab : ((l-1 : ℕ) : ℝ) ≤ (r:ℝ) := Nat.cast_le.mpr ((Nat.sub_le _ _).trans hlr)
  have h := sum_energy hX hd hab ha hr p
  have e : Finset.Ioc (l-1) r = Finset.Icc l r := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  simpa only [Nat.floor_natCast, e] using h

/-- Six powers suffice for the sharp character integral, uniformly in the modulus. -/
theorem char_value_six (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 8 ≤ X →
    ∀ (l r q : ℕ) [NeZero q], X/4 ≤ l → (r:ℝ) ≤ 2*X → (q:ℝ) ≤ X →
    ∀ (χ : DirichletCharacter ℂ q) (Δ : ℝ), 1/X ≤ Δ → Δ ≤ 1/2 →
    (∫ β in -Δ..Δ, ‖charPoly χ l r β‖^2) ≤ C * Real.log (3*X)^6 * X * Δ := by
  obtain ⟨C,K,hC,hK,h⟩ := decompose (shiftBound hg) splitBound
  refine ⟨276 * (40000 + 2*K) * (100000*C+1)^2, by positivity, ?_⟩
  intro X hX l r q _ hl hr hq χ Δ hd hu
  have hx : 0 < X := by linarith
  have hd' : 0 < Δ := lt_of_lt_of_le (by positivity) hd
  by_cases hlr : l ≤ r
  · have hT : 1 ≤ X*Δ := by rw [mul_comm]; exact (div_le_iff₀ hx).mp hd
    have htu : X*Δ ≤ X := mul_le_of_le_one_right hx.le (by linarith)
    obtain ⟨G,D,hp⟩ := h X (X*Δ) hX hT htu q hq χ
    refine (sharp_interval hX hd' hl hr hlr hp).trans_eq ?_
    unfold budget amplitude L
    ring
  · simp only [charPoly, Finset.Icc_eq_empty_of_lt (lt_of_not_ge hlr), Finset.sum_empty,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero]
    positivity

end Sharp

theorem charEnergy (hg : PrimitiveGRH) : CharEnergy :=
  charEnergy_of_value (Sharp.char_value_six hg)

/-- The full grid, including derivatives, with two logarithms to spare. -/
theorem grid_six (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 8 ≤ X → Grid X (C*Real.log (3*X)^6) :=
  grid_of_charEnergy (charEnergy hg)

/-- The frozen central grid estimate, including the normalized derivative. -/
theorem proved_GridTask : GridTask := by
  intro hg
  obtain ⟨C,hC,h⟩ := grid_six hg
  refine ⟨C,hC,?_⟩
  intro X hX l r q hl hr hq hqx Δ hd hu
  have hx : 0 < X := by linarith
  have hd' : 0 < Δ := lt_of_lt_of_le (by positivity) hd
  refine (h X hX l r q hl hr hq hqx Δ hd hu).trans ?_
  have hL : 1 ≤ Real.log (3*X) := Sharp.one_L hX
  gcongr
  norm_num

end
end CentralZeroDensity.Inputs
