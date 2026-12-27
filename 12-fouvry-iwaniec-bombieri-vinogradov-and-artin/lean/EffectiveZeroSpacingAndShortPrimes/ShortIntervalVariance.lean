import EffectiveZeroSpacingAndShortPrimes.ZeroSpacingInterfaces
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

noncomputable def increment (ψ : ℝ → ℝ) (δ h x : ℝ) := ψ (x + h) - ψ x - δ * h

noncomputable def secondMoment (X : ℝ) (f : ℝ → ℝ) :=
  ∫ x in Set.Icc X (2*X), (f x)^2

noncomputable def badMeasure (X b : ℝ) (f : ℝ → ℝ) :=
  (MeasureTheory.volume.restrict (Set.Icc X (2*X))).real {x | b^2 ≤ (f x)^2}

def SquareIntegrableOnBlock (X : ℝ) (f : ℝ → ℝ) :=
  MeasureTheory.IntegrableOn (fun x => (f x)^2) (Set.Icc X (2*X))

theorem three_terms (x y z : ℝ) :
    (-x - y + z)^2 ≤ 3 * (x^2 + y^2 + z^2) := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (x+z), sq_nonneg (y+z)]

theorem variance_split (ψ low high R : ℝ → ℝ) (X h δ : ℝ)
    (eq : PrimeExplicit ψ R low high δ X h)
    (hi : SquareIntegrableOnBlock X (increment ψ δ h))
    (hl : SquareIntegrableOnBlock X low) (hh : SquareIntegrableOnBlock X high)
    (hr : SquareIntegrableOnBlock X R) :
    secondMoment X (increment ψ δ h) ≤
      3 * (secondMoment X low + secondMoment X high + secondMoment X R) := by
  unfold secondMoment
  unfold SquareIntegrableOnBlock MeasureTheory.IntegrableOn at hl hh hr
  rw [← MeasureTheory.integral_add hl hh, ← MeasureTheory.integral_add (f := fun x => (low x)^2 + (high x)^2) (hl.add hh) hr,
    ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.setIntegral_mono_on hi (((hl.add hh).add hr).const_mul 3) measurableSet_Icc
  intro x hx
  change (increment ψ δ h x)^2 ≤ 3 * ((low x)^2 + (high x)^2 + (R x)^2)
  rw [increment, eq x hx, show δ * h - low x - high x + R x - δ * h =
    -low x - high x + R x by ring]
  exact three_terms _ _ _

theorem variance_via_form (ψ low high R : ℝ → ℝ) (X h δ F G B : ℝ)
    (eq : PrimeExplicit ψ R low high δ X h)
    (hi : SquareIntegrableOnBlock X (increment ψ δ h))
    (hl : SquareIntegrableOnBlock X low) (hh : SquareIntegrableOnBlock X high)
    (hr : SquareIntegrableOnBlock X R)
    (lo : secondMoment X low ≤ 9 * h^2 * F)
    (up : secondMoment X high ≤ 324 * X^2 * G)
    (err : secondMoment X R ≤ B) :
    secondMoment X (increment ψ δ h) ≤ 27 * h^2 * F + 972 * X^2 * G + 3 * B := by
  linarith [variance_split ψ low high R X h δ eq hi hl hh hr]

noncomputable def varianceConstant : ℝ := 210000000

theorem variance_explicit (V X h L F G B : ℝ) (hx : 0 < X) (hh : 0 < h)
    (hv : V ≤ 27 * h^2 * F + 972 * X^2 * G + 3 * B)
    (hf : F ≤ 4800 * (X/h) * L^2) (hg : G ≤ 211200 * (h/X) * L^2)
    (hb : B ≤ 100 * X * h * L^2) :
    V ≤ varianceConstant * X * h * L^2 := by
  have a := mul_le_mul_of_nonneg_left hf (show 0 ≤ 27*h^2 by positivity)
  have b := mul_le_mul_of_nonneg_left hg (show 0 ≤ 972*X^2 by positivity)
  have c : 27*h^2*(4800*(X/h)*L^2) = 129600 * X*h*L^2 := by field_simp; ring
  have d : 972*X^2*(211200*(h/X)*L^2) = 205286400 * X*h*L^2 := by field_simp; ring
  rw [c] at a
  rw [d] at b
  unfold varianceConstant
  linarith [show 0 ≤ X*h*L^2 by positivity]

theorem exceptional_set (X h ε δ K : ℝ) (f : ℝ → ℝ)
    (hh : 0 < h) (he : 0 < ε) (hd : 0 < δ)
    (hi : SquareIntegrableOnBlock X f) (hv : secondMoment X f ≤ K * X * h) :
    badMeasure X (ε * δ * h) f ≤ K * X / (ε^2 * δ^2 * h) := by
  have h0 : (0 : ℝ → ℝ) ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc X (2*X))]
      (fun x => (f x)^2) := Filter.Eventually.of_forall fun _ => sq_nonneg _
  have ht := (MeasureTheory.mul_meas_ge_le_integral_of_nonneg h0 hi ((ε*δ*h)^2)).trans hv
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hh
  unfold badMeasure
  linarith

theorem weighted_square {ι : Type} (s : Finset ι) (a u z : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hu : ∀ i ∈ s, 0 < u i) :
    (∑ i ∈ s, a i * z i)^2 ≤
      (∑ i ∈ s, a i * u i) * ∑ i ∈ s, a i * (z i)^2 / u i := by
  let r := fun i => Real.sqrt (a i * u i)
  let v := fun i => r i * z i / u i
  have h₁ : ∀ i ∈ s, r i ^ 2 = a i * u i :=
    fun i h => Real.sq_sqrt (mul_nonneg (ha i h) (hu i h).le)
  have h₂ : (∑ i ∈ s, r i * v i) = ∑ i ∈ s, a i * z i := by
    apply Finset.sum_congr rfl
    intro i hi
    have e := hu i hi
    unfold v
    field_simp
    nlinarith [congrArg (fun t => t * z i) (h₁ i hi)]
  have h₃ : (∑ i ∈ s, v i ^ 2) = ∑ i ∈ s, a i * (z i)^2 / u i := by
    apply Finset.sum_congr rfl
    intro i hi
    have e := hu i hi
    rw [show v i = _ from rfl, div_pow, mul_pow, h₁ i hi]
    field_simp
  rw [← h₂, ← h₃, ← Finset.sum_congr (s₂ := s) rfl h₁]
  exact Finset.sum_mul_sq_le_sq_mul_sq s r v

theorem class_variance (X h δ A V diag ram : ℝ)
    (hz : V ≤ 2 * δ^2 * A * diag + 2 * ram)
    (ha : 0 ≤ A)
    (hd : diag ≤ varianceConstant * X * h * A)
    (hr : ram ≤ δ^2 * X * h * A^2) :
    V ≤ (2 * varianceConstant + 2) * δ^2 * A^2 * X * h := by
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*δ^2*A by positivity)]

theorem density_one (E K X h ε : ℕ → ℝ)
    (hE : ∀ n, 0 ≤ E n) (hx : ∀ n, 0 < X n)
    (b : ∀ n, E n ≤ K n * X n / (ε n ^ 2 * h n))
    (lim : Filter.Tendsto (fun n => K n / (ε n ^ 2 * h n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => E n / X n) Filter.atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
  · exact fun n => div_nonneg (hE n) (hx n).le
  · intro n
    rw [div_le_iff₀ (hx n), div_mul_eq_mul_div]
    exact b n

end EffectiveZeroSpacingAndShortPrimes
