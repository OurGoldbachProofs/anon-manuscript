module

public import GRHDeepExt.APTransform

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open GRHPillars GRHDeep MeasureTheory Set Filter Chebyshev
open scoped Classical

namespace Progression
open Local Sharp

variable {X h : ℝ} {q : ℕ} [NeZero q]

def major (X h : ℝ) (χ : DirichletCharacter ℂ q) (x : ℝ) : ℝ :=
  (4 * ‖perronPrefix X χ (x+h) - perronPrefix X χ x‖^2 + 400 * Real.log (3*X)^2) +
    2 * ((psi (x+h)-theta (x+h)) - (psi x-theta x))^2

lemma pointwise (hg : PrimitiveGRH) (b : Bool) (hX : 4 ≤ X) (hh : 1 ≤ h) (hu : h ≤ X)
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : x ∈ Icc X (2*X)) :
    ‖coeff b χ x h‖^2 ≤ major X h χ x := by
  let F := perronPrefix X χ
  let z := coeff false χ x h
  have he : ‖z - (F (x+h)-F x)‖ ≤ 10 * Real.log (3*X) := by
    let C := cumul (charCoeff χ)
    have h₁ : ‖C (x+h)-F (x+h)‖ ≤ 4*Real.log (3*X) :=
      prefix_diff hg hX χ (by linarith [hx.1]) (by linarith [hx.2])
    have h₂ : ‖C x-F x‖ ≤ 4*Real.log (3*X) :=
      prefix_diff hg hX χ hx.1 (by linarith [hx.2])
    refine (norm_sub_le_norm_sub_add_norm_sub _ (C (x+h)-C x) _).trans ?_
    rw [sub_sub_sub_comm (C (x+h))]
    refine (add_le_add (rounding χ (by linarith [hx.1]) (by linarith))
      (norm_sub_le _ _)).trans ?_
    linarith only [h₁,h₂,one_le_log (show 4 ≤ 3*X by linarith)]
  have h₃ := square_add (z-(F (x+h)-F x)) (F (x+h)-F x)
  have h₄ := square_add (coeff b χ x h-z) z
  rw [sub_add_cancel] at h₃ h₄
  have h₅ : ‖coeff b χ x h-z‖ ≤ (psi (x+h)-theta (x+h)) - (psi x-theta x) :=
    powers_bound b χ x h (by linarith)
  unfold major
  unfold F at h₃ he
  linarith only [h₃,h₄,pow_le_pow_left₀ (norm_nonneg _) he 2,
    pow_le_pow_left₀ (norm_nonneg _) h₅ 2]

lemma major_bound (hg : PrimitiveGRH) (hX : 4 ≤ X) (hh : 1 ≤ h) (hu : h ≤ X)
    (hq : (q:ℝ) ≤ 4*X) (χ : DirichletCharacter ℂ q) :
    IntervalIntegrable (major X h χ) volume X (2*X) ∧
    (∫ x in X..2*X, major X h χ x) ≤ 10^41 * h * X * Real.log (3*X)^2 := by
  let F := perronPrefix X χ
  have ha : 0 < X := by linarith
  have hab : X ≤ 2*X := by linarith
  have h₀ : 0 < h := by linarith
  have hi := step_int (prefix_cont hg hX χ) ha hab h₀.le
  have hp : IntervalIntegrable (fun x => ((psi (x+h)-theta (x+h)) - (psi x-theta x))^2)
      volume X (2*X) := by simpa only [sub_zero] using square_int powers_mono hab h 0
  have he : (∫ x in X..2*X, ‖F (x+h)-F x‖^2) ≤
      10^40 * Real.log (3*X)^2 * h * X := by
    rw [intervalIntegral.integral_of_le hab]
    have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith : X ≤ 6*X)).mp (step_int (prefix_cont hg hX χ) ha (by linarith) h₀.le)
    exact (setIntegral_mono_set hi' (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => Ioc_subset_Ioc le_rfl (by linarith) hx)).trans
        (prefix_energy hg hX hq χ h₀ hu)
  have hj := (hi.const_mul 4).add (intervalIntegrable_const (c := 400 * Real.log (3*X)^2))
  refine ⟨hj.add (hp.const_mul 2),?_⟩
  unfold major
  rw [intervalIntegral.integral_add hj (hp.const_mul 2),intervalIntegral.integral_add
    (hi.const_mul 4) intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
  unfold F at he
  linarith only [he,powers_energy hX hh hu,mul_le_mul_of_nonneg_right hh
    (show 0 ≤ X*Real.log (3*X)^2 by positivity), show 0 ≤ X*Real.log (3*X)^2 by positivity]

lemma sum_int {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a c : ℝ}
    (hi : ∀ i ∈ s, IntervalIntegrable (f i) volume a c) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a c := by
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s hi

theorem variance (hg : PrimitiveGRH) (b : Bool) (hX : 4 ≤ X) (hh : 1 ≤ h) (hu : h ≤ X)
    (hq : (q:ℝ) ≤ 4*X) :
    (∑ a ∈ reduced q, ∫ x in X..2*X,
      (mass b q a (x+h) - mass b q a x - h / q.totient)^2) ≤
      10^41 * h * X * Real.log (3*X)^2 := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hab : X ≤ 2*X := by linarith
  let f (a : ℕ) (x : ℝ) := (mass b q a (x+h) - mass b q a x - h / q.totient)^2
  have hf (a : ℕ) (_ : a ∈ reduced q) : IntervalIntegrable (f a) volume X (2*X) :=
    square_int (mass_mono b q a) hab h (h / q.totient)
  have hm (χ : DirichletCharacter ℂ q) (_ : χ ∈ Finset.univ) :=
    (major_bound hg hX hh hu hq χ).1
  apply le_of_mul_le_mul_left _ ht
  rw [← intervalIntegral.integral_finsetSum hf, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on hab ((sum_int _ hf).const_mul _) (sum_int _ hm)
    (fun x hx => ?_)).trans ?_
  · unfold f
    rw [parseval b q x h (by linarith)]
    exact Finset.sum_le_sum fun χ _ => pointwise hg b hX hh hu χ hx
  rw [intervalIntegral.integral_finsetSum hm]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun χ _ => (major_bound hg hX hh hu hq χ).2)).trans ?_
  rw [Finset.card_univ, Fintype.card_eq_nat_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,nsmul_eq_mul]

end Progression

/-- Uniform short-interval variance summed over reduced classes. -/
theorem ap_selberg (hg : PrimitiveGRH) (X h : ℝ) (q : ℕ) (hX : 4 ≤ X)
    (hq : 1 ≤ q) (hqX : (q:ℝ) ≤ X) (hh : 1 ≤ h) (hu : h ≤ X) :
    (∑ a ∈ reduced q, ∫ x in X..2*X,
      (psiAP q a (x+h) - psiAP q a x - h / q.totient)^2) ≤
      10^41 * h * X * Real.log (3*X)^2 := by
  let : NeZero q := ⟨by omega⟩
  exact Progression.variance hg false hX hh hu (by linarith)

/-- Prime weights only. The same constant works for the entire family. -/
theorem ap_selberg_primes (hg : PrimitiveGRH) (X h : ℝ) (q : ℕ) (hX : 4 ≤ X)
    (hq : 1 ≤ q) (hqX : (q:ℝ) ≤ X) (hh : 1 ≤ h) (hu : h ≤ X) :
    (∑ a ∈ reduced q, ∫ x in X..2*X,
      (thetaAP q a (x+h) - thetaAP q a x - h / q.totient)^2) ≤
      10^41 * h * X * Real.log (3*X)^2 := by
  let : NeZero q := ⟨by omega⟩
  exact Progression.variance hg true hX hh hu (by linarith)

theorem ap_selberg_single (hg : PrimitiveGRH) (X h : ℝ) (q a : ℕ) (hX : 4 ≤ X)
    (hq : 1 ≤ q) (hqX : (q:ℝ) ≤ X) (ha : a.Coprime q) (hh : 1 ≤ h) (hu : h ≤ X) :
    (∫ x in X..2*X, (thetaAP q a (x+h) - thetaAP q a x - h / q.totient)^2) ≤
      10^41 * h * X * Real.log (3*X)^2 := by
  have ham : a % q ∈ reduced q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),
    by rw [Nat.Coprime, ← Nat.gcd_rec q a, Nat.gcd_comm]; exact ha⟩
  have he : thetaAP q a = thetaAP q (a % q) := by simp [thetaAP]
  rw [he]
  refine le_trans ?_ (ap_selberg_primes hg X h q hX hq hqX hh hu)
  refine Finset.single_le_sum (f := fun i => ∫ x in X..2*X,
    (thetaAP q i (x+h) - thetaAP q i x - h / q.totient)^2) ?_ ham
  intro i _
  exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)

end
end GRHDeepExt
