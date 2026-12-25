module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Reworked for the fourth-power estimate. -/

public import GRHPillars.SharpSum

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
namespace Sharp

open MeasureTheory Complex Set
open scoped Classical


variable {X C T K a b : ℝ} {G D : ℝ → ℂ} {w : ℕ → ℂ}

lemma sq_diff (x y z : ℂ) :
    ‖x-z‖^2 ≤ 2*‖x-y‖^2 + 2*‖y-z‖^2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub x y z
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by nlinarith only [sq_nonneg (‖x-y‖ - ‖y-z‖)])

lemma cumul_int (w : ℕ → ℂ) (ha : 0 ≤ a) : IntegrableOn (cumul w) (Icc a b) := by
  unfold cumul
  simpa only [one_mul] using integrableOn_mul_sum_Icc w (b := b) (m := 0) ha
    (continuousOn_const (c := (1:ℂ))).integrableOn_Icc

lemma left_pos (hX : 8 ≤ X) : Icc (X/8) (2*X) ⊆ Ioi (0:ℝ) :=
  fun _ h => (show 0 < X/8 by linarith).trans_le h.1

/-- The low frequencies form a differentiable approximation to the exact
prefix. The last two inequalities control its error at the cuts and in bulk. -/
structure Profile (w : ℕ → ℂ) (X T R : ℝ) (G D : ℝ → ℂ) : Prop where
  diff : ∀ x : ℝ, 0 < x → HasDerivAt G (D x) x
  cont : ContinuousOn D (Ioi 0)
  low : (∫ x in Ioc (X/8) (2*X), ‖D x‖^2) ≤ R * T
  edge : ∀ x ∈ Icc (X/8) (2*X), ‖cumul w x - G x‖^2 ≤ R * X
  high : (∫ x in Ioc (X/8) (2*X), ‖cumul w x - G x‖^2) ≤ R * X^2 / T

lemma Profile.cont_G {R : ℝ} (p : Profile w X T R G D) : ContinuousOn G (Ioi 0) :=
  fun x hx => (p.diff x hx).continuousAt.continuousWithinAt

lemma err_int (hX : 8 ≤ X) (hG : ContinuousOn G (Ioi 0)) :
    IntegrableOn (fun x => cumul w x - G x) (Ioc (X/8) (2*X)) := by
  refine IntegrableOn.mono_set (t := Icc (X/8) (2*X)) ?_ Ioc_subset_Icc_self
  exact (cumul_int w (by linarith : 0 ≤ X/8)).sub (hG.mono (left_pos hX)).integrableOn_Icc

lemma Profile.err_sq_int {R : ℝ} (p : Profile w X T R G D) (hX : 8 ≤ X) :
    IntegrableOn (fun x => ‖cumul w x - G x‖^2) (Ioc (X/8) (2*X)) := by
  have hi := err_int (w := w) hX p.cont_G
  have hc : IntegrableOn (fun _ : ℝ => R * X) (Ioc (X/8) (2*X)) :=
    integrableOn_const (by simp)
  apply Integrable.mono' hc (hi.aestronglyMeasurable.norm.pow 2)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
  exact p.edge x (Ioc_subset_Icc_self hx)

/-- The tail of the truncated Mellin integral is controlled at each cut.
Its estimate is uniform in the bandwidth and saves the logarithm from absolute integration. -/
def SharpSpectrum : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 8 ≤ X → ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X →
    ∀ χ : DirichletCharacter ℂ q, ∃ A : ℝ → ℂ,
      Integrable A ∧ (∀ t : ℝ, ‖A t‖ ≤ amplitude C X / (1+|t|)) ∧
      (∀ x ∈ Icc (X/8) (2*X), ‖cumul (charCoeff χ) x - synth (line X) A x‖ ≤ 2 * L X) ∧
      ∀ T : ℝ, 1 ≤ T → ∀ x ∈ Icc (X/8) (2*X),
        ‖synth (line X) A x - synth (line X) ((Icc (-T) T).indicator A) x‖^2 ≤
          12800 * (amplitude C X)^2 * X

lemma high_bulk (hX : 8 ≤ X) {F : ℝ → ℂ}
    (hF : ContinuousOn F (Ioi 0)) (hG : ContinuousOn G (Ioi 0))
    (hsharp : ∀ x ∈ Icc (X/8) (2*X), ‖cumul w x - F x‖ ≤ 2*L X)
    (hhigh : (∫ x in X/8..2*X, ‖F x - G x‖^2) ≤ K * amplitude C X ^ 2 * X^2 / T) :
    (∫ x in Ioc (X/8) (2*X), ‖cumul w x - G x‖^2) ≤
      16*L X^2 * X + 2*(K * amplitude C X ^ 2 * X^2 / T) := by
  have hab : X/8 ≤ 2*X := by linarith
  have hi : IntegrableOn (fun x => ‖F x - G x‖^2) (Ioc (X/8) (2*X)) :=
    (((hF.sub hG).norm.pow 2).mono (left_pos hX)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc : IntegrableOn (fun _ : ℝ => 8 * L X^2) (Ioc (X/8) (2*X)) :=
    integrableOn_const (by simp)
  have hp (x : ℝ) (hx : x ∈ Ioc (X/8) (2*X)) :
      ‖cumul w x - G x‖^2 ≤ 8 * L X^2 + 2*‖F x - G x‖^2 := by
    refine (sq_diff _ (F x) _).trans ?_
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hsharp x (Ioc_subset_Icc_self hx)) 2
    linarith only [hh]
  have hsum := hc.add (Integrable.const_mul hi 2)
  have he := err_int (w := w) hX hG
  have hs : IntegrableOn (fun x => ‖cumul w x - G x‖^2) (Ioc (X/8) (2*X)) := by
    apply Integrable.mono' hsum (he.aestronglyMeasurable.norm.pow 2)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact hp x hx
  refine (setIntegral_mono_on hs hsum measurableSet_Ioc hp).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hc (Integrable.const_mul hi 2), setIntegral_const,
    Real.volume_real_Ioc_of_le hab, smul_eq_mul, integral_const_mul]
  rw [intervalIntegral.integral_of_le hab] at hhigh
  linarith only [hhigh, mul_nonneg (sq_nonneg (L X)) (show 0 ≤ X by linarith)]

def budget (K C X : ℝ) := (40000 + 2*K) * amplitude C X ^ 2

lemma profile_bounds (hX : 8 ≤ X) (hC : 0 < C) (hK : 0 < K) (hT : 1 ≤ T) (htu : T ≤ X) :
    K * amplitude C X ^ 2 * T ≤ budget K C X * T ∧
    8 * L X ^ 2 + 2*(12800 * (amplitude C X)^2 * X) ≤ budget K C X * X ∧
    16*L X^2 * X + 2*(K * amplitude C X ^ 2 * X^2 / T) ≤ budget K C X * X^2 / T := by
  have hx : 0 < X := by linarith
  have ht : 0 < T := by linarith
  have he := pow_le_pow_left₀ (show 0 ≤ L X by linarith [one_L hX]) (amp_ge hC hX) 2
  have hz : 16*L X^2 + 2*(K * amplitude C X^2) ≤ budget K C X := by
    unfold budget
    linarith only [he, sq_nonneg (L X)]
  have hkm := mul_nonneg hK.le (sq_nonneg (amplitude C X))
  refine ⟨mul_le_mul_of_nonneg_right ?_ ht.le, ?_, ?_⟩
  · linarith only [hz, sq_nonneg (L X), hkm]
  · have hz' : 8*L X^2 + 2*(12800 * (amplitude C X)^2) ≤ budget K C X := by
      unfold budget
      linarith only [he, sq_nonneg (L X), hkm]
    linarith only [mul_le_mul_of_nonneg_right hz' hx.le,
      le_mul_of_one_le_right (sq_nonneg (L X)) (show 1 ≤ X by linarith)]
  · rw [← mul_div_assoc, add_div' _ _ _ ht.ne', div_le_div_iff_of_pos_right ht]
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg X),
      mul_le_mul_of_nonneg_left htu (show 0 ≤ L X^2 * X by positivity)]

theorem decompose (hs : SharpSpectrum) (hmell : SplitBound) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (X T : ℝ), 8 ≤ X → 1 ≤ T → T ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X → ∀ χ : DirichletCharacter ℂ q,
      ∃ G D : ℝ → ℂ, Profile (charCoeff χ) X T (budget K C X) G D := by
  obtain ⟨C,hC,hshift⟩ := hs
  obtain ⟨K,hK,hsplit⟩ := hmell
  refine ⟨C,K,hC,hK,?_⟩
  intro X T hX hT htu q _ hq χ
  obtain ⟨A,hA,ha,hsharp,hcut⟩ := hshift X hX q hq χ
  obtain ⟨G,D,hg,hd,hc,hlo,hhi⟩ := hsplit X (line X) T (amplitude C X) A hX
    (line_mem hX).1 (by linarith [(line_mem hX).2]) (line_cost hX) hT (amp_pos hC hX) hA ha
  obtain ⟨hl,he,hh⟩ := profile_bounds hX hC hK hT htu
  rw [intervalIntegral.integral_of_le (by linarith : X/8 ≤ 2*X)] at hlo
  refine ⟨G,D,hd,hc,hlo.trans hl,?_,?_⟩
  · intro x hx
    have hs' := pow_le_pow_left₀ (norm_nonneg _) (hsharp x hx) 2
    rw [hg]
    refine (sq_diff _ (synth (line X) A x) _).trans (le_trans ?_ he)
    linarith only [hs', hcut T hT x hx]
  · have hcg : ContinuousOn G (Ioi 0) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
    exact (high_bulk hX (Me.synth_cont _ hA) hcg hsharp hhi).trans hh

end Sharp
end
end GRHPillars
