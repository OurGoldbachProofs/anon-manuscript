module

public import EffectiveMordellLangAndChabauty.MordellLangInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

open scoped RealInnerProductSpace

variable {G : Type*} [AddCommGroup G] {g r : ℕ}
  {v : G →+ RankSpace r} {S : Set G} {C L : ℝ}

/-- Radial projection off the origin. -/
noncomputable def rayUnit (x : RankSpace r) : RankSpace r := ‖x‖⁻¹ • x

lemma rayUnitNorm {x : RankSpace r} (hx : 0 < ‖x‖) : ‖rayUnit x‖ = 1 := by
  rw [rayUnit, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx.ne']

lemma chordCosine {x y : RankSpace r} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (hd : dist (rayUnit x) (rayUnit y) < 1 / 2) :
    (7 / 8 : ℝ) * ‖x‖ * ‖y‖ < ⟪x, y⟫ := by
  have h := pow_lt_pow_left₀ hd dist_nonneg (by decide : (2 : ℕ) ≠ 0)
  rw [dist_eq_norm_sub, norm_sub_sq_real, rayUnitNorm hx, rayUnitNorm hy] at h
  have hi : (7 / 8 : ℝ) < ⟪rayUnit x, rayUnit y⟫ := by linarith only [h]
  rw [rayUnit, rayUnit, real_inner_smul_left, real_inner_smul_right] at hi
  field_simp at hi
  linarith only [hi]

/-- The elementary quadratic step. The most restrictive genus is two. -/
lemma mumfordScalarGap {a b z : ℝ} (ga : 2 ≤ g)
    (ha : 0 < a) (hab : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b)
    (hc : 16 * C ≤ a ^ 2) (hl : (16 * L) ^ 2 ≤ a ^ 2) (sl : 0 ≤ L)
    (angle : 7 / 8 * a * b < z)
    (height : z ≤ (a ^ 2 + b ^ 2) / (2 * g) + C + L * (a + b)) :
    4 * a ^ 2 < b ^ 2 := by
  by_contra! h
  have hab' : a ≤ b := le_of_sq_le_sq hab hb
  have hba : b ≤ 2 * a :=
    le_of_sq_le_sq (by linarith only [h]) (by positivity)
  have hg : (4 : ℝ) ≤ 2 * g := by
    have h₂ : (2 : ℝ) ≤ g := by exact_mod_cast ga
    linarith only [h₂]
  have main := div_le_div_of_nonneg_left
    (show 0 ≤ a ^ 2 + b ^ 2 by positivity) (by norm_num : (0 : ℝ) < 4) hg
  have quad := mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ 2 * b - a by linarith only [ha, hab'])
  have lin := mul_le_mul_of_nonneg_right (le_of_sq_le_sq hl ha.le) ha.le
  have err := mul_le_mul_of_nonneg_left hba sl
  have ord := mul_le_mul_of_nonneg_left hab' ha.le
  linarith only [height, angle, main, quad, hc, lin, err, ord]

/-- Exponential gap for the squared norm of distinct points in one cone.
For an ordered sequence the height grows by a factor greater than four. -/
theorem mumfordExponentialGap (diag : MumfordDiagonal v S g C L)
    {P Q : G} (hp : P ∈ S) (hq : Q ∈ S) (hne : P ≠ Q)
    (hpos : 0 < ntSquare v P) (horder : ntSquare v P ≤ ntSquare v Q)
    (hc : 16 * C ≤ ntSquare v P) (hl : (16 * L) ^ 2 ≤ ntSquare v P)
    (angle : 7 / 8 * ‖v P‖ * ‖v Q‖ < ⟪v P, v Q⟫) :
    4 * ntSquare v P < ntSquare v Q := by
  have hn : 0 < ‖v P‖ := lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp hpos).symm
  exact mumfordScalarGap diag.genus hn horder (norm_nonneg _) hc hl diag.slope
    angle (diag.estimate P hp Q hq hne)

lemma shellSeparation (diag : MumfordDiagonal v S g C L)
    {T : ℝ} (ht : 0 < T) (hc : 16 * C ≤ T) (hl : (16 * L) ^ 2 ≤ T)
    {P Q : G} (hp : P ∈ S) (hq : Q ∈ S) (hne : P ≠ Q)
    (lo : T ≤ ntSquare v P) (ord : ntSquare v P ≤ ntSquare v Q)
    (hi : ntSquare v Q ≤ 4 * T) :
    1 / 2 ≤ dist (rayUnit (v P)) (rayUnit (v Q)) := by
  by_contra! h
  have h₁ : 0 < ‖v P‖ := lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp (ht.trans_le lo)).symm
  have h₂ : 0 < ‖v Q‖ :=
    lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp ((ht.trans_le lo).trans_le ord)).symm
  have gap := mumfordExponentialGap diag hp hq hne (ht.trans_le lo) ord
    (hc.trans lo) (hl.trans lo) (chordCosine h₁ h₂ h)
  linarith only [lo, gap, hi]

/-- On a finite ordered chain of close rays the gain compounds. -/
theorem mumfordChain (diag : MumfordDiagonal v S g C L) (u : ℕ → G) (n : ℕ)
    (initial : 0 < ntSquare v (u 0))
    (hc : 16 * C ≤ ntSquare v (u 0)) (hl : (16 * L) ^ 2 ≤ ntSquare v (u 0))
    (points : ∀ i ≤ n, u i ∈ S)
    (step : ∀ i < n, u i ≠ u (i + 1) ∧ ntSquare v (u i) ≤ ntSquare v (u (i + 1)) ∧
      7 / 8 * ‖v (u i)‖ * ‖v (u (i + 1))‖ < ⟪v (u i), v (u (i + 1))⟫) :
    4 ^ n * ntSquare v (u 0) ≤ ntSquare v (u n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have lower := ih (fun i hi => points i (by omega)) (fun i hi => step i (by omega))
    have up : ntSquare v (u 0) ≤ ntSquare v (u n) :=
      (le_mul_of_one_le_left initial.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))).trans lower
    obtain ⟨hne, ord, angle⟩ := step n (by omega)
    have gap := mumfordExponentialGap diag (points n (by omega)) (points _ le_rfl)
      hne (initial.trans_le up) ord (hc.trans up) (hl.trans up) angle
    rw [pow_succ']
    linarith only [lower, gap]


#print axioms rayUnitNorm
#print axioms chordCosine
#print axioms mumfordScalarGap
#print axioms mumfordExponentialGap
#print axioms shellSeparation
#print axioms mumfordChain

end EffectiveMordellLangAndChabauty
