module
public import CubicTwistsAndSumOfTwoCubes.CtcMaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

lemma height_quot {a b : ℤ} (hb : b ≠ 0) {M : ℕ}
    (ha : a^2 ≤ (M : ℤ)) (hd : b^2 ≤ (M : ℤ)) :
    H ((a : ℚ)/b) ^ 2 ≤ M := by
  rw [← Rat.divInt_eq_div, H]
  have h₁ := Nat.le_of_dvd (Int.natAbs_pos.mpr hb)
    (Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a b))
  have h₂ : (Rat.divInt a b).num.natAbs ≤ a.natAbs := by
    by_cases he : a = 0
    · simp [he]
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr he)
      (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a hb))
  simp only [Int.natAbs_natCast] at h₁
  have ha' : a.natAbs^2 ≤ M := by exact_mod_cast (Int.natAbs_sq a).le.trans ha
  have hd' : b.natAbs^2 ≤ M := by exact_mod_cast (Int.natAbs_sq b).le.trans hd
  rcases max_choice (Rat.divInt a b).num.natAbs (Rat.divInt a b).den with he|he
  · rw [he]
    exact (Nat.pow_le_pow_left h₂ _).trans ha'
  · rw [he]
    exact (Nat.pow_le_pow_left h₁ _).trans hd'

lemma denominator_square {X Y : ℚ} {n : ℕ} (h : Y^2 = X^3 - 432*(n:ℚ)^2) :
    ∃ b : ℕ, 0 < b ∧ X.den = b^2 ∧ Y.den = b^3 := by
  have eq : Y.den^2 = X.den^3 := by
    rw [← Rat.den_pow, h, show 432*(n:ℚ)^2 = ((432*(n:ℤ)^2 : ℤ) : ℚ) by push_cast; rfl,
      Rat.sub_intCast_den, Rat.den_pow]
  have hd : X.den ∣ Y.den := by
    rw [← Nat.factorization_le_iff_dvd X.den_ne_zero Y.den_ne_zero]
    intro p
    have e := congrArg (fun k : ℕ => k.factorization p) eq
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at e
    omega
  obtain ⟨b,hb⟩ := hd
  rw [hb, mul_pow, pow_succ X.den 2] at eq
  have ec := mul_left_cancel₀ (pow_ne_zero 2 X.den_ne_zero) eq
  have hp := X.den_pos
  rw [← ec] at hp
  refine ⟨b, Nat.pos_of_ne_zero (by intro e; simp [e] at hp), ec.symm, ?_⟩
  rw [hb, ← ec, pow_succ b 2]

lemma height_single {n : ℕ} (hn : 0 < n) {X Y : ℚ}
    (h : Y^2 = X^3 - 432*(n:ℚ)^2) :
    H (leftCube n X Y)^2 ≤ 36 * H X^3 := by
  obtain ⟨b,hb,hX,hY⟩ := denominator_square h
  have hx := Xpos hn h
  have hA := Rat.num_pos.mpr hx
  have h₁ : X = (X.num : ℚ) / (b : ℚ)^2 := by
    simpa [hX] using (Rat.num_div_den X).symm
  have h₂ : Y = (Y.num : ℚ) / (b : ℚ)^3 := by
    simpa [hY] using (Rat.num_div_den Y).symm
  have hi : Y.num^2 + 432*(n : ℤ)^2*(b : ℤ)^6 = X.num^3 := by
    rw [h₁,h₂] at h
    field_simp at h
    exact_mod_cast (show (Y.num : ℚ)^2 + 432*(n:ℚ)^2*(b:ℚ)^6 = (X.num:ℚ)^3 by linarith)
  have hb' : (b : ℤ)^2 ≤ X.num := by
    have hn' : (1 : ℤ) ≤ n := by omega
    have hn2 : (1 : ℤ) ≤ 432*(n:ℤ)^2 := by nlinarith
    refine (show Odd 3 by decide).strictMono_pow.le_iff_le.mp ?_
    nlinarith [mul_le_mul_of_nonneg_right hn2 (show 0 ≤ (b : ℤ)^6 by positivity)]
  have he : leftCube n X Y =
      (((36*(n : ℤ)*(b:ℤ)^3+Y.num : ℤ) : ℚ) / ((6 * X.num * (b:ℤ) : ℤ) : ℚ)) := by
    unfold leftCube
    conv_lhs => rw [h₁,h₂]
    push_cast
    field_simp
  have hm : X.num ≤ (H X : ℤ) := by
    exact Int.le_natAbs.trans (Int.ofNat_le.mpr (le_max_left _ _))
  have hh : X.num^3 ≤ (H X : ℤ)^3 := (show Odd 3 by decide).strictMono_pow.monotone hm
  rw [he]
  apply height_quot (by positivity)
  · push_cast
    nlinarith [show (0:ℤ) ≤ X.num^3 by positivity, sq_nonneg Y.num,
      sq_nonneg (36*(n:ℤ)*(b:ℤ)^3-Y.num)]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg X.num)]

theorem height_ceiling {n : ℕ} (hn : 0 < n) {X Y : ℚ}
    (h : Y^2 = X^3 - 432*(n:ℚ)^2) :
    (max (H (leftCube n X Y)) (H (rightCube n X Y)))^2 ≤ 36 * H X^3 := by
  have hl := height_single hn h
  have hr := height_single hn (X := X) (Y := -Y) (by rw [neg_sq,h])
  rw [show leftCube n X (-Y) = rightCube n X Y by simp [leftCube,rightCube,sub_eq_add_neg]] at hr
  rcases max_choice (H (leftCube n X Y)) (H (rightCube n X Y)) with e|e
  · rwa [e]
  · rwa [e]

theorem effective_minimum {D : StrongBSD} (G : EffectiveGenerators D)
    {n : ℕ} (hn : CubeFree n) (hr : 0 < D.rank n) :
    ∃ x y : ℚ, x^3 + y^3 = n ∧ (max (H x) (H y))^2 ≤ 36 * (G.ceiling n)^3 := by
  obtain ⟨P,hP,hb⟩ := G.small n hn hr
  cases P with
  | zero => exact (hP (by change IsOfFinAddOrder (0 : E n); simp)).elim
  | some X Y h =>
    have he : Y^2 = X^3 - 432*(n:ℚ)^2 := by simpa [sub_eq_add_neg] using curveEq h
    exact ⟨_,_,fromCurve hn.1 he,(height_ceiling hn.1 he).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))⟩

end CubicTwistsAndSumOfTwoCubes
