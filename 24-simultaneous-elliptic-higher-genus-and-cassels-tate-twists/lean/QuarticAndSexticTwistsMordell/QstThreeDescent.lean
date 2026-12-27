module
public import QuarticAndSexticTwistsMordell.QstThreeHom

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

variable {F : Type} [Field F] [CharZero F]

/-- In the quadratic algebra F[T]/(T²−k), the cube of a+bT is v+T,
and the norm of a+bT is the prescribed abscissa u. -/
def threeKummer (k u v : F) : Prop :=
  ∃ a b : F, a ^ 2 - k * b ^ 2 = u ∧
    a ^ 3 + 3 * k * a * b ^ 2 = v ∧ 3 * a ^ 2 * b + k * b ^ 3 = 1

lemma threeKummer_out {k x y : F} (hx : x ≠ 0) (h : y ^ 2 = x ^ 3 + -27 * k) :
    threeKummer k (threeX (-27 * k) (1 / 3) x) (threeY (-27 * k) (1 / 3) x y) := by
  refine ⟨y / (3 * x), 3 / x, ?_, ?_, ?_⟩
  · unfold threeX
    field_simp
    rw [h]
    ring
  · unfold threeY
    field_simp
    linear_combination y * h
  · field_simp
    linear_combination h

lemma threeKummer_in {k u v : F} (h : threeKummer k u v) :
    ∃ x y : F, x ≠ 0 ∧ y ^ 2 = x ^ 3 + -27 * k ∧
      threeX (-27 * k) (1 / 3) x = u ∧ threeY (-27 * k) (1 / 3) x y = v := by
  obtain ⟨a, b, ha, hb, hc⟩ := h
  have hn : b ≠ 0 := by
    intro h₀
    simp [h₀] at hc
  refine ⟨3 / b, 9 * a / b, div_ne_zero (by norm_num) hn, ?_, ?_, ?_⟩
  · field_simp
    linear_combination 27 * hc
  · rw [← ha, threeX]
    field_simp
    linear_combination -27 * hc
  · rw [← hb, threeY]
    field_simp
    linear_combination -243 * a * hc

variable [DecidableEq F]

/-- Exact dual-isogeny image test, including u = 0 and both split and
nonsplit kernel characters. Neither a square root nor a cube root is assumed. -/
theorem threeDual_image_iff {k u v : F} (hk : k ≠ 0)
    (h : (threeModel k).Nonsingular u v) :
    (∃ P, threeDual hk P = Point.some u v h) ↔ threeKummer k u v := by
  constructor
  · rintro ⟨P, hp⟩
    cases P with
    | zero => exact (Point.some_ne_zero h hp.symm).elim
    | some x y h' =>
      by_cases hx : x = 0
      · rw [threeDual, threeMap, dite_eq_left hx] at hp
        exact (Point.some_ne_zero h hp.symm).elim
      rw [threeDual, threeMap, dite_eq_right hx, Point.some.injEq] at hp
      rw [← hp.1, ← hp.2]
      exact threeKummer_out hx (threeEquation h')
  · intro h'
    obtain ⟨x, y, hx, hxy, hu, hv⟩ := threeKummer_in h'
    have hs : (threeModel (-27 * k)).Nonsingular x y := threeSmooth (by simp [hk]) hxy
    refine ⟨Point.some x y hs, ?_⟩
    rw [threeDual, threeMap, dite_eq_right hx, Point.some.injEq]
    exact ⟨hu, hv⟩


omit [DecidableEq F] [CharZero F] in
lemma threeQuadraticCube {k : F} (z : QuadraticAlgebra F k 0) :
    z ^ 3 = ⟨z.re ^ 3 + 3 * k * z.re * z.im ^ 2, 3 * z.re ^ 2 * z.im + k * z.im ^ 3⟩ := by
  rw [pow_succ, sq]
  ext <;> simp <;> ring

theorem threeDual_quadratic {k u v : F} (hk : k ≠ 0)
    (h : (threeModel k).Nonsingular u v) :
    (∃ P, threeDual hk P = Point.some u v h) ↔
      ∃ z : QuadraticAlgebra F k 0, z.norm = u ∧ z ^ 3 = ⟨v, 1⟩ := by
  rw [threeDual_image_iff hk h]
  constructor
  · rintro ⟨a, b, hu, hv, he⟩
    refine ⟨⟨a, b⟩, ?_, ?_⟩
    · rw [QuadraticAlgebra.norm_def]
      dsimp only
      linear_combination hu
    · rw [threeQuadraticCube]
      exact congrArg₂ QuadraticAlgebra.mk hv he
  · rintro ⟨z, hu, hz⟩
    rw [QuadraticAlgebra.norm_def] at hu
    rw [threeQuadraticCube, QuadraticAlgebra.ext_iff] at hz
    exact ⟨z.re, z.im, by linear_combination hu, hz⟩

lemma threeNoRationalRoot {t : ℚ} (h : t ^ 3 + 3 * t = 2) : False := by
  have he : t ^ 3 = (2 : ℤ) + ((-3 : ℤ) : ℚ) * t := by push_cast; linarith
  have hd : t.den ^ 3 ∣ t.den := by
    rw [← Rat.den_pow, he]
    apply dvd_trans (Rat.add_den_dvd _ _)
    rw [Rat.den_intCast, one_mul]
    simpa using Rat.mul_den_dvd ((-3 : ℤ) : ℚ) t
  have hl := Nat.le_of_dvd t.den_pos hd
  have hd1 : t.den = 1 := by
    by_contra h'
    have h₂ : 2 ≤ t.den := by have := t.den_pos; omega
    nlinarith [Nat.pow_le_pow_left h₂ 2]
  rw [← (Rat.den_eq_one_iff _).mp hd1] at h
  have h' : t.num ^ 3 + 3 * t.num = 2 := by exact_mod_cast h
  rcases le_or_gt t.num 0 with hm | hm
  · have := (Odd.strictMono_pow (R := ℤ) (show Odd 3 by decide)).monotone hm
    nlinarith
  · have hh : 1 ≤ t.num := by omega
    have := (Odd.strictMono_pow (R := ℤ) (show Odd 3 by decide)).monotone hh
    nlinarith

lemma threePointTwo : (threeModel (2 : ℚ)).Nonsingular (-1) 1 := threeSmooth (by norm_num) (by norm_num)

/-- An explicit rational class outside the dual image in a nonsplit family. -/
theorem threeTwo_nonimage : ¬ ∃ P, threeDual (by norm_num : (2 : ℚ) ≠ 0) P =
    Point.some (-1) 1 threePointTwo := by
  rw [threeDual_image_iff]
  rintro ⟨a, b, ha, hb, _⟩
  apply threeNoRationalRoot (t := 2 * a)
  linear_combination 6 * a * ha + 2 * hb

end QuarticAndSexticTwistsMordell

