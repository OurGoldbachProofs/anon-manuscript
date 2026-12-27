module
public import CubicTwistsAndSumOfTwoCubes.CtcInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

open WeierstrassCurve Affine

lemma curveEq {b X Y : ℚ} (h : (cubic b).Nonsingular X Y) : Y^2 = X^3 + b := by
  simpa [equation_iff, cubic] using h.1

lemma regular {b X Y : ℚ} (hb : b ≠ 0) (h : Y^2 = X^3 + b) :
    (cubic b).Nonsingular X Y := by
  rw [nonsingular_iff', equation_iff]
  simp only [cubic, zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]
  refine ⟨h, ?_⟩
  by_cases hx : X = 0
  · subst X
    right
    have hy : Y ≠ 0 := by intro hy; simp [hy, Ne.symm hb] at h
    positivity
  · left
    positivity

lemma Xpos {n : ℕ} (hn : 0 < n) {X Y : ℚ}
    (h : Y^2 = X^3 - 432 * (n : ℚ)^2) : 0 < X := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  by_contra! he
  nlinarith [mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg X), sq_pos_of_pos hn']

lemma sum_ne {n : ℕ} (hn : 0 < n) {x y : ℚ} (h : x^3 + y^3 = n) : x+y ≠ 0 := by
  intro he
  have : (0 : ℚ) < n := by exact_mod_cast hn
  rw [show x = -y by linarith] at h
  linarith

def toX (n : ℕ) (x y : ℚ) := 12 * n / (x+y)
def toY (n : ℕ) (x y : ℚ) := 36 * n * (x-y) / (x+y)
def leftCube (n : ℕ) (X Y : ℚ) := (36 * n + Y) / (6 * X)
def rightCube (n : ℕ) (X Y : ℚ) := (36 * n - Y) / (6 * X)

lemma toCurve {n : ℕ} (hn : 0 < n) {x y : ℚ} (h : x^3 + y^3 = n) :
    (cubic (-432 * (n : ℚ)^2)).Nonsingular (toX n x y) (toY n x y) := by
  have hs := sum_ne hn h
  have : (0 : ℚ) < n := by exact_mod_cast hn
  apply regular (by positivity)
  unfold toX toY
  field_simp
  grind +ring

lemma fromCurve {n : ℕ} (hn : 0 < n) {X Y : ℚ}
    (h : Y^2 = X^3 - 432 * (n : ℚ)^2) :
    leftCube n X Y ^ 3 + rightCube n X Y ^ 3 = n := by
  have hx := Xpos hn h
  unfold leftCube rightCube
  field_simp
  grind +ring

lemma curveRound {n : ℕ} (hn : 0 < n) {X Y : ℚ} (hx : 0 < X) :
    toX n (leftCube n X Y) (rightCube n X Y) = X ∧
    toY n (leftCube n X Y) (rightCube n X Y) = Y := by
  have h : (0 : ℚ) < n := by exact_mod_cast hn
  have hs : leftCube n X Y + rightCube n X Y = 12*n / X := by
    unfold leftCube rightCube
    field_simp
    ring
  unfold toX toY
  rw [hs]
  unfold leftCube rightCube
  constructor <;> field_simp
  ring

lemma cubesRound {n : ℕ} (hn : 0 < n) {x y : ℚ} (h : x^3 + y^3 = n) :
    leftCube n (toX n x y) (toY n x y) = x ∧
    rightCube n (toX n x y) (toY n x y) = y := by
  have hs := sum_ne hn h
  have : (0 : ℚ) < n := by exact_mod_cast hn
  unfold leftCube rightCube toX toY
  constructor <;> field_simp <;> ring

lemma mirror (n : ℕ) (x y : ℚ) :
    toX n y x = toX n x y ∧ toY n y x = -toY n x y := by
  unfold toX toY
  rw [add_comm y x, ← neg_sub x y, mul_neg, neg_div]
  exact ⟨rfl, rfl⟩

lemma reflection {n : ℕ} {X Y : ℚ}
    (h : (cubic (-432 * (n : ℚ)^2)).Nonsingular X Y) :
    ∃ h' : (cubic (-432 * (n : ℚ)^2)).Nonsingular X (-Y),
      -Point.some X Y h = Point.some X (-Y) h' ∧
      leftCube n X (-Y) = rightCube n X Y ∧ rightCube n X (-Y) = leftCube n X Y := by
  have eq : (cubic (-432 * (n : ℚ)^2)).negY X Y = -Y := by simp [negY, cubic]
  refine ⟨eq ▸ (nonsingular_neg X Y).mpr h, ?_, by simp [leftCube, rightCube, sub_eq_add_neg]⟩
  rw [Point.neg_some, Point.some.injEq]
  exact ⟨rfl, eq⟩

lemma positiveArc {n : ℕ} (hn : 0 < n) {X Y : ℚ}
    (h : Y^2 = X^3 - 432 * (n : ℚ)^2) :
    (0 < leftCube n X Y ∧ 0 < rightCube n X Y) ↔
      432 * (n : ℚ)^2 ≤ X^3 ∧ X^3 < 1728 * (n : ℚ)^2 := by
  have hx := Xpos hn h
  have hm : 0 < 6*X := by positivity
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [leftCube, rightCube, div_pos_iff_of_pos_right hm, div_pos_iff_of_pos_right hm]
  constructor
  · rintro ⟨l,r⟩
    exact ⟨by nlinarith, by nlinarith [mul_pos l r]⟩
  · rintro ⟨_,r⟩
    constructor <;> nlinarith [sq_nonneg (36*(n:ℚ) + Y), sq_nonneg (36*(n:ℚ) - Y)]

theorem sum_iff_point {n : ℕ} (hn : 0 < n) : SumCubes n ↔ ∃ P : E n, P ≠ 0 := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨.some _ _ (toCurve hn h), Point.some_ne_zero _⟩
  · rintro ⟨P,hP⟩
    cases P with
    | zero => exact (hP rfl).elim
    | some X Y h =>
      exact ⟨_,_,fromCurve hn (by simpa [sub_eq_add_neg] using curveEq h : Y^2 = X^3 - 432*n^2)⟩

lemma fermat_one {x y : ℚ} (h : x^3 + y^3 = 1) :
    (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
  have inj := (show Odd 3 by decide).pow_injective (R := ℚ)
  by_cases hx : x = 0
  · exact .inr ⟨hx, inj (by simpa [hx] using h)⟩
  by_cases hy : y = 0
  · exact .inl ⟨inj (by simpa [hy] using h), hy⟩
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree x y 1 hx hy
    one_ne_zero (by simpa using h)).elim

end CubicTwistsAndSumOfTwoCubes
