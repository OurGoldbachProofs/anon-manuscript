module
public import CubicTwistsAndSumOfTwoCubes.CtcTorsion
public import CubicTwistsAndSumOfTwoCubes.CtcQuartics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

open WeierstrassCurve Affine

lemma return_root {s w : ℚ} (hw : w ≠ 0)
    (h : w^2 - 18 - 27/w^2 = (2*s)^2) :
    ∃ t : ℚ, t ≠ 0 ∧ t^2+9+27/t^2 = w^2 := by
  have hp : 0 < 27/w^2 := by positivity
  have hu : 0 < w^2-9 := by nlinarith
  field_simp at h
  let t := (w^2-9+2*s*w)/2
  have he : t^2+9*t+27 = w^2*t := by
    unfold t
    linarith
  have ht : 0 < t := by nlinarith [sq_nonneg t]
  apply square_swap ht
  field_simp
  linarith

lemma euler_step {s y : ℚ} (hs : s ≠ 0) (he : s^2+9+27/s^2 = y^2) :
    ∃ t w : ℚ, t ≠ 0 ∧ t^2+9+27/t^2 = w^2 ∧
      (padicValRat 2 t).natAbs < (padicValRat 2 s).natAbs := by
  let u := 2*s^2 + 9 + 2*|s*y|
  have hu : 0 < u := by unfold u; positivity
  have eq : u - 18 - 27/u = (2*s)^2 := by
    field_simp at he ⊢
    unfold u
    nlinarith [sq_abs (s*y)]
  obtain ⟨w,hw,hw'⟩ := dual_square hu eq
  rw [hw'] at eq
  obtain ⟨t,ht,h⟩ := return_root hw eq
  refine ⟨t,w,ht,h,?_⟩
  have ht' := even_denom ht h
  have hs' := even_denom hs he
  have hv : padicValRat 2 27 = 0 := (outside_three (by decide : 2 ≠ 3)).2
  have e₁ := valuation_middle (x := t^2) 9 (by decide) (pow_ne_zero _ ht) (by decide)
    hv (by rw [padicValRat.pow]; omega)
  norm_num only [Int.cast_ofNat] at e₁
  rw [h, padicValRat.pow, padicValRat.pow] at e₁
  have hn : padicValRat 2 (-27) = 0 := (padicValRat.neg _).trans hv
  have e₂ := valuation_middle (x := w^2) (-18) (by decide) (pow_ne_zero _ hw) (by decide)
    hn (by rw [padicValRat.pow]; omega)
  rw [show w^2 + ((-18:ℤ):ℚ) + -27/w^2 = (2*s)^2 by push_cast; rw [neg_div]; linarith,
    padicValRat.pow,padicValRat.pow,padicValRat.mul (by decide) hs] at e₂
  have : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  omega

theorem euler_descent {x y : ℚ} (hx : 0 < x) (h : x + 9 + 27/x = y^2) : False := by
  classical
  obtain ⟨s,hs,he⟩ := square_swap hx h
  let P := fun n : ℕ => ∃ t w : ℚ, t ≠ 0 ∧ t^2+9+27/t^2 = w^2 ∧
    (padicValRat 2 t).natAbs = n
  have ex : ∃ n, P n := ⟨_,s,y,hs,he,rfl⟩
  obtain ⟨a,b,ha,hb,eq⟩ := Nat.find_spec ex
  obtain ⟨c,d,hc,hd,lt⟩ := euler_step ha hb
  rw [eq] at lt
  exact (Nat.find_min ex lt) ⟨c,d,hc,hd,rfl⟩

theorem E_two_affine {X Y : ℚ} (h : Y^2 = X^3 - 432*(2:ℚ)^2) : X = 12 ∧ Y = 0 := by
  have hl : 12 ≤ X := by
    apply (show Odd 3 by decide).strictMono_pow.le_iff_le.mp
    nlinarith
  rcases hl.eq_or_lt with hx|hx
  · exact ⟨hx.symm, by rw [← hx] at h; nlinarith⟩
  have hp : 0 < X/4-3 := by linarith
  exfalso
  apply euler_descent hp (y := Y/(8*(X/4-3)))
  generalize he : X/4-3 = a at hp ⊢
  field_simp
  grind +ring

theorem euler_two {x y : ℚ} (h : x^3 + y^3 = 2) : x = 1 ∧ y = 1 := by
  have he : x^3+y^3 = ((2:ℕ):ℚ) := by simpa
  have e := curveEq (toCurve (by decide : 0 < 2) he)
  obtain ⟨hX,hY⟩ := E_two_affine (X := toX 2 x y) (Y := toY 2 x y)
    (by norm_num at e ⊢; linarith)
  have eq := cubesRound (by decide : 0 < 2) he
  rw [hX,hY] at eq
  norm_num [leftCube,rightCube] at eq
  exact ⟨eq.1.symm,eq.2.symm⟩

lemma two_finite (P : E 2) : IsOfFinAddOrder P := by
  cases P with
  | zero => change IsOfFinAddOrder (0 : E 2); simp
  | some X Y h =>
    have he := curveEq h
    obtain ⟨rfl,rfl⟩ := E_two_affine (X := X) (Y := Y) (by norm_num at he ⊢; linarith)
    exact (AddCommGroup.mem_torsion _).mp (by rw [two_torsion]; exact AddSubgroup.mem_zmultiples _)

end CubicTwistsAndSumOfTwoCubes
