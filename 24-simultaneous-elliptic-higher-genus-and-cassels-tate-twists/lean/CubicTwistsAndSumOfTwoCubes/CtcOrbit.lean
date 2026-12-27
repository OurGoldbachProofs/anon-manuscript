module
public import CubicTwistsAndSumOfTwoCubes.CtcVelu
public import CubicTwistsAndSumOfTwoCubes.CtcValuation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

open WeierstrassCurve Affine

def ratio {n : ℕ} : E n → ℚ
  | .zero => 0
  | .some _ y _ => y / (36*n)

lemma vy_formula {b x y : ℚ} (h : (cubic b).Nonsingular x y) (u : ℚ) :
    vy u x y = y * (y^2-9*b) / (u^3*(y^2-b)) := by
  unfold vy
  rw [curveEq h]
  ring

lemma first_formula {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (h : (cubic (-432*(n : ℚ)^2)).Nonsingular x y) :
    vy 3 x y = 4*n*first (y/(36*n)) := by
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  rw [vy_formula h]
  generalize he : y/(36*n) = r
  have hy : y = 36*n*r := by field_simp at he; linarith
  rw [hy, first]
  have hd : 0 < 3*r^2+1 := by positivity
  rw [show (36*(n : ℚ)*r)^2 - -432*n^2 = 432*n^2*(3*r^2+1) by ring]
  field_simp
  ring

lemma second_formula {n : ℕ} (hn : 0 < n) {x y s : ℚ}
    (h : (cubic (16*(n : ℚ)^2)).Nonsingular x y) (hy : y = 4*n*s) (hs : s^2 ≠ 1) :
    vy 1 x y / (36*n) = second s := by
  have hp : (0 : ℚ) < n := by exact_mod_cast hn
  have hd := sub_ne_zero.mpr hs
  rw [vy_formula h, hy, second,
    show (4*(n : ℚ)*s)^2 - 16*n^2 = 16*n^2*(s^2-1) by ring]
  generalize he : s^2-1 = a at hd ⊢
  field_simp
  ring

lemma ratio_triple {n : ℕ} (hn : 0 < n) {P : E n}
    (hr : ratio P ≠ 0) (he : ratio P ^ 2 ≠ 1) :
    ratio ((3 : ℕ) • P) = second (first (ratio P)) := by
  rw [← dual_phi hn P]
  cases P with
  | zero => exact (hr rfl).elim
  | some x y h =>
    have hx : x ≠ 0 := (Xpos hn (X := x) (Y := y)
      (by simpa [sub_eq_add_neg] using curveEq h)).ne'
    have hs := first_unit he
    have hy := first_formula hn h
    have hz : vx 3 x y ≠ 0 := by
      intro e
      unfold vx at e
      have eq := curveEq h
      have : 4*y^2-3*x^3 = 0 := (div_eq_zero_iff.mp e).resolve_right (by positivity)
      apply he
      change (y/(36*n))^2 = 1
      have hp : (0 : ℚ) < n := by exact_mod_cast hn
      field_simp
      linarith
    unfold dual phi
    rw [velu_some _ _ _ h hx, velu_some _ _ _ _ hz]
    exact second_formula hn (velu_regular (c := 16*(n:ℚ)^2) (u := 3) (by positivity)
      (by decide) (by ring) h hx) hy hs

lemma growth_forces_infinite {G : Type} [AddCommGroup G] (P : G) (good : G → Prop)
    (size : G → ℕ) (hp : good P)
    (step : ∀ Q, good Q → good ((3 : ℕ) • Q) ∧ size Q < size ((3 : ℕ) • Q)) :
    ¬IsOfFinAddOrder P := by
  classical
  intro fin
  let S := fin.finite_multiples.toFinset.filter good
  have mem (Q : G) : Q ∈ S ↔ Q ∈ AddSubmonoid.multiples P ∧ good Q := by simp [S]
  have hP : P ∈ S := (mem P).mpr ⟨AddSubmonoid.mem_multiples P, hp⟩
  obtain ⟨Q,hQ,hmax⟩ := S.exists_max_image size ⟨P,hP⟩
  obtain ⟨hm,hg⟩ := (mem Q).mp hQ
  have h3 := step Q hg
  exact (not_lt_of_ge (hmax _ ((mem _).mpr ⟨(AddSubmonoid.multiples P).nsmul_mem hm 3,
    h3.1⟩))) h3.2

theorem torsion_ratio {n : ℕ} (hn : 0 < n) {P : E n} (hf : IsOfFinAddOrder P) :
    ratio P = 0 ∨ ratio P ^ 2 = 1 := by
  by_contra! h
  refine growth_forces_infinite P (fun Q => ratio Q ≠ 0 ∧ ratio Q ^ 2 ≠ 1)
    (fun Q => (padicValRat 3 (ratio Q)).natAbs) h ?_ hf
  intro Q hQ
  rw [ratio_triple hn hQ.1 hQ.2]
  exact and_assoc.mpr (escape_three hQ.1 hQ.2)

lemma ratio_zero {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (h : (cubic (-432*(n:ℚ)^2)).Nonsingular x y) (hz : ratio (n := n) (.some x y h) = 0) :
    y = 0 ∧ (x/12)^3 = (n:ℚ)^2 / 4 := by
  change y / (36*n) = 0 at hz
  have hy := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
  refine ⟨hy, ?_⟩
  have eq := curveEq h
  rw [hy] at eq
  linarith

lemma ratio_unit {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (h : (cubic (-432*(n:ℚ)^2)).Nonsingular x y)
    (hz : ratio (n := n) (.some x y h) ^ 2 = 1) :
    y^2 = (36*n : ℚ)^2 ∧ (x/12)^3 = (n:ℚ)^2 := by
  change (y / (36*n))^2 = 1 at hz
  field_simp at hz
  constructor <;> linarith [curveEq h]

end CubicTwistsAndSumOfTwoCubes
