import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NonAbelianChebotarevPrimes.MellinBounds

noncomputable def tent (h t : ℝ) : ℝ := max 0 (min t (2*h-t))

theorem tentPos (h t : ℝ) : 0 < tent h t ↔ 0 < t ∧ t < 2*h := by
  simp [tent, lt_min_iff, sub_pos]

theorem tentBound (h t : ℝ) (hh : 0 ≤ h) : tent h t ≤ h := by
  unfold tent
  apply max_le hh
  rcases le_total t h with hx|hx
  · exact (min_le_left _ _).trans hx
  · exact (min_le_right _ _).trans (by linarith)

theorem lorentzCap (h u s K : ℝ) (hh : 0 < h)
    (hs : s = 2 / h) (h₀ : K ≤ h) (h₁ : K * u ≤ 4 / h) :
    K * (s^2 + u) ≤ 4 * s := by
  rw [mul_add]
  calc
    _ ≤ h * s^2 + 4 / h := add_le_add (mul_le_mul_of_nonneg_right h₀ (sq_nonneg s)) h₁
    _ = _ := by rw [hs]; field_simp; ring

def formula (mass main zero trivial powers bad : ℝ) : Prop :=
  mass = main - zero - trivial - powers - bad

theorem positiveMass (mass main zero trivial powers bad a b c d : ℝ)
    (eq : formula mass main zero trivial powers bad)
    (hz : zero ≤ a) (ht : trivial ≤ b) (hp : powers ≤ c) (hr : bad ≤ d)
    (enough : a + b + c + d < main) : 0 < mass := by
  unfold formula at eq
  linarith

theorem detect {α : Type} (P : α → Prop) (mass : ℝ)
    (support : (∀ u, ¬ P u) → mass = 0) (pos : 0 < mass) : ∃ u, P u := by
  by_contra! h
  exact pos.ne' (support h)

theorem rootBudget (r A B E : ℝ) (hr : 0 < r) (hE : 0 ≤ E)
    (h : (B + E) / A < r) (ha : 0 < A) (hr' : 1 ≤ r) :
    r * B + E < A * r^2 := by
  have s := mul_lt_mul_of_pos_left ((div_lt_iff₀ ha).mp h) hr
  nlinarith only [s, mul_nonneg (sub_nonneg.mpr hr') hE]

theorem leastTest (mass A r Z T R M z t p b : ℝ)
    (eq : formula mass (A * r^2) z t p b)
    (hz : z ≤ r * Z) (ht : t ≤ 8*T)
    (hp : p ≤ 8 * R * r) (hb : b ≤ R*M)
    (ha : 0 < A) (hr : 1 ≤ r) (he : 0 ≤ 8*T + R*M)
    (enough : (Z + 8*R + (8*T + R*M)) / A < r) : 0 < mass := by
  apply positiveMass _ _ _ _ _ _ _ _ _ _ eq hz ht hp hb
  linarith only [rootBudget r A (Z+8*R) (8*T+R*M) (by linarith) he enough ha hr]

theorem tighterRoot (A r B E : ℝ) (ha : 0 < A) :
    r * B + E < A * r^2 ↔ B^2 + 4*A*E < (2*A*r-B)^2 := by
  have h : 4*A*(r*B+E) < 4*A*(A*r^2) ↔ r*B+E < A*r^2 :=
    mul_lt_mul_iff_right₀ (by positivity)
  constructor
  · intro s
    linarith only [h.mpr s]
  · intro s
    apply h.mp
    linarith only [s]

theorem intervalTest (mass y h X r Z T R M main z t p b : ℝ)
    (eq : formula mass main z t p b)
    (hy : y ≤ 2*h*X) (hm : h*X/2 ≤ main)
    (hz : z ≤ r*Z) (ht : t ≤ 2*h*T)
    (hp : p ≤ 2*h*R*r) (hb : b ≤ h*R*M)
    (enough : 4 * (r*Z + 2*h*T + 2*h*R*r + h*R*M) < y) : 0 < mass := by
  apply positiveMass _ _ _ _ _ _ _ _ _ _ eq hz ht hp hb
  linarith only [hy, hm, enough]

theorem classCut (c g m d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    g^2 / c * m^2 < d^2 ↔ g^2 * (m/d)^2 < c := by
  field_simp

theorem proposedCut (c g m d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    g / c * m^2 < d^2 ↔ g * (m/d)^2 < c := by
  field_simp

theorem dimensionLoss (w logQ degree : ℝ) (hw : 0 ≤ w) (hq : 0 ≤ logQ)
    (hd : 1 ≤ degree) : w * logQ ≤ degree * w * logQ := by
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hw hd) hq

theorem combineBeforeNorm (a b cost : ℝ) (h : 0 ≤ cost) :
    |a+b| * cost ≤ |a| * cost + |b| * cost := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le a b) h

end NonAbelianChebotarevPrimes.MellinBounds
