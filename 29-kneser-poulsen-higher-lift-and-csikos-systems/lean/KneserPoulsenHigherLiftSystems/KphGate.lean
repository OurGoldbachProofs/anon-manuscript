import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Nine

abbrev V := ℝ × ℝ × ℝ
abbrev X := Fin 6 → ℝ

def P : Fin 9 → V :=
  ![(4,0,0),(-4,0,0),(0,0,0),(10,0,0),(20,1,0),(30,0,1),
    (40,0,0),(50,0,0),(-150,-1,-1)]

def Q : Fin 9 → V :=
  ![(2,0,0),(-2,0,0),(0,0,0),(-1,0,0),(1,0,0),(1/2,0,0),
    (0,1,0),(0,0,1),(-1/2,-1,-1)]

def sq (p : V) : ℝ := p.1^2 + p.2.1^2 + p.2.2^2

def weights (e : ℝ) : Fin 9 → ℝ :=
  ![256,256,246-e/2500,593/2,447,5573/8,2093/2,2993/2,91985/8]

def Side (e : ℝ) : Prop := e = 1 ∨ e = -1

set_option maxHeartbeats 4000000 in
theorem all_edges (i j : Fin 9) (h : i ≠ j) :
    0 < sq (Q i - Q j) ∧ sq (Q i - Q j) ≤ 16 ∧ 16 ≤ sq (P i - P j) ∧
      4 * sq (Q i - Q j) ≤ sq (P i - P j) := by
  fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [P,Q,sq]

theorem positive_weights {e : ℝ} (he : Side e) (i : Fin 9) :
    0 < weights e i := by
  rcases he with rfl | rfl <;> fin_cases i <;> norm_num [weights]

/-- Difference of powers relative to the first apex on the bisector.
The scaled target axial coordinate is minus twice the source axial coordinate. -/
def gap (e : ℝ) (x : X) (i : Fin 9) : ℝ :=
  (1-x 0)*sq (P i) + x 0*sq (Q i) - weights e i - (16 - 12*x 0 - 256) -
  2*((P i).1*x 1 + (P i).2.1*x 2 + (P i).2.2*x 3 +
    (Q i).1*(-2*x 1) + (Q i).2.1*x 4 + (Q i).2.2*x 5)

def slack (e : ℝ) (x : X) : Fin 9 → ℝ :=
  ![0,0,12*(x 0-1/2+e/30000),
    87*(1/2-x 0)-24*x 1,
    388*(1/2-x 0)-2*(18*x 1+x 2),
    3555/4*(1/2-x 0)-2*(29*x 1+x 3),
    1587*(1/2-x 0)-2*(40*x 1+x 4),
    2487*(1/2-x 0)-2*(50*x 1+x 5),
    89951/4*(1/2-x 0)+2*(149*x 1+x 2+x 3+x 4+x 5)]

theorem gap_eq_slack (e : ℝ) (x : X) (i : Fin 9) : gap e x i = slack e x i := by
  fin_cases i <;> norm_num [gap,slack,P,Q,sq,weights] <;> ring

/-- Closed power conditions before the common radial cutoff. -/
def region (e : ℝ) : Set X := {x | ∀ i, 0 ≤ e * gap e x i}

def pen (e : ℝ) (x : X) (i : Fin 9) := e * slack e x i

theorem budget (e : ℝ) (x : X) :
    pen e x 3 + pen e x 4 + pen e x 5 + pen e x 6 + pen e x 7 + pen e x 8 =
      (55851/2)* (e*(1/2-x 0)) := by
  norm_num [pen,slack]
  ring

theorem pen_nonneg {e : ℝ} {x : X} (hx : x ∈ region e) (i : Fin 9) :
    0 ≤ pen e x i := by
  unfold pen
  rw [← gap_eq_slack]
  exact hx i

theorem time_gate {e : ℝ} (he : Side e) {x : X} (hx : x ∈ region e) :
    0 ≤ e*(1/2-x 0) ∧ e*(1/2-x 0) ≤ 1/30000 := by
  have hg := pen_nonneg hx 2
  constructor
  · linarith only [budget e x, pen_nonneg hx 3, pen_nonneg hx 4, pen_nonneg hx 5,
      pen_nonneg hx 6, pen_nonneg hx 7, pen_nonneg hx 8]
  · rcases he with rfl | rfl <;> norm_num [pen,slack] at hg <;> linarith

theorem small_pen {e : ℝ} (he : Side e) {x : X} (hx : x ∈ region e)
    (i : Fin 9) (hi : 3 ≤ i) : pen e x i ≤ 1 := by
  have hsum : pen e x 3 + pen e x 4 + pen e x 5 + pen e x 6 +
      pen e x 7 + pen e x 8 ≤ 1 := by
    rw [budget]
    linarith only [(time_gate he hx).2]
  have n3 := pen_nonneg hx 3
  have n4 := pen_nonneg hx 4
  have n5 := pen_nonneg hx 5
  have n6 := pen_nonneg hx 6
  have n7 := pen_nonneg hx 7
  have n8 := pen_nonneg hx 8
  fin_cases i <;> norm_num at hi <;> norm_num <;> linarith

theorem strip_bound {e : ℝ} (he : Side e) {x : X} (hx : x ∈ region e)
    {i : Fin 9} (hi : 3 ≤ i) {d u : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 30000)
    (h : slack e x i = d*(1/2-x 0) - 2*u) : |u| ≤ 1/2 := by
  have ha := pen_nonneg hx i
  have hb := small_pen he hx i hi
  unfold pen at ha hb
  rw [h] at ha hb
  have h₁ := mul_nonneg hd (time_gate he hx).1
  have h₂ := mul_le_mul hd' (time_gate he hx).2 (time_gate he hx).1
    (show (0:ℝ) ≤ 30000 by norm_num)
  rcases he with rfl | rfl <;> apply abs_le.mpr <;> constructor <;>
    linarith only [ha,hb,h₁,h₂]

theorem coordinates {e : ℝ} (he : Side e) {x : X} (hx : x ∈ region e) :
    1/3 ≤ x 0 ∧ x 0 ≤ 2/3 ∧ |x 1| ≤ 1/20 ∧ |x 2| ≤ 3/2 ∧ |x 3| ≤ 2 ∧
    |x 4| ≤ 5/2 ∧ |x 5| ≤ 3 := by
  have ht := time_gate he hx
  have a := strip_bound he hx (i := 3) (by decide) (d := 87) (u := 12*x 1)
    (by norm_num) (by norm_num) (by norm_num [slack]; ring)
  have b := strip_bound he hx (i := 4) (by decide) (d := 388) (u := 18*x 1+x 2)
    (by norm_num) (by norm_num) (by norm_num [slack])
  have c := strip_bound he hx (i := 5) (by decide) (d := 3555/4) (u := 29*x 1+x 3)
    (by norm_num) (by norm_num) (by norm_num [slack])
  have f := strip_bound he hx (i := 6) (by decide) (d := 1587) (u := 40*x 1+x 4)
    (by norm_num) (by norm_num) (by norm_num [slack])
  have g := strip_bound he hx (i := 7) (by decide) (d := 2487) (u := 50*x 1+x 5)
    (by norm_num) (by norm_num) (by norm_num [slack])
  simp only [abs_le] at a b c f g ⊢
  have t : 1/3 ≤ x 0 ∧ x 0 ≤ 2/3 := by
    rcases he with rfl | rfl <;> constructor <;> linarith only [ht]
  exact ⟨t.1,t.2, by constructor <;> linarith only [a], by constructor <;> linarith only [a,b],
    by constructor <;> linarith only [a,c], by constructor <;> linarith only [a,f],
    by constructor <;> linarith only [a,g]⟩

end Nine

end KneserPoulsenHigherLiftSystems
