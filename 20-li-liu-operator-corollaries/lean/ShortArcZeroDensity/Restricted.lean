module

public import ShortArcZeroDensity.Band

@[expose] public section

namespace ShortArcZeroDensity

/-- a is log_X of the test cardinality. e is -log_X of the normalized
height of the large spectrum. The cost includes the test height. -/
noncomputable def gain (a : ℝ) : ℝ := min (1/10) ((a-1/3)/2)

theorem trivial_layer {a e : ℝ} (h : gain a ≤ e) : -e ≤ -gain a := by linarith

theorem grid_layer {a e : ℝ} (he : 0 ≤ e) (hs : e ≤ gain a) :
    max (-1/3-e) (max (e-1/3) (e-a)) ≤ -gain a := by
  unfold gain at *
  have h := min_le_left (1/10 : ℝ) ((a-1/3)/2)
  have k := min_le_right (1/10 : ℝ) ((a-1/3)/2)
  apply max_le
  · linarith
  · apply max_le <;> linarith

theorem flat_layer {a e p : ℝ} (hs : e ≤ gain a) (hp : 1/3 ≤ p) :
    e+1-2*p-a ≤ -gain a := by
  unfold gain at *
  linarith [min_le_right (1/10 : ℝ) ((a-1/3)/2)]

/-- Set the row cutoff to v = eta X^(-p/2). Bound, in order,
the diagonal, the low rows, and the integral on high rows. -/
theorem schur_layer {a e p : ℝ} (hs : e ≤ gain a) (lo : 1/5 ≤ p) (hi : p ≤ 1/3) :
    let t := e+p/2
    max (p+e-a) (max (e-t) (t-p-e)) ≤ -gain a := by
  dsimp
  unfold gain at *
  have h := min_le_left (1/10 : ℝ) ((a-1/3)/2)
  have k := min_le_right (1/10 : ℝ) ((a-1/3)/2)
  apply max_le
  · linarith
  · apply max_le <;> linarith

theorem restricted_square (a : ℝ) :
    a - 2*gain a = max (1/3) (a-1/5) := by
  unfold gain
  rcases le_total (1/10 : ℝ) ((a-1/3)/2) with h|h
  · rw [min_eq_left h, max_eq_right (by linarith : 1/3 ≤ a-1/5)]
    linarith
  · rw [min_eq_right h, max_eq_left (by linarith : a-1/5 ≤ 1/3)]
    linarith

theorem exceptional_absorb {β a z : ℝ} (h : β < 1/5) (ha : a ≤ z)
    (hz : z ≤ β + max (1/3) (a-1/5)) :
    z ≤ 1/3 + β ∧ z < 3/8 + β := by
  rcases le_total (1/3 : ℝ) (a-1/5) with h'|h'
  · rw [max_eq_right h'] at hz; exfalso; linarith
  · rw [max_eq_left h'] at hz; constructor <;> linarith

#print axioms trivial_layer
#print axioms grid_layer
#print axioms flat_layer
#print axioms schur_layer
#print axioms restricted_square
#print axioms exceptional_absorb
end ShortArcZeroDensity
