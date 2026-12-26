module
public import LocalGeometry

@[expose] public section
namespace DilationWindows

/-- On a dyadic class of upper cells, z pays for the number of cells,
and s for the local density. -/
theorem collision_budget {r z s : ℝ} (hz : 0 ≤ z)
    (pairs : z+s ≤ 2*r) :
    z+4*s ≤ 8*r ∧ z+2*s ≤ 4*r ∧ s ≤ 2*r := by
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- The gcd and the density of the common row set are charged together. -/
theorem gcd_budget {s h d : ℝ} (hg : 0 ≤ h)
    (common : h+d ≤ 2*s) :
    h+2*d ≤ 4*s ∧ d ≤ 2*s := by
  refine ⟨?_,?_⟩ <;> linarith

theorem two_column_transfer {r z s d h u : ℝ}
    (hz : 0 ≤ z) (hg : 0 ≤ h)
    (pairs : z+s ≤ 2*r) (common : h+d ≤ 2*s) :
    z+d+(h+d)+r ≤ 9*r ∧ z+d+r ≤ 5*r ∧
    h+d ≤ 4*r ∧ u+h+d ≤ u+4*r := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem block_pruning {A K s H : ℝ}
    (enough : s < H) (size : 0 ≤ K) :
    A+(A-H)+(H-s-K) ≤ 2*A-s ∧ 0 < H-s := by
  constructor <;> linarith

/-- Retain a common anchor column. One additional choice costs one row density. -/
theorem extension {A s H d h loss : ℝ}
    (good : A-d+(H-s) ≤ H+(A-loss))
    (far : H-s ≤ h) :
    loss ≤ d+s ∧ H-h ≤ s := by
  constructor <;> linarith

theorem error_step {e h H s : ℝ} (far : H-s ≤ h) :
    e+s-h ≤ e+2*s-H := by linarith

theorem anchor_transfer {r z s : ℝ} (hz : 0 ≤ z)
    (pairs : z+s ≤ 2*r) :
    z+4*s+s ≤ 10*r ∧ z+6*s+s ≤ 14*r ∧
    z+4*s+r ≤ 9*r ∧ s ≤ 2*r ∧ 2*s ≤ 4*r := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

/-- Units of one twenty-thousandth of a power. -/
theorem short_sequence {m : ℝ} (lo : 4200 ≤ m) (hi : m ≤ 5600) :
    4400-3*8 > 4300 ∧
    4400+min m 4300-2*8 > m+4*8 ∧ 2*8 < m := by
  rcases le_total m 4300 with h|h
  · rw [min_eq_left h]; refine ⟨?_,?_,?_⟩ <;> linarith
  · rw [min_eq_right h]; refine ⟨?_,?_,?_⟩ <;> linarith

theorem long_sequence {m : ℝ} (lo : 5600 ≤ m) (hi : m ≤ 7800) :
    2200-3*8 > (2100:ℝ) ∧
    2200+2100-2*8 > 4200+4*8 ∧
    2200+4200-2*8 > 6300+5*8 ∧
    2200+min m 6300-2*8 > m+6*8 ∧ 2*8 < m := by
  rcases le_total m 6300 with h|h
  · rw [min_eq_left h]; refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [min_eq_right h]; refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem last_sequence {m : ℝ} (lo : 4200 ≤ m) (hi : m ≤ 5600) :
    10000-176-3*720 > (7600:ℝ) ∧ 7600 < 2*m ∧
    10000-176+7600-2*720 > 2*m+4*720 ∧ 2*720 < 7600 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem first_scale {m : ℝ} (lo : 3000 ≤ m) (hi : m ≤ 4200) :
    m+2*8 < 10000-m ∧ m+16+4*32 < 10000 ∧
    2*m+144+4*288 < 10000 ∧ 10000+1440 < 4*m := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem second_scale {m : ℝ} (lo : 4200 ≤ m) (hi : m ≤ 5600) :
    m+16+4*40 < 10000 ∧ 10000+3240 < 4*m := by
  constructor <;> linarith

theorem third_scale {m : ℝ} (lo : 5600 ≤ m) (hi : m ≤ 7800) :
    m+16+4*56 < 10000 ∧ 10000+280 < 2*m := by
  constructor <;> linarith

#print axioms collision_budget
#print axioms gcd_budget
#print axioms two_column_transfer
#print axioms block_pruning
#print axioms extension
#print axioms error_step
#print axioms anchor_transfer
#print axioms short_sequence
#print axioms long_sequence
#print axioms last_sequence
#print axioms first_scale
#print axioms second_scale
#print axioms third_scale

end DilationWindows
