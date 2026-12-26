module
public import PrimeDilation.Bounds
public import PrimeDilation.MainScale
public import PrimeDilation.Slots
@[expose] public section
namespace PrimeDilation

/-- The measure, moment, and required weighted mass concern the same level. -/
theorem weighted_level {x u e β m n : ℝ} (hn : n = 1+x-u)
    (vol : n ≤ 2-m+4*e) (mom : n+2*(3-x)-2 ≤ 19/4)
    (want : 2-β ≤ n+3-x-2-2*e) (mass : 124/169+2*β < m) :
    1/4 ≤ x+u ∧ x-1/5+u < 56/845 ∧ u+2*e ≤ β ∧
    47/10 < 2*(2-β)+m := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem schur_gap {p u e β m : ℝ}
    (cost : u+2*e ≤ β) (mass : 124/169+2*β < m)
    (lo : 2*β < p) (hi : p < 124/169+u) :
    4*e+p-m < -u ∧ 2*e-p/2 < -u := by
  constructor <;> linarith

theorem two_primes {p x u : ℝ} (hu : 0 ≤ u) (size : x+u < 45/169)
    (lo : 124/169+u ≤ p)
    (rank : 1-x ≤ p ∨ p ≤ 2*(x+u) ∨ 1 ≤ 3*(x+u)) : 1-x ≤ p := by
  rcases rank with h|h|h <;> linarith

theorem gain :
    (1:ℝ)/5+56/845 = 45/169 ∧ (1-(45/169:ℝ))/2 = 62/169 ∧
    (3:ℝ)/8-62/169 = 11/1352 ∧ (62:ℝ)/169+1/5 = 479/845 ∧
    (89:ℝ)/155-479/845 = 192/26195 ∧ (62:ℝ)/169-1/3 = 17/507 := by
  norm_num

theorem prefix_control {r β b : ℝ} (size : 62/169+β < b)
    (small : r ≤ 62/169+1/5) :
    max (1/3) (r-1/5) < b-β := by
  exact max_lt (by linarith) (by linarith)

theorem sorted_middle {r β b : ℝ} (size : 62/169+β < b)
    (low : 62/169+1/5 < r) (high : r ≤ 62/169+β) :
    1/5 < r-62/169 ∧ r-62/169 ≤ β ∧ r-(r-62/169) < b-β := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem multiplicity {m β d : ℝ} (hd : 0 ≤ d)
    (cases : m+3*d ≤ β+d ∨ m+3*d ≤ β+1/3 ∨ m ≤ 62/169+β-3*d) :
    m+d ≤ β+62/169 := by
  rcases cases with h|h|h <;> linarith

/-- A putative extremal multiplicity forces exactly the improved scale. -/
theorem rank_pin {β d m : ℝ} (lo : 31/40 ≤ β) (hi : β ≤ 1)
    (targets : m ≤ 1) (cost : m+3*d ≤ β+2/5-d/2)
    (large : 1+2*(β-3/5)/7 ≤ m+d) :
    m=1 ∧ d=2*(β-3/5)/7 ∧ 1/10 ≤ 2*d ∧ 2*d < 4/15 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem rank_strict {β d m : ℝ} (hm : m ≤ 1) (saving : m+3*d < β+2/5-d/2) :
    m+d < 1+2*(β-3/5)/7 := by linarith

theorem main_exponents :
    (1:ℝ)+2*(1-3/5)/7=39/35 ∧ (3-(3/5+4/35/2):ℝ) = 82/35 ∧
    (2:ℝ)/5+8/35 = 2*(11/35) ∧
    (1:ℝ)+2*(31/40-3/5)/7=21/20 := by norm_num

/-- Four balanced atoms still meet the unweighted scalar rank bounds. -/
theorem four_slots :
    (4:ℝ)*(1/2)=2 ∧ (1:ℝ)/2=2*(1/4+0) ∧
    (3:ℝ)-1/4 ≤ 2*(2-1/2) ∧
    (4:ℝ)=2*(2-1/2)+1/2+1/4+1/4 ∧
    (2:ℝ)*(1/2) ≥ 1-1/4 ∧
    (5-(1/4:ℝ))/2=19/8 ∧ (3:ℝ)/4-1+2/3 = 5/12 := by norm_num

#print axioms weighted_level
#print axioms schur_gap
#print axioms two_primes
#print axioms gain
#print axioms prefix_control
#print axioms sorted_middle
#print axioms multiplicity
#print axioms rank_pin
#print axioms rank_strict
#print axioms main_exponents
#print axioms four_slots
end PrimeDilation
