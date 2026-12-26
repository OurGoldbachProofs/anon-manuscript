import FixedResidueHughes.SignedLevels

namespace FixedResidueHughes

/-- A nonzero dual vector lies on the line of slope -u/v modulo Q. -/
theorem dualLineEquation (Q X Y u v m : ℤ)
    (h : Q ∣ X-m*v) (k : Q ∣ Y+m*u) : Q ∣ u*X+v*Y := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  use u*a+v*b
  linear_combination u*ha + v*hb

theorem lineDivision (q d x y u v : ℤ) (hd : d ≠ 0)
    (h : d*q ∣ u*(d*x)+v*(d*y)) : q ∣ u*x+v*y := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,mul_left_cancel₀ hd (by linear_combination hk)⟩

theorem returnPhase (Q X Y u v m a b : ℤ)
    (h : Q ∣ X-m*v) (k : Q ∣ Y+m*u) :
    Q ∣ a*X+b*Y-m*(a*v-b*u) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  use a*s+b*t
  linear_combination a*hs + b*ht

theorem harmonicDenominators (r k : ℚ) :
    k+(r-k-3) = r-3 ∧ k+(r-k-2) = r-2 := by constructor <;> ring

theorem reciprocalPrefix (x y : ℚ) (hx : 0 < x) (hy : 0 < y) :
    (1/x+1/y)/(x+y) = 1/(x*y) := by
  have h : 0 < x+y := add_pos hx hy
  field_simp
  ring

theorem dualMomentBudget :
    (1:ℚ)/2+1/4+1/8+1/8 = 1 ∧
    (1:ℚ)/4+1/8+1/8+1/8+1/8 < 1 ∧
    (1:ℚ)/8+1/8+2/8+1/8 < 1 := by norm_num

def dualBoxConditions (q m n a w cut b c d μ : ℚ) : Prop :=
  let t := q-1000000+m+n
  let s := 2*t+q/2-m+5
  let C := q-a
  let T := C-μ-2*t
  let V := C-μ-b-c-d
  0 < s ∧ s < t ∧ t < n ∧ t < a ∧ 2*s < a ∧ a+2*s < 2*t ∧
    2*s+C/2-2*t < w ∧ w < cut ∧ cut < b ∧ t+n+cut < C ∧
    b+2*w < T ∧ c+4*w < T ∧ d+8*w < T ∧ 16*w < V ∧ 8*w+V/2 < T

set_option maxHeartbeats 2200000 in
theorem largeDualWindows (q m n a b c d μ : ℚ)
    (hd : (q = 510820 ∧ m ≤ 461200 ∧ 167305 ≤ a ∧ a ≤ 167308 ∧
      85956 ≤ b ∧ b ≤ 85959 ∧ 77092 ≤ c ∧ c ≤ 77095 ∧ 59364 ≤ d ∧ d ≤ 59367) ∨
      (q = 510800 ∧ m ≤ 461000 ∧ 167365 ≤ a ∧ a ≤ 167368 ∧
      86616 ≤ b ∧ b ≤ 86619 ∧ 77952 ≤ c ∧ c ≤ 77955 ∧ 60624 ≤ d ∧ d ≤ 60627))
    (hn : n ≤ 150100) (he : -4 ≤ m+2*n+5*q/2-2000000)
    (_hm : 0 ≤ μ) (hm' : μ ≤ 3*150100+5*q-3000000+42) :
    let w := 3*150100+5*q-3000000+32
    dualBoxConditions q m n a w (w+10) b c d μ := by
  dsimp only [dualBoxConditions]
  rcases hd with ⟨rfl,_,_,_,_,_,_,_,_,_⟩|⟨rfl,_,_,_,_,_,_,_,_,_⟩ <;>
    (repeat' apply And.intro) <;> linarith

set_option maxHeartbeats 1400000 in
theorem middleDualWindow (m n a b c d μ : ℚ)
    (hu : m ≤ 460400) (ha : 167065 ≤ a) (ha' : a ≤ 167068)
    (hb : 86316 ≤ b) (hb' : b ≤ 86319) (hc : 77052 ≤ c) (hc' : c ≤ 77055)
    (hd : 58524 ≤ d) (hd' : d ≤ 58527)
    (hn : n ≤ 150700) (he : -4 ≤ m+2*n+5*510500/2-2000000)
    (_hm : 0 ≤ μ) (hm' : μ ≤ 4642) :
    dualBoxConditions 510500 m n a 4632 4642 b c d μ := by
  dsimp only [dualBoxConditions]
  (repeat' apply And.intro) <;> linarith

set_option maxHeartbeats 1400000 in
theorem smallDualWindow (m n a b c d μ : ℚ)
    (hu : m ≤ 459200) (ha : 166765 ≤ a) (ha' : a ≤ 166768)
    (hb : 87016 ≤ b) (hb' : b ≤ 87019) (hc : 77552 ≤ c) (hc' : c ≤ 77555)
    (hd : 58624 ≤ d) (hd' : d ≤ 58627)
    (hn : n ≤ 151900) (he : -4 ≤ m+2*n+5*509800/2-2000000)
    (_hm : 0 ≤ μ) (hm' : μ ≤ 4742) :
    dualBoxConditions 509800 m n a 4732 4742 b c d μ := by
  dsimp only [dualBoxConditions]
  (repeat' apply And.intro) <;> linarith

theorem fourDualLosses :
    (1:ℚ)-89923/100000-1/2000 > 1/10 ∧
    (1:ℚ)-89650/100000-1/2000 > 103/1000-1/100000 ∧
    (1:ℚ)-87904/100000-1/2000 > 3/25 ∧
    (1:ℚ)-84680/100000-1/2000 > 3/20 := by norm_num

end FixedResidueHughes
