import FixedResidueHughes.DualSchedules

namespace FixedResidueHughes

/-- Two translated pairs at one square root of the first parameter. -/
theorem pairRootNonzero {K : Type} [Field K] (x y : K) (h : x^2 ≠ y^2) :
    x+y ≠ 0 := by
  intro e
  exact h (by linear_combination (x-y)*e)

/-- At an exclusive corner, three other squares have the form u,v,u+v.
The argument also allows coincident nonzero squares. -/
theorem cornerNonzero {K : Type} [Field K] [NeZero (2 : K)]
    (x y z : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : z^2 = x^2+y^2) : x+y+z ≠ 0 := by
  intro e
  have h' : 2*x*y = 0 := by linear_combination (x+y-z)*e + h
  exact mul_ne_zero (mul_ne_zero (NeZero.ne _) hx) hy h'

/-- Among four base points two singleton fibres remain even if the
second translation equals the first or its negative. -/
theorem singletonFibres {K : Type} [Field K] [NeZero (2 : K)]
    (a e : K) (ha : a ≠ 0) (he : e ≠ 0) :
    (0 ≠ a ∧ 0 ≠ e ∧ 0 ≠ a+e ∧ a+e ≠ a ∧ a+e ≠ e) ∨
    (a ≠ 0 ∧ e ≠ 0 ∧ a ≠ e ∧ a ≠ a+e ∧ e ≠ a+e) := by
  by_cases u : 0 = a+e
  · right
    refine ⟨ha, he, ?_, ?_, ?_⟩
    · intro h
      exact mul_ne_zero (NeZero.ne (2 : K)) ha (by linear_combination h - u)
    · rwa [← u]
    · rwa [← u]
  exact Or.inl ⟨Ne.symm ha, Ne.symm he, u, by simpa using he, by simpa using ha⟩

theorem incidenceCost (g f : ℚ) (hg : 0 ≤ g) (hf : 0 ≤ f) :
    (2*g+f)+f ≤ 4*(g+f) ∧ (2*g+f)+(2*g+f) ≤ 4*(g+f) ∧
    2*(3*g+2*f) ≤ 8*(g+f) ∧
    2*g+f+(3*g+2*f) ≤ 8*(g+f) := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- One edge moves with the second pair of positions. The case of
zero position difference alone is completed on the edge axis. -/
def incidenceRegion (r a b u : ℚ) : Prop :=
  let δ := (12860 : ℚ)
  let s := (20110 : ℚ)
  let M := 500000+δ-2*r
  let C := M-a-b
  let V := C-u
  let T := 2*r+δ
  let D := 4*r
  3*δ < 2*r ∧ 16*r+3*δ < 500000 ∧ T+2*r < M/2 ∧
    8*(r+δ)-M/2 < s ∧ 2*s < a ∧ 2*s < T ∧ a+2*s < 2*T ∧
    b < T ∧ 2*b+4*s < 3*T ∧ b+4*s+C/2 < 6*T ∧ T+3*D < C ∧
    D+3*T < V ∧ D+3*T+(3*D-V)/2 < V ∧
    8*s+2*u < 8*T ∧ 8*s+u+V/2 < 8*T ∧ 8*s+V < 8*T

set_option maxHeartbeats 1400000 in
theorem incidenceSchedule (r a b u : ℚ)
    (hr : 19292 ≤ r) (hr' : r ≤ 19294)
    (ha : 62650 ≤ a) (ha' : a ≤ 62653) (hb : 36930 ≤ b) (hb' : b ≤ 36933)
    (hu : 124900 ≤ u) (hu' : u ≤ 124903) :
    incidenceRegion r a b u := by
  dsimp only [incidenceRegion]
  (repeat' apply And.intro) <;> linarith

theorem incidenceLimit (δ r a b u s : ℚ) (hr : 3*δ < 2*r)
    (hs : 9*r+15*δ/2-250000 < s) (h₁ : a+2*s < 2*(2*r+δ))
    (h₂ : 2*b+4*s < 3*(2*r+δ)) (hd : 8*s+2*u < 8*(2*r+δ))
    (hv : 8*s+(500000+δ-2*r-a-b-u) < 8*(2*r+δ)) :
    δ < 13000 := by linarith

set_option maxHeartbeats 1400000 in
theorem longerAsymmetric (r a b u : ℚ)
    (hr : 40648 ≤ r) (hr' : r ≤ 40650)
    (ha : 73175 ≤ a) (ha' : a ≤ 73178) (hb : 24409 ≤ b) (hb' : b ≤ 24412)
    (hu : 113812 ≤ u) (hu' : u ≤ 113815) :
    let s := 5*r+7*20322/2-250000+6
    let C := 520322-2*r-a-b
    let T := 2*r+40646
    twoPass 20322 20324 r a b u s ∧
      4*s+C/2-2*T < 25000 ∧ 2*T+25001 < C ∧ 4*r+2*s+2*25001 < C := by
  dsimp only [twoPass]
  (repeat' apply And.intro) <;> linarith

end FixedResidueHughes
