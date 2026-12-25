import FixedResidueHughes.Factored

namespace FixedResidueHughes

def latticeRanges (δ η y ε : ℚ) :=
  (δ ≤ 563/20000 ∧ η ≤ 101/1250 ∧ y ≤ 4*δ+9/100000 ∧ ε ≤ 6/100000) ∨
  (δ ≤ 499/20000 ∧ η ≤ 1001/10000 ∧ y ≤ 4*δ+9/100000 ∧ ε ≤ 6/100000) ∨
  (δ ≤ 51/2000 ∧ η ≤ 17/200 ∧ y ≤ 4*δ+4/10000 ∧ ε ≤ 3/10000)

/-- Each term from the sheared lattice, including a wholly singular slice. -/
theorem determinantSchedule (δ η y ε g w a : ℚ)
    (ht : latticeRanges δ η y ε) (he : 0 < ε) (hl : 3/100 ≤ η)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (ha : 0 ≤ a) (hu : a ≤ y-g-w) :
    let n := 1/2-η
    let t := n-y-ε
    let j := t-w
    let m := 1/2+η+y-t-g
    0 < j ∧ a+j < n ∧ 3*a+m < j+n ∧ 2*a < j ∧ 3*a < n ∧ 2*a < m := by
  dsimp only
  unfold latticeRanges at ht
  rcases ht with h|h|h <;> rcases h with ⟨_,_,_,_⟩ <;>
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem tightDeterminant (δ η ε : ℚ) :
    let y := 4*δ
    let n := 1/2-η
    let j := n-y-ε
    let m := 1/2+η+y-j
    3*y+m-j-n = 24*δ+4*η+2*ε-1 := by dsimp; ring

theorem greedyBudget (δ η b u v : ℚ) (hu : δ ≤ 563/20000)
    (hl : 3/100 ≤ η) (hh : η ≤ 1001/10000)
    (hb : 0 < b) (hb' : b ≤ 3/100000)
    (hv : 0 < v) (hv' : v ≤ 3/100000)
    (hs : 0 < u) (hs' : u ≤ 3/100000) :
    let ρ := δ+η+b
    let H := 2*δ+b
    let V := H+v
    let y := H+V
    let D := 1/2-η-b
    δ < η ∧ H < V ∧ V < ρ ∧ ρ+y+u < 32/100 ∧
    y ≤ 4*δ+9/100000 ∧ 0 < b+u ∧ b+u ≤ 6/100000 ∧
    D+2*ρ+V=1/2+η+y ∧ D-(y+u)=1/2-η-y-(b+u) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem nearBalanced (δ η b : ℚ) (hu : δ ≤ 563/20000)
    (hl : 0 ≤ η) (hh : η ≤ 3/100) (hb : 0 < b) (hb' : b ≤ 3/100000) :
    let ρ := δ+η+b
    let D := 1/2-η-b
    let H := 2*δ+b
    δ-η < ρ ∧ H < 2*ρ ∧ 2*H+2*ρ < D/2 := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem newTriple (δ u ρ g f : ℚ)
    (hc : (δ ≤ 499/20000 ∧ u ≤ 1/10) ∨ (δ ≤ 563/20000 ∧ u ≤ 113/2000))
    (hr : 21/100 ≤ ρ) (hr' : ρ ≤ 211/1000)
    (hg : 0 ≤ g) (hf : f ≤ 3*g) :
    let θ := 1/2+δ
    let e := 2*(2*δ+u-2*g)
    e < ρ+u ∧ e < 3*θ+u-1-f-(θ-g+ρ)/2 ∧ e < (θ-g+ρ)/2 ∧
      (2/25 ≤ g → e < 0) ∧ ρ+2/25 < 32/100 := by
  dsimp only
  rcases hc with ⟨_,_⟩|⟨_,_⟩ <;> refine ⟨?_,?_,?_,fun _ => ?_,?_⟩ <;> linarith

theorem twoFree (δ u : ℚ) (hd : δ ≤ 563/20000) (hu : u ≤ 113/2000) :
    3*(1/2+δ)/2 + u < 1 := by linarith

theorem fourFreeLoss (δ u ρ : ℚ) (hd : 0 ≤ δ) (hu : 0 ≤ u)
    (hr : ρ ≤ 1/2+δ) :
    ρ+u ≤ 2*(5*(1/2+δ)/2+u-1) := by linarith

theorem stoppingNew (δ : ℚ) (hd : δ ≤ 563/20000) :
    let ν := 129/1000
    let t := 113/2000
    2*δ < t ∧ 2*t < ν ∧ 3*ν+2*δ < 1/2 ∧ 3*ν/2+2*δ < 1/4 ∧
    1/10+δ < ν ∧ 1-t > 1/2+δ ∧ 8*ν > 1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem amplifierNew (s l δ : ℚ) (hs : 363/625 ≤ s) (hs' : s ≤ 3/5)
    (hl : 129/1000 ≤ l) (hl' : l ≤ 131/625)
    (hd : 0 ≤ δ) (hu : δ ≤ 563/20000) :
    let η := s-1/2
    let e := max 0 (2*s-1-l) + 1/2000
    0 < e ∧ e < 129/1000 ∧ e < η-δ ∧ η+δ < 129/1000 ∧
    2*s-l-1-e < 0 ∧ 2*s-3/2-e-δ < 0 ∧ s-1+2*δ < 0 ∧
    2*s-l-3/2-e+δ < 0 ∧ 3*(e+l)/2+s/2-3/4+δ/2+7/64 < 0 ∧
    2*s-3/2-δ+(η+δ-e)/2+7/64 < 0 ∧ 2*s-5/4+δ/2 < 0 ∧
    3*η-δ ≤ 2*l+3*e := by
  dsimp only
  rcases le_total 0 (2*s-1-l) with h|h
  · rw [max_eq_right h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem fourNew (a b c d : ℚ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 129/1000 ≤ d) (hs : a+b+c+d=1) (ha : a < 262/625) :
    b+c < 363/625 ∧ (363/625 < a+d → d < 131/625) ∧
    (3/5 < a+d → 363/625 < 1-a ∧ 1-a < 3/5 ∧ d < 1/5) := by
  refine ⟨?_,fun _ => ?_,fun _ => ⟨?_,?_,?_⟩⟩ <;> linarith

theorem manyNew (a b v : ℚ) (hab : b ≤ a) (hv : 129/1000 ≤ v)
    (ha : a < 262/625) (h : 363/625 < a+b) (ht : a+b+3*v ≤ 1) :
    262/625 < a+v ∧ a+v < 363/625 := by constructor <;> linarith

theorem smallNew (a b c d : ℚ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 129/1000 ≤ d) (h : a+b < 2/5) :
    (a+b+c < 2/5 → 2/5 < a+b+c+d ∧ a+b+c+d < 363/625) ∧
      a+b+c < 3/5 ∧ c < 1/5 := by
  refine ⟨fun _ => ⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem envelopeNew (δ ν η : ℚ) (hd : 6*δ+η < 1/4)
    (hs : 3*ν/2+2*δ < 1/4) (hg : 1/6-2*ν/3 ≤ η) :
    δ < 7/248 := by linarith

theorem gaussianCeiling (δ : ℚ) (hd : 6*δ+1/10 < 1/4) : δ < 1/40 := by linarith

theorem latticeLevels :
    (1/2+563/20000 : ℚ) = 10563/20000 ∧
    (1/2+499/20000 : ℚ) = 10499/20000 ∧
    (1051/2000 : ℚ) < 10563/20000 ∧ (1033/2000 : ℚ) < 10499/20000 ∧
    (563/20000 : ℚ) < 7/248 ∧ (1/2+7/248 : ℚ) < 11/20 := by norm_num

/-- A square-root logarithmic scale leaves room for boxes and modes. -/
theorem angularCuts (κ t f : ℚ) (hk : 0 < κ) (ht : t ≤ κ/1000)
    (hf : f = κ/10) :
    f+2*t < κ ∧ 45*t < f ∧ 0 < f := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem angularOrder (k : ℕ) (h : 4 ∣ k) (a : ℕ) (ha : 5 ∣ a) : 4 ∣ a*k ∧ ¬ a ∣ 4 := by
  refine ⟨dvd_mul_of_dvd_right h _,fun hd => ?_⟩
  have h' := ha.trans hd
  omega

end FixedResidueHughes
