import FixedResidueHughes.LocalProducts

namespace FixedResidueHughes

/-- Fourier transform of a pair of cubic phases at a critical point. -/
theorem cubicCritical {R : Type} [CommRing R] (a b x : R)
    (h : a+b*x^2=0) :
    3*a*x+b*x^3=2*a*x ∧ b*(a*x)^2= -a^3 := by
  constructor
  · linear_combination x*h
  · linear_combination a^2*h

theorem inverseRootLift {R : Type} [CommRing R] (p b x y v a : R)
    (hp : p^2=0) (hx : b*x^2=a) (hy : 2*b*y= -v*x) :
    (b+p*v)*(x+p*y)^2=a := by
  linear_combination hx + p*x*hy + (b*y^2+2*v*x*y+p*v*y^2)*hp

theorem inversePole {K : Type} [Field K] (a b x : K)
    (hx : b*x^2=a) (hb : b ≠ 0) (ha : a ≠ 0) :
    x/b=a/(b^2*x) ∧ (b^2*x)^2=a*b^3 := by
  have hn : x ≠ 0 := by
    intro h
    rw [h] at hx
    simp [ha.symm] at hx
  constructor
  · field_simp
    linear_combination hx
  · linear_combination b^3*hx

theorem cubicRemainders (δ u ρ f w z c : ℚ)
    (hz : 0 ≤ z) (hf : 3*z ≤ f) (hw : 3*w ≤ f)
    (hr : 4*δ+u < ρ) (ht : 1/4 < ρ+3*δ/2+u+1/10000) :
    let q := 1/2+δ
    let T := 2*δ+u-f+w
    let k := 3*q+u-1-f
    let m := q-z+2*ρ-2*c
    let E := ρ+3*δ/2+u-1/4
    2*T < ρ+u ∧ 2*T+q/2+ρ-k-c ≤ E-z-c ∧
    m-k ≥ 2*ρ-2*δ-u-2*c ∧ -1/10000 < E := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem cubicPlan (δ u ρ z f w : ℚ)
    (hz : 0 ≤ z) (hf : 3*z ≤ f) (hw : 3*w ≤ f)
    (h : (δ=47/1000 ∧ u=0 ∧ 1881/10000 ≤ ρ ∧ ρ ≤ 18811/100000) ∨
         (δ=94/10000 ∧ u=1/10 ∧ 1377/10000 ≤ ρ ∧ ρ ≤ 13771/100000)) :
    let q := 1/2+δ
    let T := 2*δ+u-f+w
    4*δ+u < ρ ∧ 2*T < q/2-z ∧ (q/2 ≤ z+ρ → T < 0) ∧
    11*δ/2+2*u > 1/4 := by
  dsimp only
  rcases h with ⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> refine ⟨?_,?_,fun _ => ?_,?_⟩ <;> linarith

theorem cubicTwo (ρ z c f a b : ℚ)
    (hr : 1881/10000 ≤ ρ) (hu : ρ ≤ 18811/100000)
    (hz : 0 ≤ z) (h : z+c ≤ 88/10000) (hf : 3*z ≤ f)
    (ha : 242/1000 ≤ a) (ha' : a ≤ 24201/100000)
    (hb : 223/1000 ≤ b) (hb' : b ≤ 22301/100000) :
    let δ := (47:ℚ)/1000
    let m := 1/2+δ-z+2*ρ-2*c
    let t := m-(1/2+3*δ-f)
    let C := m-a-b
    let s := (88:ℚ)/10000
    ρ+3*δ/2-1/4 < s ∧ 2*s < t-a ∧ 4*s < t-b ∧ 4*s < C/2 ∧
    4*s < t-C/2 ∧ z+2*c+2*s < a := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem cubicFour (ρ z c f a b v d : ℚ)
    (hr : 1377/10000 ≤ ρ) (hu : ρ ≤ 13771/100000)
    (hz : 0 ≤ z) (h : z+c ≤ 19/10000) (hf : 3*z ≤ f)
    (ha : 148/1000 ≤ a) (ha' : a ≤ 14801/100000)
    (hb : 144/1000 ≤ b) (hb' : b ≤ 14401/100000)
    (hv : 136/1000 ≤ v) (hv' : v ≤ 13601/100000)
    (hd : 12/100 ≤ d) (hd' : d ≤ 12001/100000) :
    let δ := (94:ℚ)/10000
    let m := 1/2+δ-z+2*ρ-2*c
    let t := m-(1/2+3*δ+1/10-f)
    let C := m-a-b-v-d
    let s := (19:ℚ)/10000
    ρ+3*δ/2+1/10-1/4 < s ∧ 2*s < t-a ∧ 4*s < t-b ∧ 8*s < t-v ∧
    16*s < t-d ∧ 16*s < C/2 ∧ 16*s < t-C/2 ∧ z+2*c+2*s < a := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end FixedResidueHughes
