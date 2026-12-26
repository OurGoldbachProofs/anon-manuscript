import FixedResidueHughes.Levels
import Mathlib.Basic.Complex.Basic

namespace FixedResidueHughes

theorem conjugateTwist {ι : Type} (s : Finset ι) (b g e : ι → ℂ) :
    (∑ i ∈ s, b i * g i * star (e i)) =
    star (∑ i ∈ s, star (b i) * star (g i) * e i) := by
  simp [mul_comm,mul_assoc]

theorem signedFactor (u v m n R S C : ℚ) (hu : u^2 = S^2*R*C^2)
    (hv : v^2=m*n) :
    (u^2+v^2+S*m*C^2)*(u^2+v^2+S*n*C^2)*R =
    (u^2+v^2)*((u^2+v^2+S*(m+n)*C^2)*R+m*n*C^2) - (m*n)^2*C^2 := by
  rw [hu,hv]
  ring

theorem reciprocalMerge {K : Type} [Field K] (d g u v k r : K)
    (hd : d ≠ 0) (hg : g ≠ 0) (hv : v ≠ 0) (hr : r ≠ 0)
    (hc : v-u=d*k) :
    -(g*d*r)⁻¹ + u*(g*v*d*r)⁻¹ = -k*(g*v*r)⁻¹ := by
  field_simp
  linear_combination -hc

theorem differenceEnergy {K : Type} [CommRing K] (a b c d k l u v : K)
    (h : a*k*v-b*l*u=c*k*v-d*l*u) :
    (a-c)*k*v=(b-d)*l*u := by linear_combination h

/-- Substitution in the two terms of the incomplete Kloosterman estimate. -/
theorem improvedShort (δ n : ℚ) (h : 0 ≤ δ) (h' : δ ≤ 29/1000)
    (hn : 2*δ < n) (hn' : n ≤ 137/1000) :
    let q := 1/2+δ
    let H := n+2*δ
    let l := H+3*n
    let normExp := H+2*n
    let target := 2*q+4*n
    H < 2*n ∧ n+q < 1 ∧ 0 < 2*q-6*n ∧
    2*normExp + 2*q+l+2*n < 2*target ∧
    2*normExp + q+2*n+(q+2*n)+l+7/32*(2*q-6*n) < 2*target := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem shortThresholds (δ : ℚ) (h : δ ≤ 29/1000) :
    let ν := 137/1000
    let t := 59/1000
    2*δ < t ∧ 2*t < ν ∧ 8*ν > 1 ∧ 3*(1/2+δ)/2+t < 1 ∧
      1/6-2*ν/3 < 189/2500 ∧ 6*δ+189/2500 < 1/4 ∧
      (131/248:ℚ) < 529/1000 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem longerLattice (δ η y ε g w a : ℚ)
    (hd : δ ≤ 29/1000) (hu : η ≤ 189/2500) (hl : 3/100 ≤ η)
    (hy : y ≤ 4*δ+9/100000) (he : 0 < ε) (he' : ε ≤ 6/100000)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (ha : 0 ≤ a) (ha' : a ≤ y-g-w) :
    let n := 1/2-η
    let j := n-y-ε-w
    let m := 2*η+2*y+ε-g
    0 < j ∧ a+j < n ∧ 3*a+m < j+n ∧ 2*a < j ∧ 3*a < n ∧ 2*a < m := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem longerTriple (δ u ρ g f : ℚ)
    (hc : (δ ≤ 29/1000 ∧ u ≤ 59/1000) ∨ (δ ≤ 1251/50000 ∧ u ≤ 1/10))
    (hr : 21/100 ≤ ρ) (hr' : 211/1000 ≥ ρ)
    (hg : 0 ≤ g) (hf : f ≤ 3*g) :
    let θ := 1/2+δ
    let e := 2*(2*δ+u-2*g)
    e < ρ+u ∧ e < 3*θ+u-1-f-(θ-g+ρ)/2 ∧ e < (θ-g+ρ)/2 ∧
      (2/25 ≤ g → e < 0) := by
  dsimp only
  rcases hc with ⟨_,_⟩|⟨_,_⟩ <;> refine ⟨?_,?_,?_,fun _ => ?_⟩ <;> linarith

theorem fourLong (a b c d : ℚ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 137/1000 ≤ d) (h : a+b+c+d=1) (ha : a < 1061/2500) :
    b+c < 1439/2500 ∧ (1439/2500 < a+d → d < 1061/5000) ∧
    (3/5 < a+d → 1439/2500 < 1-a ∧ 1-a < 3/5 ∧ d < 1/5) := by
  refine ⟨?_,fun _ => ?_,fun _ => ⟨?_,?_,?_⟩⟩ <;> linarith

theorem manyLong (a b v : ℚ) (hab : b ≤ a) (hv : 137/1000 ≤ v)
    (ha : a < 1061/2500) (h : 1439/2500 < a+b) (ht : a+b+3*v ≤ 1) :
    1061/2500 < a+v ∧ a+v < 1439/2500 := by constructor <;> linarith

theorem smallLong (a b c d : ℚ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 137/1000 ≤ d) (h : a+b < 2/5) :
    (a+b+c < 2/5 → 2/5 < a+b+c+d ∧ a+b+c+d < 1439/2500) ∧
      a+b+c < 3/5 ∧ c < 1/5 := by
  refine ⟨fun _ => ⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem amplifierDomain (s l δ : ℚ) (hs : 1439/2500 ≤ s) (hs' : s ≤ 3/5)
    (hl : 137/1000 ≤ l) (hl' : l ≤ 1061/5000)
    (hd : 0 ≤ δ) (hu : δ ≤ 29/1000) :
    let e := max 0 (2*s-1-l)+1/2000
    let k := s-1/2-δ-e
    0 < e ∧ 0 < k ∧ k+2*e < s-l ∧ k+e < 137/1000 ∧
      s-1/2+δ < 137/1000 ∧ l < 2*(137/1000) ∧ k+(s-1/2+δ) < l := by
  dsimp only
  rcases le_total 0 (2*s-1-l) with h|h
  · rw [max_eq_right h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

def signedTerms (s R m a b : ℚ) : Prop :=
  b+(2*s+R)/2 < 0 ∧ b+(m+a)/2 < 0 ∧ b+(2*s+m)/2 < 0 ∧
  b+(2*s+a)/2 < 0 ∧ b+(2*s+m+a-R)/2 < 0

set_option maxHeartbeats 800000 in
theorem amplifierOff (s l δ e k z : ℚ) (hs' : s ≤ 3/5)
    (hl : 137/1000 ≤ l) (hl' : l ≤ 1061/5000)
    (hd : 0 ≤ δ) (hu : δ ≤ 29/1000)
    (he : e = max 0 (2*s-1-l)+1/2000)
    (hk : k ≤ s-1/2-δ-e) (hz' : z ≤ e) :
    let h := s-1/2+δ
    let a := l+k+e+z
    let b := -l-e-z-(2*s+l)
    let R := 2*z+2*l
    let r := 2*z+l
    let d := b+2*z+2*l
    let t := b+k+e+z+l
    d+2*h+s < 0 ∧ t+2*h+s < 0 ∧
    signedTerms s R (h+z+l) a (d+h+a/2+7/64*(2*s-R)) ∧
    signedTerms s r (h+z) a (t+3*h/2+a/2+7/64*(2*s-r)) := by
  dsimp only
  unfold signedTerms
  rcases le_total 0 (2*s-1-l) with h|h
  · rw [max_eq_right h] at he
    refine ⟨?_,?_,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩ <;> linarith
  · rw [max_eq_left h] at he
    refine ⟨?_,?_,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩ <;> linarith

end FixedResidueHughes
