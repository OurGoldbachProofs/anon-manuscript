import FixedResidueHughes.ThirdShift

namespace FixedResidueHughes

/-- An exposed point in the product of the vertex set and a set of roots.
The second summand can be included as an extra small step. -/
theorem exposedSum (x a b u : ℤ) (hx : x+a=u+b)
    (hy : u ≤ x) (ha : b ≤ a) : u=x ∧ b=a := by omega

theorem boundedCorner (p a b : ℤ) (hp : 0 < p) (ha : 32*|a| < 7*p)
    (hb : 32*|b| < 7*p) (h : p ∣ a-b) : a=b := by
  apply smallMultiple p a b _ h
  linarith [abs_sub a b]

theorem bridgeSmall (Δ η b : ℚ)
    (hd : (Δ ≤ 121/4000 ∧ η ≤ 26/1000) ∨ (Δ ≤ 28/1000 ∧ η ≤ 31/1000))
    (hl : 0 ≤ η) (hb : 0 < b) (hb' : b ≤ 21/1000000) :
    let r := Δ+η+b
    let H := 2*Δ+b
    Δ-η < r ∧ H < 2*r ∧ 2*H+2*r < (1/2-η-b)/2 := by
  dsimp only
  rcases hd with ⟨_,_⟩|⟨_,_⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem bridgeMiddle (Δ η b u v : ℚ) (hd : 28/1000 ≤ Δ) (hd' : Δ ≤ 121/4000)
    (he : 26/1000 ≤ η) (hu : η ≤ 31/1000)
    (hb : 0 < b) (hb' : b ≤ 21/1000000)
    (hl : 85/1000 ≤ u) (hl' : u ≤ 851/10000)
    (hv : 68/1000 ≤ v) (hv' : v ≤ 681/10000) :
    let r := Δ+η+b
    let d := 1/2-η-b
    let H := 2*Δ+b
    let T := 2*r-b
    let s := (93:ℚ)/10000
    let C := d-u-v
    H < 2*r ∧ H+r < d/2 ∧ 2*(H+r-b)-d/2 < s ∧
    2*s < T-u ∧ 4*s < T-v ∧ 8*s < C ∧ T < C ∧
    4*s+C/2 < 2*T ∧ 4*s+C/2 < T+2*r ∧ 2*s < u ∧
    max 0 (Δ-η) < r ∧ 2*max 0 (Δ-η)+2*r < d/2 := by
  dsimp only
  rcases le_total 0 (Δ-η) with h|h
  · rw [max_eq_right h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

def dualRange (Δ η : ℚ) : Prop :=
  (Δ ≤ 121/4000 ∧ η ≤ 6848/100000) ∨ (Δ ≤ 157/6250 ∧ η ≤ 100001/1000000)

theorem dualExtract (Δ η b u v : ℚ) (hc : dualRange Δ η) (he : 31/1000 ≤ η)
    (hb : 0 < b) (hb' : b ≤ 21/1000000) (hu : 0 < u) (hu' : u ≤ 21/1000000)
    (hv : 0 < v) (hv' : v ≤ 21/1000000) :
    let r := Δ+η+b
    let V := 2*Δ+b+v
    let y := 2*Δ+b+V
    2*Δ+b < V ∧ V < r ∧ r+y+u < 32/100 ∧ y ≤ 4*Δ+63/1000000 ∧
      0 < b+u ∧ b+u ≤ 42/1000000 := by
  dsimp only
  rcases hc with ⟨_,_⟩|⟨_,_⟩ <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem dualRemainder (Δ η y ε g w a : ℚ) (hc : dualRange Δ η) (hl : 31/1000 ≤ η)
    (hy : y ≤ 4*Δ+63/1000000) (he : 0 < ε) (he' : ε ≤ 42/1000000)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (ha : 0 ≤ a) (ha' : a ≤ y-g-w) :
    let n := 1/2-η
    let j := n-y-ε-w
    let m := 2*η+2*y+ε-g
    0 < j ∧ a+j < n ∧ 2*a < j ∧ 3*a < n ∧ 2*a < m := by
  dsimp only
  rcases hc with ⟨_,_⟩|⟨_,_⟩ <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

/-- Pay only the excess left after deleting singular primes. -/
theorem dualFour (η y ε g w a f : ℚ)
    (hl : η ≤ 6848/100000) (hy : y ≤ 121063/1000000)
    (he : ε ≤ 42/1000000) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (ha : a ≤ y-g-w) (hf : 0 ≤ f) :
    let n := 1/2-η
    let j := n-y-ε-w
    let m := 2*η+2*y+ε-g-f
    let E := 3*a+m-j-n
    let t := m-j
    let s := E+1/100000;
    -1/200000 ≤ E →
      0 < s ∧ 32*s < t ∧ m+62*s+4/10000 < 6*t ∧ 4*t+2*s < m ∧ E ≤ 382/1000000 := by
  dsimp only
  intro h
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem dualThree (η y ε g w a f : ℚ)
    (hl : η ≤ 100001/1000000) (hy : y ≤ 100543/1000000)
    (he : ε ≤ 42/1000000) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (ha : a ≤ y-g-w) (hf : 0 ≤ f) :
    let n := 1/2-η
    let j := n-y-ε-w
    let m := 2*η+2*y+ε-g-f
    let E := 3*a+m-j-n
    let t := m-j
    let s := E+1/100000;
    -1/200000 ≤ E →
      0 < s ∧ 16*s < t ∧ m+30*s+4/10000 < 5*t ∧ 7*t/2 < m ∧ E ≤ 3346/1000000 := by
  dsimp only
  intro h
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem dualProjection (Δ η : ℚ) :
    let t := 3*η+12*Δ-1/2
    let m := 2*η+8*Δ
    let E := 24*Δ+4*η-1
    (m+30*E < 5*t ↔ 668*Δ+107*η < 55/2) ∧
    (m+62*E < 6*t ↔ 1424*Δ+232*η < 59) := by
  dsimp only
  constructor <;> constructor <;> intro h <;> linarith

theorem joinedCeiling (Δ η ν : ℚ) (hn : 150*ν+96*Δ < 25)
    (he : 1/6-2*ν/3 ≤ η)
    (hs : 668*Δ+107*η < 55/2 ∨ 1424*Δ+232*η < 59) :
    Δ < 10375/342672 := by rcases hs with h|h <;> linarith

theorem radialCeiling (Δ η : ℚ) (he : 1/10 ≤ η)
    (hs : 668*Δ+107*η < 55/2 ∨ 1424*Δ+232*η < 59) :
    Δ < 21/835 := by rcases hs with h|h <;> linarith

theorem limitingSchedules :
    let D : ℚ := 10375/342672
    let n := (25-96*D)/150
    let h := 1/6-2*n/3
    let d : ℚ := 21/835
    1424*D+232*h = 59 ∧ 32*(24*D+4*h-1) < 3*h+12*D-1/2 ∧
    668*d+107/10 = 55/2 ∧ 16*(24*d-3/5) < 12*d-1/5 ∧
    121/4000 < D ∧ 157/6250 < d := by norm_num

theorem originalSpectralLimit (Δ η ν : ℚ)
    (hn : 3*ν+2*Δ+7/64*(1+2*Δ-6*ν) < 1/2)
    (he : 1/6-2*ν/3 ≤ η)
    (hs : 668*Δ+107*η < 55/2 ∨ 1424*Δ+232*η < 59) :
    Δ < 10375/353344 := by rcases hs with h|h <;> linarith

theorem originalSpectralWitness :
    let D : ℚ := 10375/353344
    let n := (25-142*D)/150
    let h := 1/6-2*n/3
    1424*D+232*h = 59 ∧ 32*(24*D+4*h-1) < 3*h+12*D-1/2 ∧
    D < 3/100 := by norm_num

theorem sufficientBlocks (t m s e : ℚ) (he : 0 ≤ e) (hs : 0 < s)
    (h : 7*t/2 < m) (hr : m+30*s+e < 5*t) :
    let C := m-3*t+14*s+e
    8*s < C/2 ∧ 8*s < t-C/2 := by
  dsimp only
  constructor <;> linarith

theorem sufficientBlocksFour (t m s e : ℚ) (he : 0 ≤ e)
    (h : 4*t+2*s < m) (hr : m+62*s+e < 6*t) :
    let C := m-4*t+30*s+e
    16*s < C/2 ∧ 16*s < t-C/2 := by
  dsimp only
  constructor <;> linarith

theorem fourthRadialLimit (Δ η : ℚ) (hh : 1/10 ≤ η)
    (hb : 32*(24*Δ+4*η-1) < 3*η+12*Δ-1/2) :
    Δ < 19/756 := by linarith

theorem fourthRadialEnd :
    let D : ℚ := 19/756
    32*(24*D-3/5) = 12*D-1/5 ∧ 1424*D+232/10 < 59 ∧
      D < 21/835 := by norm_num

end FixedResidueHughes
