import FixedResidueHughes.EdgeTransform

namespace FixedResidueHughes

def edgeTest (k δ η r s a b u : ℚ) : Prop :=
  let T := 2*r+δ+η
  let H := 2*r+δ-η
  let d := 1/2+δ-2*r
  let C := d-a-b
  let w := 4*s+C/2-2*k*T
  δ+η < r ∧ 4*r+δ-η < d/2 ∧
    4*k*(r+δ)-d/2 < s ∧ 0 < s ∧ 2*s < min a (min H T) ∧
    2*s+a < k*T ∧ 4*s+b < k*T ∧
    0 < w ∧ w < C-T-(2*k-1)*4*r ∧
    H+(2*k-1)*4*r < C-u ∧ 2*w+u < 2*k*H ∧
    2*w+(C-u)/2 < 2*k*H ∧ H < 4*r

set_option maxHeartbeats 1200000 in
theorem offCentreEdges (r a b u : ℚ)
    (hr : 40407/1000000 ≤ r) (hr' : r ≤ 40409/1000000)
    (ha : 7547/100000 ≤ a) (ha' : a ≤ 7548/100000)
    (hb : 2987/100000 ≤ b) (hb' : b ≤ 2988/100000)
    (hu : 91/1000 ≤ u) (hu' : u ≤ 9101/100000) :
    let δ := (101:ℚ)/5000
    let η := (20205:ℚ)/1000000
    1/50 < δ ∧ δ < η ∧ edgeTest 1 δ η r (228/10000) a b u := by
  dsimp only [edgeTest]
  simp only [lt_min_iff]
  (repeat' apply And.intro) <;> linarith

set_option maxHeartbeats 1200000 in
theorem symmetricEdges (r a b u : ℚ)
    (hr : 18782/1000000 ≤ r) (hr' : r ≤ 18784/1000000)
    (ha : 74/1000 ≤ a) (ha' : a ≤ 7401/100000)
    (hb : 48/1000 ≤ b) (hb' : b ≤ 4801/100000)
    (hu : 77/1000 ≤ u) (hu' : u ≤ 7701/100000) :
    let δ := (313:ℚ)/25000
    1/80 < δ ∧ 3*δ < 2*r ∧ 16*r+3*δ < 1/2 ∧
      edgeTest 2 δ 0 r (13/1000) a b u := by
  dsimp only [edgeTest]
  simp only [lt_min_iff]
  (repeat' apply And.intro) <;> linarith

theorem chargedShifts (s T a b g f : ℚ) (hg : 0 ≤ g) (hf : 0 ≤ f)
    (ha : 2*s+a < T) (hb : 4*s+b < T) :
    2*(s-g-f) < T-2*g-f-a ∧ 4*(s-g-f) < T-2*g-f-b := by
  constructor <;> linarith

theorem chargedEdge (s P Q g f : ℚ) (hg : 0 ≤ g) (hf : 0 ≤ f)
    (he : 4*s < P+Q/2) :
    4*(s-g-f) < P-2*g-f+(Q-2*g-f)/2 := by linarith

theorem largeDefect (s P B g f : ℚ) (hg : 0 ≤ g) (hf : 0 ≤ f)
    (he : 4*s < P+B) :
    4*(s-g-f) < P-2*g-f+B := by linarith

end FixedResidueHughes
