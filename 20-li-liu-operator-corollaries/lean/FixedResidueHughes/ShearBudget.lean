import FixedResidueHughes.ShearedLines

namespace FixedResidueHughes

def shearRange (Δ η : ℚ) : Prop :=
  (Δ ≤ 31/1000 ∧ η ≤ 6882/100000) ∨ (Δ ≤ 2575/100000 ∧ η ≤ 100001/1000000)

theorem coarseRemainders (Δ η y e g w a : ℚ)
    (h : shearRange Δ η) (hl : 32/1000 ≤ η) (hy : y ≤ 4*Δ+63/1000000)
    (he : 0 < e) (he' : e ≤ 42/1000000) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hu : a ≤ y-g-w) :
    let n := 1/2-η
    let j := n-y-e-w
    let m := 2*η+2*y+e-g
    0 < j ∧ a+j < n ∧ 2*a < j ∧ 3*a < n ∧ 2*a < m ∧
      Δ+η+y+42/1000000 < 32/100 ∧ 2*Δ+42/1000000 < Δ+η := by
  dsimp only
  rcases h with ⟨_,_⟩|⟨_,_⟩ <;> (repeat' apply And.intro) <;> linarith

/- First bound the full scale A, before grouping by the common divisor. -/
set_option maxHeartbeats 1400000 in
theorem shearMargin (Δ η y e g w a f : ℚ)
    (h : shearRange Δ η) (hy : y ≤ 4*Δ+63/1000000) (he : e ≤ 42/1000000)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (hu : a ≤ y-g-w) (hf : 0 ≤ f) :
    let n := 1/2-η
    let j := n-y-e-w
    let M := 2*η+2*y+e-g-f
    let K := a+n-j
    let t := (K+M-j)/2
    let s := 3*a+M-j-n+2/100000;
    -1/100000 ≤ 3*a+M-j-n →
    0 < s ∧ s < 21/1000 ∧ 8*s+1/1000 < t ∧ M+12*s+1/1000 < 4*t ∧
      16/100 < M-t ∧ 8/100 < t-2*s ∧ 4/100 < M+a-n ∧
      4/100 < M-j ∧ 8/100 < a ∧ 0 < K := by
  dsimp only
  intro hx
  rcases h with ⟨_,_⟩|⟨_,_⟩ <;> (repeat' apply And.intro) <;> linarith

/-- In one dyadic layer there are up to x^l possible common divisors.
The two reduced frequencies and the determinant each save x^l. -/
theorem determinantLayer (a l n j M : ℚ) :
    l+2*(a-l)+(a-l+n-j)+M-2*n = 3*a+M-j-n-2*l ∧
    ((a-l+n-j)+(M-j))/2 = ((a+n-j)+(M-j))/2-l/2 := by
  constructor <;> ring

theorem reducedMargin (M t s σ a l : ℚ) (hl : 0 ≤ l)
    (he : 1/100000 ≤ s-2*l) (hu : s < 21/1000)
    (ht : 8*s+1/1000 < t) (hm : M+12*s+1/1000 < 4*t)
    (hd : 16/100 < M-t) (hb : 8/100 < t-2*s)
    (hv : 4/100 < σ) (ha : 8/100 < a) :
    let v := s-2*l
    let u := t-l/2
    0 < v ∧ v < 21/1000 ∧ l < 105/10000 ∧ 8*v+1/1000 < u ∧
      M+12*v+1/1000 < 4*u ∧ 16/100 < M-u ∧ 8/100 < u-2*v ∧
      25/1000 < σ-l ∧ 6/100 < a-l := by
  dsimp only
  (repeat' apply And.intro) <;> linarith

theorem lineBlocks (M t s a b : ℚ) (ht : 8*s+1/1000 < t)
    (hm : M+12*s+1/1000 < 4*t) (ha : 16/100 < M-t) (hb : 8/100 < t-2*s)
    (ea : min ((M-t)/2) (t-2*s)-3/10000 ≤ a)
    (fa : a ≤ min ((M-t)/2) (t-2*s)-1/10000)
    (eb : min ((M-t)/2) (t-2*s)-3/10000 ≤ b)
    (fb : b ≤ min ((M-t)/2) (t-2*s)-1/10000) :
    let C := M-a-b
    7/100 < a ∧ 7/100 < b ∧ 2*s < t-a ∧ 4*s < 2*t-2*b ∧
      8*s < C ∧ 8*s+C < 2*t ∧ (∀ u : ℚ, t+2*s ≤ u → 4*s < u-b) := by
  dsimp only
  rcases le_total ((M-t)/2) (t-2*s) with h|h
  · rw [min_eq_left h] at ea fa eb fb
    refine ⟨?_,?_,?_,?_,?_,?_,fun u _ => ?_⟩ <;> linarith
  · rw [min_eq_right h] at ea fa eb fb
    refine ⟨?_,?_,?_,?_,?_,?_,fun u _ => ?_⟩ <;> linarith

theorem shearProjection (M t a b s : ℚ)
    (ha : 2*s < t-a) (hb : 4*s < 2*t-2*b)
    (hc : 8*s < M-a-b) (hd : 8*s+(M-a-b) < 2*t) :
    8*s < t ∧ M+12*s < 4*t := by constructor <;> linarith

theorem shearEndpoint (Δ h : ℚ) :
    let M := 2*h+8*Δ
    let E := 24*Δ+4*h-1
    let T := (3*h+20*Δ-1/2)/2
    (8*E < T ↔ 364*Δ+61*h < 31/2) ∧
    (M+12*E < 4*T ↔ 256*Δ+44*h < 11) := by
  dsimp only
  constructor <;> constructor <;> intro <;> linarith

end FixedResidueHughes
