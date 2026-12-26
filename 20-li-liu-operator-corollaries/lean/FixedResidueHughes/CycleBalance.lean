import FixedResidueHughes.SquareSlopes
import FixedResidueHughes.CycleCounting

namespace FixedResidueHughes

theorem overlapOrder (a b : ℚ) : a ≤ b ∨ b ≤ a := le_total a b

theorem cappedSaving (r z u c : ℚ) (hu : u ≤ 2*r)
    (hc : 0 ≤ c) (hl : 0 ≤ u) (hz : 0 ≤ z) :
    0 ≤ positionGain r z u c ∧ min z (u+c) ≤ positionGain r z u c := by
  unfold positionGain
  exact ⟨le_min (by linarith) (by linarith), min_le_min_right _ (by linarith)⟩

/-- On the two opposite vertices charge the full vertex unless a prime
was active there. The cap is harmless because the difference length exceeds r. -/
theorem vertexCap (r b A u : ℚ) (hr : r ≤ b)
    (hu : 0 ≤ u) (h : r ≤ u+A) : r ≤ u+min A b := by
  rcases le_total A b with h'|h'
  · rw [min_eq_left h']; linarith
  · rw [min_eq_right h']; linarith

theorem oppositeVertices (r z b A B p q i j k x y : ℚ)
    (hz : 0 < z) (h : 3*z < 2*r) (hb : r < b) (hb' : 2*z < b)
    (ha : 0 ≤ A) (hB : 0 ≤ B) (hI : 0 ≤ i) (hJ : 0 ≤ j) (hK : 0 ≤ k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxA : x ≤ A) (hyB : y ≤ B)
    (h₁ : min (r+z/2) (p-x-y) ≤ i)
    (h₂ : min (r+z-q) (r-A) ≤ j) (h₃ : min (r+z-q) (r-B) ≤ k)
    (h₄ : min z (r-A+x) ≤ j) (h₅ : min z (r-B+y) ≤ k)
    (hp : q ≤ p) :
    3*z < i+j+k+min A b+min B b := by
  have hs := phaseCover A B b ha hB (by linarith)
  rw [min_comm b (A+B),min_comm b A,min_comm b B] at hs
  have hq : 3*z < i+j+k+(A+B) := by
    rcases le_or_gt p z with he|he
    · have h₆ : r-A ≤ j := le_trans (le_min (by linarith) le_rfl) h₂
      have h₇ : r-B ≤ k := le_trans (le_min (by linarith) le_rfl) h₃
      linarith
    · have hl : z-x-y < i := lt_of_lt_of_le (lt_min (by linarith) (by linarith)) h₁
      have hj : z-A+x ≤ j := le_trans (le_min (by linarith) (by linarith)) h₄
      have hk : z-B+y ≤ k := le_trans (le_min (by linarith) (by linarith)) h₅
      linarith
  rcases le_total (A+B) b with h'|h'
  · rw [min_eq_left h'] at hs; linarith
  rw [min_eq_right h'] at hs
  by_cases h'' : z ≤ i+j+k
  · linarith
  have hj : r-A+x ≤ j := (min_le_iff.mp h₄).resolve_left (by linarith)
  have hk : r-B+y ≤ k := (min_le_iff.mp h₅).resolve_left (by linarith)
  linarith [vertexCap r b A j hb.le hJ (by linarith), vertexCap r b B k hb.le hK (by linarith)]

theorem sieveCenter (η r : ℚ) (he : 0 ≤ η) (he' : η ≤ 95/10000)
    (hr : 19/1000 ≤ r) (hr' : r ≤ 191/10000) :
    let δ := (3:ℚ)/320
    let d := 1/2+δ-2*r
    δ+η < r ∧ 3*δ < 2*r ∧ 16*(r+δ) < d ∧
    16*r < 1/2-η ∧ 4*r+δ-η < d/2 ∧ 2*δ+2*r < d/2 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem sieveSide (η r : ℚ) (he : 95/10000 ≤ η) (he' : η ≤ 32/1000)
    (hr : 42/1000 ≤ r) (hr' : r ≤ 421/10000) :
    let δ := (3:ℚ)/320
    let d := 1/2+δ-2*r
    δ+η < r ∧ δ < η ∧ 8*(r+δ) < d ∧ 4*r+δ-η < d/2 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem longerCycle (r e : ℚ)
    (hr : 1786203/100000000 ≤ r) (hr' : r ≤ 1786205/100000000)
    (he : 7/100000 ≤ e) (he' : e ≤ 14/100000) :
    let δ := (11908:ℚ)/1000000
    let d := 1/2+δ-2*r
    let T := 2*r+δ
    let s := (74:ℚ)/1000000
    let C := d-7*T+254*s+e
    1/84 < δ ∧ 3*δ < 2*r ∧ r < 2*r-δ ∧ 16*r < 1/2 ∧
    4*r+δ < d/2 ∧ 2*δ+2*r < d/2 ∧ 8*(r+δ)-d/2 < s ∧
    130*s+2/100000 < T ∧ residualTest C T r s 128 := by
  dsimp only [residualTest]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem cycleBarrier (δ r s : ℚ) (hr : 3*δ < 2*r)
    (hs : 9*r+15*δ/2-1/4 < s) (hc : 1/2+δ-2*r+510*s < 11*(2*r+δ)) :
    δ < 127/10664 := by linarith

/-- At equal offsets the second moment has a zero exponent on the
equal frequencies. The fourth moment has the following upper bound
when only two position variables are retained. -/
theorem cycleJunction (δ r s : ℚ) (hr : 2*δ < r)
    (hs : 9*r+15*δ/2-1/4 < s) :
    let d := 1/2+δ-2*r
    let T := 2*r+2*δ
    s ≤ 0 ∨ d+14*s < 6*T ∨ d+30*s < 7*T ∨ d+62*s < 8*T ∨
    d+126*s < 9*T ∨ d+254*s < 10*T ∨ d+510*s < 11*T ∨ 256*s < T →
    δ < 31/3156 := by
  dsimp only
  rintro (h|h|h|h|h|h|h|h) <;> linarith

theorem cycleJunctionEnd :
    let δ := (31:ℚ)/3156
    let r := 2*δ
    let T := 2*r+2*δ
    let d := 1/2+δ-2*r
    let s := 9*r+15*δ/2-1/4
    let C := d-5*T+62*s
    3/320 < δ ∧ δ < 1/100 ∧ 0 < s ∧ 32*s < T ∧ 4*r < C ∧
    T < 4*r ∧ 32*s < C/2 ∧ 32*s+C/2 = 2*T ∧
    16*r < 1/2-δ ∧ 4*r < d/2 ∧ d+126*s=9*T := by norm_num

theorem narrowJunction (e L U z B : ℚ) (he : e < 1/100)
    (hl : L = 1/2-e) (hu : U = 1/2+e) (hz : z ≤ U-L)
    (hb : B+5*(1/2+1/100)/3 < 1) :
    49/100 < L ∧ U < 51/100 ∧ z < 2/100 ∧ B < 15/100 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end FixedResidueHughes
