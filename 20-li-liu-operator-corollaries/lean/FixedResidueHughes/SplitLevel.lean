import FixedResidueHughes.JoinedDispersion

namespace FixedResidueHughes

theorem splitLevelTable (β Δ t : ℚ) (hb : 131/1000 ≤ β) (hu : β ≤ 14380/100000)
    (hd : 0 ≤ Δ) (hd' : Δ ≤ 350/10000)
    (ht : 350/10000 ≤ t) (ht' : t ≤ 35021/1000000) :
    let q := 1/2+Δ
    let H := β+2*Δ-t
    let c := q-t
    let n := H+3*β-t
    let target := 2*q+4*β-3*t
    let E := 2*H+4*β-t
    0 < H ∧ 2*t < β ∧ 3*H+2*β < E ∧
    H+2*β+2*c < target ∧ n ≤ 4*β ∧ 0 < 2*c-6*β ∧
    E+2*c+n+2*β < 2*target ∧
    E+2*c+8*β+7/32*(2*c-6*β) < 2*target ∧ q+β < 1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem splitLevelShortMargin (Δ β : ℚ) (hu : Δ ≤ 350/10000) (h : β ≤ 131/1000) :
    2*β+2*Δ < 1/2 ∧ 3*β+2*Δ+7/64*(1+2*Δ-6*β) < 1/2 := by
  constructor <;> linarith

theorem splitLevelStops (Δ : ℚ) (h : Δ ≤ 350/10000) :
    let t := (706:ℚ)/10000
    let ν := (14380:ℚ)/100000
    2*Δ < t ∧ 2*t < 14380/100000 ∧ 7*ν > 1 ∧ 3*(1/2+Δ)/2+t < 1 ∧
    1/6-2*ν/3 < 7490/100000 ∧ 1/2+7490/100000-t > 1/2-7490/100000 ∧
      1-t > 1/2+Δ := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem splitLevelFour (a b c d : ℚ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 14380/100000 ≤ d) (h : a+b+c+d=1) (ha : a < 42510/100000) :
    b+c < 57490/100000 ∧ (57490/100000 < a+d → d < 21300/100000) ∧
    (3/5 < a+d → 57490/100000 < 1-a ∧ 1-a < 3/5 ∧ d < 1/5) := by
  refine ⟨?_,fun _ => ?_,fun _ => ⟨?_,?_,?_⟩⟩ <;> linarith

theorem splitLevelMany (a b v : ℚ) (hv : 14380/100000 ≤ v)
    (ht : a+b+3*v ≤ 1) : a+b < 57490/100000 := by linarith

theorem splitLevelSmall (a b c : ℚ) (hab : b ≤ a) (hbc : c ≤ b)
    (hc : 14380/100000 ≤ c) (h : a+b < 2/5) :
    42510/100000 < a+b+c ∧ a+b+c < 3/5 ∧ c < 1/5 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem splitLevelDomain (s l δ : ℚ) (hs : 57490/100000 ≤ s) (hs' : s ≤ 3/5)
    (hl : 14380/100000 ≤ l) (hl' : l ≤ 21300/100000)
    (hd : 0 ≤ δ) (hu : δ ≤ 350/10000) :
    let e := max 0 (2*s-1-l)+1/2000
    let k := s-1/2-δ-e
    0 < e ∧ 0 < k ∧ k+2*e < s-l ∧ k+e < 14380/100000 ∧
      s-1/2+δ < 14380/100000 ∧ l < 2*(14380/100000) ∧ k+(s-1/2+δ) < l := by
  dsimp only
  rcases le_total 0 (2*s-1-l) with h|h
  · rw [max_eq_right h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 800000 in
theorem splitLevelOff (s l δ e k z : ℚ) (hs' : s ≤ 3/5)
    (hl : 14380/100000 ≤ l) (hl' : l ≤ 21300/100000)
    (hd : 0 ≤ δ) (hu : δ ≤ 350/10000)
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

theorem compositeVariance (β ξ : ℚ)
    (hb : 131/1000 ≤ β) (ht : ξ ≤ 35021/1000000) :
    2*(85/100)*β+ξ < 2*β ∧ 6*(1-85/100:ℚ) < 1 ∧ 2 < 6*(85/100-1/2:ℚ) := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem lastPrimeLarge (β h : ℚ)
    (hb : 131/1000 ≤ β) (hp : β-h ≤ 706/10000) :
    2*h > β-h := by linarith

theorem commonFactorCost (M N D g : ℚ) (hd : 0 < D) (hg : 0 < g) :
    M/D*(N/g)^2/D*D = M*N^2/(g^2*D) := by field_simp

end FixedResidueHughes
