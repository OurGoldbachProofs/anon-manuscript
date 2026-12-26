import FixedResidueHughes.JoinedDispersion

namespace FixedResidueHughes

theorem planeLiftTable (β Δ t : ℚ) (hb : 136/1000 ≤ β) (hu : β ≤ 14645/100000)
    (hd : 0 ≤ Δ) (hd' : Δ ≤ 315/10000)
    (ht : 315/10000 ≤ t) (ht' : t ≤ 31521/1000000) :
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

theorem planeLiftShortMargin (Δ β : ℚ) (hu : Δ ≤ 315/10000) (h : β ≤ 136/1000) :
    2*β+2*Δ < 1/2 ∧ 3*β+2*Δ+7/64*(1+2*Δ-6*β) < 1/2 := by
  constructor <;> linarith

theorem planeLiftStops (Δ : ℚ) (h : Δ ≤ 315/10000) :
    let t := (64:ℚ)/1000
    let ν := (14645:ℚ)/100000
    2*Δ < t ∧ 2*t < 136/1000 ∧ 7*ν > 1 ∧ 3*(1/2+Δ)/2+t < 1 ∧
    1/6-2*ν/3 < 6910/100000 ∧ 1/2+6910/100000-t > 1/2-6910/100000 ∧
      1-t > 1/2+Δ := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem planeLiftFour (a b c d : ℚ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 14645/100000 ≤ d) (h : a+b+c+d=1) (ha : a < 43090/100000) :
    b+c < 56910/100000 ∧ (56910/100000 < a+d → d < 21545/100000) ∧
    (3/5 < a+d → 56910/100000 < 1-a ∧ 1-a < 3/5 ∧ d < 1/5) := by
  refine ⟨?_,fun _ => ?_,fun _ => ⟨?_,?_,?_⟩⟩ <;> linarith

theorem planeLiftMany (a b v : ℚ) (hv : 14645/100000 ≤ v)
    (ht : a+b+3*v ≤ 1) : a+b < 56910/100000 := by linarith

theorem planeLiftSmall (a b c : ℚ) (hab : b ≤ a) (hbc : c ≤ b)
    (hc : 14645/100000 ≤ c) (h : a+b < 2/5) :
    43090/100000 < a+b+c ∧ a+b+c < 3/5 ∧ c < 1/5 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem planeLiftTriple (δ u ρ g f : ℚ)
    (hc : (δ ≤ 315/10000 ∧ u ≤ 64/1000) ∨ (δ ≤ 2600/100000 ∧ u ≤ 1/10))
    (hr : 21/100 ≤ ρ) (hr' : 211/1000 ≥ ρ)
    (hg : 0 ≤ g) (hf : f ≤ 3*g) :
    let θ := 1/2+δ
    let e := 2*(2*δ+u-2*g)
    e < ρ+u ∧ e < 3*θ+u-1-f-(θ-g+ρ)/2 ∧ e < (θ-g+ρ)/2 ∧
      (2/25 ≤ g → e < 0) := by
  dsimp only
  rcases hc with ⟨_,_⟩|⟨_,_⟩ <;> refine ⟨?_,?_,?_,fun _ => ?_⟩ <;> linarith

theorem planeLiftDomain (s l δ : ℚ) (hs : 56910/100000 ≤ s) (hs' : s ≤ 3/5)
    (hl : 14645/100000 ≤ l) (hl' : l ≤ 21545/100000)
    (hd : 0 ≤ δ) (hu : δ ≤ 315/10000) :
    let e := max 0 (2*s-1-l)+1/2000
    let k := s-1/2-δ-e
    0 < e ∧ 0 < k ∧ k+2*e < s-l ∧ k+e < 14645/100000 ∧
      s-1/2+δ < 14645/100000 ∧ l < 2*(14645/100000) ∧ k+(s-1/2+δ) < l := by
  dsimp only
  rcases le_total 0 (2*s-1-l) with h|h
  · rw [max_eq_right h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 800000 in
theorem planeLiftOff (s l δ e k z : ℚ) (hs' : s ≤ 3/5)
    (hl : 14645/100000 ≤ l) (hl' : l ≤ 21545/100000)
    (hd : 0 ≤ δ) (hu : δ ≤ 315/10000)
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
