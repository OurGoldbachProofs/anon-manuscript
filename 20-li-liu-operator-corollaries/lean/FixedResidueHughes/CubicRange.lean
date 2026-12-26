import FixedResidueHughes.CubicDual

namespace FixedResidueHughes

theorem tripleRoom (δ u ρ z f w : ℚ)
    (hz : 0 ≤ z) (hf : 3*z ≤ f) (hw : 3*w ≤ f)
    (h : (δ=4859/100000 ∧ u=0 ∧ 194364/1000000 ≤ ρ ∧ ρ ≤ 194366/1000000) ∨
         (δ=955/100000 ∧ u=1/10 ∧ 138204/1000000 ≤ ρ ∧ ρ ≤ 138206/1000000)) :
    let q := 1/2+δ
    let T := 2*δ+u-f+w
    4*δ+u < ρ ∧ 2*T < q/2-z ∧ (q/2 ≤ z+ρ → T < 0) ∧
    11*δ/2+2*u > 1/4 := by
  dsimp only
  rcases h with ⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> refine ⟨?_,?_,fun _ => ?_,?_⟩ <;> linarith

theorem threeBlocks (ρ z c f a b v : ℚ) (hl : 194364/1000000 ≤ ρ)
    (hr : ρ ≤ 194366/1000000) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (h : z+c ≤ 1726/100000) (hf : 3*z ≤ f)
    (ha : 25698/100000 ≤ a) (ha' : a ≤ 25699/100000)
    (hb : 22246/100000 ≤ b) (hb' : b ≤ 22247/100000)
    (hv : 15342/100000 ≤ v) (hv' : v ≤ 15343/100000) :
    let δ := (4859:ℚ)/100000
    let m := 1/2+δ-z+2*ρ-2*c
    let t := m-(1/2+3*δ-f)
    let C := m-a-b-v
    let s := 1726/100000-z-c
    ρ+3*δ/2-1/4-z-c < s ∧ 2*s < t-a ∧ 4*s < t-b ∧ 8*s < t-v ∧
    8*s < C/2 ∧ 8*s < t-C/2 ∧ z+2*c+2*(1726/100000) < a := by
  dsimp only
  (repeat' apply And.intro) <;> linarith

theorem fourBlocks (ρ z c f a b v d : ℚ) (hl : 138204/1000000 ≤ ρ)
    (hr : ρ ≤ 138206/1000000) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (h : z+c ≤ 254/100000) (hf : 3*z ≤ f)
    (ha : 15218/100000 ≤ a) (ha' : a ≤ 15219/100000)
    (hb : 14710/100000 ≤ b) (hb' : b ≤ 14711/100000)
    (hv : 13694/100000 ≤ v) (hv' : v ≤ 13695/100000)
    (hd : 11662/100000 ≤ d) (hd' : d ≤ 11663/100000) :
    let δ := (955:ℚ)/100000
    let m := 1/2+δ-z+2*ρ-2*c
    let t := m-(1/2+3*δ+1/10-f)
    let C := m-a-b-v-d
    let s := 254/100000-z-c
    ρ+3*δ/2+1/10-1/4-z-c < s ∧ 2*s < t-a ∧ 4*s < t-b ∧ 8*s < t-v ∧
    16*s < t-d ∧ 16*s < C/2 ∧ 16*s < t-C/2 ∧ z+2*c+2*(254/100000) < a := by
  dsimp only
  (repeat' apply And.intro) <;> linarith

theorem cubicCaps (δ u r s : ℚ) (hr : 4*δ+u < r)
    (hs : 3*δ/2+u+r-1/4 < s) :
    let M := 1/2+δ+2*r
    let T := 2*r-2*δ-u
    (M+6*s < 3*T ∨ M+14*s < 4*T ∨ M+30*s < 5*T ∨ M+62*s < 6*T ∨ 64*s < T) →
    (u=0 → δ < 7/144) ∧ (u=1/10 → δ < 3/314) := by
  dsimp only
  rintro (h|h|h|h|h) <;> constructor <;> intro <;> linarith

theorem freeLegTest (δ u : ℚ) (hd : δ=1018/100000) (hu : u ≤ 96/1000) :
    11*δ/2+2*u+2/100000 < 1/4 := by linarith

end FixedResidueHughes
