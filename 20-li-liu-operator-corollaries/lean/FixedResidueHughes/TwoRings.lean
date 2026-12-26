import FixedResidueHughes.PlaneRanges
import FixedResidueHughes.PlaneDispersion

namespace FixedResidueHughes

def fullPlane (η y e g w a f l α β R : ℚ) : Prop :=
  let n := 1/2-η
  let j := n-y-e-w
  let M := 2*η+2*y+e-g-f
  let K := a-l+n-j
  let τ := M-j
  let C := M-α-β
  let s := 3*a+M-j-n-2*l+2/100000
  1/100000 ≤ s →
    s < 42/1000 ∧ 42/1000 < M+a-l-n ∧ 42/1000 < a-l ∧
    2*s+2*α < K+τ ∧ 4*s+2*β < K+τ ∧
    2*R*s < C ∧ R*s+C < K+τ ∧ R*s < K ∧ R*s < τ

set_option maxHeartbeats 2000000 in
theorem integerPlaneBudget (η y e g w a f l α : ℚ)
    (hη : η ≤ 69170/1000000) (hy : y ≤ 127343/1000000) (he : e ≤ 42/1000000)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (ha : a ≤ y-g-w) (hf : 0 ≤ f) (hl : 0 ≤ l)
    (hα : 1308/10000 ≤ α) (hα' : α ≤ 1309/10000) :
    fullPlane η y e g w a f l α 0 2 := by
  dsimp only [fullPlane]
  intro hs
  (repeat' apply And.intro) <;> linarith

set_option maxHeartbeats 2000000 in
theorem gaussianPlaneBudget (η y e g w a f l α β : ℚ)
    (hη : η ≤ 97210/1000000) (hy : y ≤ 106263/1000000) (he : e ≤ 42/1000000)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (ha : a ≤ y-g-w) (hf : 0 ≤ f) (hl : 0 ≤ l)
    (hα : 1012/10000 ≤ α) (hα' : α ≤ 1013/10000)
    (hβ : 912/10000 ≤ β) (hβ' : β ≤ 913/10000) :
    fullPlane η y e g w a f l α β 4 := by
  dsimp only [fullPlane]
  intro hs
  (repeat' apply And.intro) <;> linarith

theorem planeDiagonalBudget (Δ η y e g w a : ℚ)
    (h : (Δ ≤ 31820/1000000 ∧ η ≤ 69170/1000000) ∨
         (Δ ≤ 26550/1000000 ∧ η ≤ 97210/1000000))
    (hl : 32/1000 ≤ η) (hy : y ≤ 4*Δ+63/1000000)
    (he : 0 < e) (he' : e ≤ 42/1000000) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hu : a ≤ y-g-w) :
    let n := 1/2-η
    let j := n-y-e-w
    let m := 2*η+2*y+e-g
    0 < j ∧ a+j < n ∧ 2*a < j ∧ 3*a < n ∧ 2*a < m ∧
      Δ+η+y+42/1000000 < 32/100 ∧ 2*Δ+42/1000000 < Δ+η := by
  dsimp only
  rcases h with ⟨_,_⟩|⟨_,_⟩ <;> (repeat' apply And.intro) <;> linarith

theorem twoRingFree (δ u ρ g f : ℚ)
    (hc : (δ ≤ 31820/1000000 ∧ u ≤ 64/1000 ∧ 210/1000 ≤ ρ ∧ ρ ≤ 211/1000) ∨
      (δ ≤ 26550/1000000 ∧ u ≤ 10421/100000 ∧ 2108/10000 ≤ ρ ∧ ρ ≤ 2109/10000))
    (hg : 0 ≤ g) (hf : f ≤ 3*g) :
    let θ := 1/2+δ
    let e := 2*(2*δ+u-2*g)
    e < ρ+u ∧ e < 3*θ+u-1-f-(θ-g+ρ)/2 ∧ e < (θ-g+ρ)/2 ∧
      (8/100 ≤ g → e < 0) := by
  dsimp only
  rcases hc with ⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;>
    refine ⟨?_,?_,?_,fun _ => ?_⟩ <;> linarith

theorem integerStops (Δ : ℚ) (h : Δ ≤ 31820/1000000) :
    let t := (64:ℚ)/1000
    let ν := (14628:ℚ)/100000
    2*Δ < t ∧ 2*t < 136/1000 ∧ 7*ν > 1 ∧ 3*(1/2+Δ)/2+t < 1 ∧
    1/6-2*ν/3 < 6916/100000 ∧ 1/2+6916/100000-t > 1/2-6916/100000 ∧
    150*ν+96*Δ < 25 := by
  dsimp only
  (repeat' apply And.intro) <;> linarith

end FixedResidueHughes
