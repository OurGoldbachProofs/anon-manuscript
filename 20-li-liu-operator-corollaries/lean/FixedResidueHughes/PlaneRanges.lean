import FixedResidueHughes.PlaneCompletion

namespace FixedResidueHughes

def planeRegion (Δ η : ℚ) : Prop :=
  (Δ ≤ 315/10000 ∧ η ≤ 691/10000) ∨ (Δ ≤ 26/1000 ∧ η ≤ 100001/1000000)

theorem planeRemainders (Δ η y e g w a : ℚ)
    (h : planeRegion Δ η) (hl : 32/1000 ≤ η) (hy : y ≤ 4*Δ+63/1000000)
    (he : 0 < e) (he' : e ≤ 42/1000000) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hu : a ≤ y-g-w) :
    let n := 1/2-η
    let j := n-y-e-w
    let m := 2*η+2*y+e-g
    0 < j ∧ a+j < n ∧ 2*a < j ∧ 3*a < n ∧ 2*a < m ∧
      Δ+η+y+42/1000000 < 32/100 ∧ 2*Δ+42/1000000 < Δ+η := by
  dsimp only
  rcases h with ⟨_,_⟩|⟨_,_⟩ <;> (repeat' apply And.intro) <;> linarith

def planeConditions (η y e g w a f l α β R : ℚ) : Prop :=
  let n := 1/2-η
  let j := n-y-e-w
  let M := 2*η+2*y+e-g-f
  let K := a-l+n-j
  let τ := M-j
  let C := M-α-β
  let s := 3*a+M-j-n-2*l+2/100000
  1/100000 ≤ s →
    s < 38/1000 ∧ 38/1000 < M+a-l-n ∧ 38/1000 < a-l ∧
    2*s+2*α < K+τ ∧ 4*s+2*β < K+τ ∧
    2*R*s < C ∧ R*s+C < K+τ ∧ R*s < K ∧ R*s < τ

set_option maxHeartbeats 2000000 in
theorem rationalPlane (η y e g w a f l α : ℚ)
    (hη : η ≤ 691/10000) (hy : y ≤ 126063/1000000) (he : e ≤ 42/1000000)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (ha : a ≤ y-g-w) (hf : 0 ≤ f) (hl : 0 ≤ l)
    (hα : 128/1000 ≤ α) (hα' : α ≤ 1281/10000) :
    planeConditions η y e g w a f l α 0 2 := by
  dsimp only [planeConditions]
  intro hs
  (repeat' apply And.intro) <;> linarith

set_option maxHeartbeats 2000000 in
theorem complexPlane (η y e g w a f l α β : ℚ)
    (hη : η ≤ 100001/1000000) (hy : y ≤ 104063/1000000) (he : e ≤ 42/1000000)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (ha : a ≤ y-g-w) (hf : 0 ≤ f) (hl : 0 ≤ l)
    (hα : 102/1000 ≤ α) (hα' : α ≤ 1021/10000)
    (hβ : 1/10 ≤ β) (hβ' : β ≤ 1001/10000) :
    planeConditions η y e g w a f l α β 4 := by
  dsimp only [planeConditions]
  intro hs
  (repeat' apply And.intro) <;> linarith

theorem planeLimits (Δ h : ℚ) :
    let M := 2*h+8*Δ
    let E := 24*Δ+4*h-1
    let T := (3*h+20*Δ-1/2)/2
    (M+3*E < 3*T ↔ 100*Δ+19*h < 9/2) ∧
      (6*E < T ↔ 268*Δ+45*h < 23/2) ∧
      (M+7*E < 4*T ↔ 136*Δ+24*h < 6) := by
  dsimp only
  (repeat' apply And.intro) <;> constructor <;> intro <;> linarith

end FixedResidueHughes
