import FixedResidueHughes.Exponents

namespace FixedResidueHughes

theorem strictLevels :
    (1/2 + 51/2000 : ℚ) = 1051/2000 ∧
    (1/2 + 33/2000 : ℚ) = 1033/2000 ∧
    (91/180 : ℚ) < 11/21 ∧ (11/21 : ℚ) < 21/40 ∧
    (21/40 : ℚ) < 1051/2000 ∧ (1051/2000 : ℚ) < 11/20 ∧
    (11/20 : ℚ) < 4/7 ∧ (189826/379629 : ℚ) < 1033/2000 := by norm_num

theorem doubleCentre (k θ : ℚ) (hk : 3 ≤ k) (hθ : 0 < θ) :
    θ*(1+1/k) < θ*(1+1/(k-1)) := by
  have h : 0 < k-1 := by linarith
  exact mul_lt_mul_of_pos_left (by
    have := one_div_lt_one_div_of_lt h (show k-1 < k by linarith)
    linarith) hθ

theorem killedOrder (k : ℕ) (hk : 0 < k) (δ : ℚ) (hδ : 1/180 ≤ δ) :
    2/3-2*δ ≤ (1/2+δ)*(1+1/(k:ℚ)) + 2*k*δ := by
  have h := bestOrder k hk
  unfold surplus at h
  linarith only [h,hδ,mul_le_mul_of_nonneg_left hδ (show 0 ≤ 2*(k:ℚ) by positivity),
    mul_le_mul_of_nonneg_right hδ (show 0 ≤ 1+1/(k:ℚ) by positivity)]

/-- After removal of bad local frequencies, g measures the common modulus
lost and f the total loss in the three dual lengths. -/
theorem tripleSchedule (δ u ρ g f : ℚ)
    (caseRange : (δ ≤ 33/2000 ∧ u ≤ 1/10) ∨ (δ ≤ 51/2000 ∧ u ≤ 13/250))
    (hr : 18/100 ≤ ρ) (hr' : ρ ≤ 181/1000)
    (hg : 0 ≤ g) (hf : f ≤ 3*g) :
    let θ := 1/2+δ
    let cost := 2*(2*δ+u-2*g)
    let len := 3*θ+u-1-f
    cost < ρ+u ∧ cost < len-(θ-g+ρ)/2 ∧ cost < (θ-g+ρ)/2 ∧
    (2/25 ≤ g → cost < 0) := by
  dsimp only
  rcases caseRange with h|h <;> rcases h with ⟨h₁,h₂⟩ <;>
    refine ⟨?_,?_,?_,fun _ => ?_⟩ <;> linarith

def liftRanges (δ η : ℚ) :=
  (δ ≤ 33/2000 ∧ η ≤ 1001/10000) ∨ (δ ≤ 51/2000 ∧ η ≤ 11/200)

theorem twoLift (δ η b : ℚ) (hu : δ ≤ 51/2000)
    (h : 0 ≤ η) (hu' : η ≤ 3/100) (hb : 0 < b) (hb' : b ≤ 3/100000) :
    let ρ := δ+η+b
    let D := 1/2-η-b
    let H := 2*δ+b
    δ-η < ρ ∧ H < 2*ρ ∧ 2*H+2*ρ < D/2 ∧ D < 1/2-η := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem splitLift (δ η b v : ℚ) (hr : liftRanges δ η)
    (hη : 3/100 ≤ η) (hb : 0 < b) (hb' : b ≤ 3/100000)
    (hv : 2*δ+b < v) (hv' : v ≤ 2*δ+b+1/10000) :
    let ρ := δ+η+b
    let D := 1/2-η-b
    let H := 2*δ+b
    δ-η < 0 ∧ H < v ∧ v < ρ ∧ 2*H+ρ+v/2 < D/2 := by
  dsimp only
  rcases hr with ⟨h,h'⟩|⟨h,h'⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem middleRange (δ η ε : ℚ) (hu : δ ≤ 51/2000)
    (h : 11/200 ≤ η) (h' : η ≤ 17/200) (he : 0 < ε) (he' : ε ≤ 1/1000000) :
    let γ := 1/2-η
    let ω := δ/2
    let d : ℚ := 1/10000
    12*ω+6*d < γ ∧ γ < 1/2-2*ω-8*ε ∧ 1/4+12*ω+4*d+100*ε < γ ∧
    32*ω+10*d+400*ε < γ ∧ γ < 1/2-4*ω-2*d-50*ε ∧
    72*ω+24*d < 1 ∧ 48*ω+16*d+4*η < 1 ∧ 64*ω+20*d+2*η < 1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem stopRange (δ : ℚ) (hu : δ ≤ 51/2000) :
    let t : ℚ := 13/250
    let ν : ℚ := 13/100
    2*δ < t ∧ 2*t < ν ∧ 3*ν-1/2+2*δ < 0 ∧ 3*ν/2-1/4+2*δ < 0 ∧
    585/1000-t > 1/2+δ ∧ 1/10+δ < ν := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem highRange (s l δ : ℚ) (h : 585/1000 ≤ s) (h' : s ≤ 3/5)
    (hl : 13/100 ≤ l) (hl' : l ≤ 83/400) (hd : 0 ≤ δ) (hu : δ ≤ 51/2000) :
    let e := max 0 (2*s-1-l)+1/1000
    0 < e ∧ e < 13/100 ∧ e < s-1/2-δ ∧ s-1/2+δ < l ∧
    2*s-l-1-e < 0 ∧ 2*s-3/2-e-δ < 0 ∧ s-1+2*δ < 0 ∧
    2*s-l-3/2-e+δ < 0 ∧ 3*(e+l)/2+s/2-3/4+δ/2+7/64 < 0 ∧
    2*s-3/2-δ+(s-1/2+δ-e)/2+7/64 < 0 ∧ 2*s-5/4+δ/2 < 0 := by
  dsimp only
  rcases le_total 0 (2*s-1-l) with hm|hm
  · rw [max_eq_right hm]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left hm]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem fourRough (a b c d : ℚ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (hd : 13/100 ≤ d) (hs : a+b+c+d=1) (ha : a < 415/1000) :
    b+c < 585/1000 ∧ (585/1000 < a+d → d < 83/400) ∧
    (3/5 < a+d → 585/1000 < 1-a ∧ 1-a < 3/5 ∧ d < 1/5) := by
  refine ⟨?_,fun _ => ?_,fun _ => ⟨?_,?_,?_⟩⟩ <;> linarith

theorem manyRough (a b d : ℚ) (hab : b ≤ a) (ha : a < 415/1000)
    (h : 585/1000 < a+b) (hd : 13/100 ≤ d) (ht : a+b+3*d ≤ 1) :
    415/1000 < a+d ∧ a+d < 585/1000 := by constructor <;> linarith

theorem smallPair (a b c d : ℚ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (h : a+b < 2/5) (hd : 13/100 ≤ d) :
    (a+b+c < 2/5 → 2/5 < a+b+c+d ∧ a+b+c+d < 585/1000) ∧
    a+b+c < 3/5 ∧ c < 1/5 := by
  refine ⟨fun _ => ⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem noBalancedSubset (a b c u : ℚ)
    (ha : a > 1/5) (hb : b > 1/5) (hc : c > 1/5)
    (h : a+b+c+u=1) (h₁ : a+b > 3/5) (h₂ : b+c > 3/5) (h₃ : a+c > 3/5) :
    u < 1/10 ∧ a+u < 2/5 ∧ b+u < 2/5 ∧ c+u < 2/5 ∧ 3/5 < a+b+c := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

end FixedResidueHughes
