import FixedResidueHughes.SquareTriple
import FixedResidueHughes.LocalCycles

namespace FixedResidueHughes

/-- Two expressions for the residual dual variable. -/
theorem positionFrequency {K : Type} [CommRing K] (j v L D : K) :
    j*L-D*v = j*L + D*(-v) ∧ j*L-(j*L-D*v)=D*v := by
  constructor <;> ring

theorem dualSlope {K : Type} [Field K] (u v a b c : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u = c/a) (hv : v = c/b) :
    u*a=v*b := by rw [hu,hv,div_mul_cancel₀ _ ha,div_mul_cancel₀ _ hb]

theorem slopeZero (u v a b : ℕ) (hab : a.Coprime b) (h : u*a=v*b)
    (hu : u < b) : u=0 ∧ v=0 := by
  have hd : b ∣ u*a := h.symm ▸ dvd_mul_left b v
  have h' := hab.symm.dvd_of_dvd_mul_right hd
  have hz : u=0 := Nat.eq_zero_of_dvd_of_lt h' hu
  rw [hz,zero_mul] at h
  exact ⟨hz, (mul_eq_zero.mp h.symm).resolve_right (Nat.ne_of_gt (hz ▸ hu))⟩

/-- Among four translates a corner occurs once, even if two others coincide. -/
theorem cornerUnique {K : Type} [Field K] (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : (2:K) ≠ 0) :
    (0 ≠ u ∧ 0 ≠ v ∧ 0 ≠ u+v) ∨ (u ≠ 0 ∧ u ≠ v ∧ u ≠ u+v) := by
  by_cases a : u+v=0
  · right
    refine ⟨hu,fun he => ?_,by rwa [a]⟩
    rw [← he,← two_mul] at a
    exact mul_ne_zero h hu a
  exact Or.inl ⟨hu.symm,hv.symm,Ne.symm a⟩

theorem liftDerivative {R : Type} [CommRing R] (s u w v p t : R)
    (hp : p^2=0) (hs : s^2=w*v) (ht : 2*s*t=w*u) :
    (s+p*t)^2=w*(v+p*u) := by linear_combination hs+p*ht+t^2*hp

/-- Norm of the sum of four radicals by successive changes of sign. -/
def pairedNorm {R : Type} [CommRing R] (a b u : R) : R := (u^2+a-b)^2-4*a*u^2

theorem pairChange {R : Type} [CommRing R] (a b t : R) :
    pairedNorm (a^2) (b^2) t =
    ((t+a)+b)*((t+a)-b)*((t-a)+b)*((t-a)-b) := by unfold pairedNorm; ring

theorem polePattern {R : Type} [CommRing R] (a b c : R) :
    pairedNorm a 0 0=a^2 ∧ pairedNorm 0 b 0=b^2 ∧ pairedNorm 0 0 c=c^4 := by
  unfold pairedNorm
  refine ⟨?_,?_,?_⟩ <;> ring

theorem positionBudget (r δ η : ℚ) :
    let d := 1/2+δ-2*r
    let b := 2*r-δ-η
    let H := 2*r+δ-η
    2*(H+2*r-b)-d/2 = 5*r+7*δ/2-1/4 ∧ 4*r-b=2*r+δ+η := by
  dsimp only
  constructor <;> ring

def bandSaving (r δ : ℚ) := max (2/10000) (5*r+7*δ/2-1/4+3/100000)

theorem outerBudget (η δ r : ℚ)
    (hd : 1/200 ≤ δ) (hu : δ ≤ 251/50000) (he : 1/25 ≤ η)
    (he' : η ≤ 1137/25000)
    (hr : η+δ+2/1000000 ≤ r) (hr' : r ≤ η+δ+4/1000000) :
    let d := 1/2+δ-2*r
    let T := 2*r+δ+η
    let s := bandSaving r δ
    η+δ < r ∧ 2*r+δ-η+2*r < d/2 ∧ 4*(r+δ)-d/2 < s ∧
      s < 21/1000 ∧ 1/10 < T-2*s-4/100000 ∧ 6/100 < T-4*s-4/100000 := by
  dsimp only [bandSaving]
  rcases le_total (2/10000:ℚ) (5*r+7*δ/2-1/4+3/100000) with h|h
  · rw [max_eq_right h]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left h]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem residualBudget (η δ r e f : ℚ)
    (hd : 1/200 ≤ δ) (hu : δ ≤ 251/50000) (he : 1/25 ≤ η)
    (he' : η ≤ 1137/25000)
    (hr : η+δ+2/1000000 ≤ r) (hr' : r ≤ η+δ+4/1000000)
    (he₀ : 0 ≤ e) (he₁ : e ≤ 4/100000)
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ 4/100000) :
    let d := 1/2+δ-2*r
    let T := 2*r+δ+η
    let s := bandSaving r δ
    let C := d-2*T+6*s+e+f
    8*s < C ∧ C+4*s < 2*T ∧ C-T < 4*r ∧ 4*s < T := by
  dsimp only [bandSaving]
  rcases le_total (2/10000:ℚ) (5*r+7*δ/2-1/4+3/100000) with h|h
  · rw [max_eq_right h]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left h]
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem sharedBudget (T C s g h e f : ℚ) (hs : 0 ≤ s) (hc : 8*s < C) (hc' : C+4*s < 2*T)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (he : 0 < e) (hf : 0 < f) :
    let U := T-2*g
    let V := T-2*h
    let a := T-2*s-e
    let b := T-4*s-f
    let t := s-g-h
    2*t < U-a ∧ 4*t < V-b ∧ 4*t < C/2 ∧
      4*t + max 0 (C-U)+max 0 (C-V) < C := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  rcases le_total 0 (C-(T-2*g)) with i|i <;>
    rcases le_total 0 (C-(T-2*h)) with j|j <;>
      simp only [max_eq_left,max_eq_right,i,j] <;> linarith

theorem doubleSwitchLimit (δ η r s : ℚ)
    (hr : η+δ < r) (hs : 5*r+7*δ/2-1/4 < s)
    (hc : 1/2+δ-2*r+10*s < 4*(2*r+δ+η)) :
    η+2*δ < 1/18 ∧ (δ ≤ η → δ < 1/54) := by
  refine ⟨?_,fun _ => ?_⟩ <;> linarith

theorem centerBudget (η δ r : ℚ) (hd : δ ≤ 1/198)
    (he : η ≤ 6/1000) (hr : 12/1000 ≤ r) (hr' : r ≤ 121/10000) :
    η+δ < r ∧ 3*δ < 2*r ∧ 16*(r+δ) < 1/2+δ-2*r := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem sideBudget (η δ r : ℚ) (hd : δ ≤ 1/198)
    (he : η ≤ 1/25) (hr : 451/10000 ≤ r) (hr' : r ≤ 452/10000) :
    η+δ < r ∧ 8*(r+δ) < 1/2+δ-2*r := by constructor <;> linarith

def variableSaving (r δ t : ℚ) := max (2/10000) (5*r+7*δ/2-1/4+3*t)

theorem openBand (η δ r t : ℚ)
    (ht : 0 < t) (ht' : t ≤ 1/1000000)
    (hd : 1/200 ≤ δ) (hu : δ+10*t ≤ 1/198) (he : 1/25 ≤ η)
    (he' : η ≤ 1/22+t)
    (hr : η+δ+2*t ≤ r) (hr' : r ≤ η+δ+4*t) :
    let d := 1/2+δ-2*r
    let T := 2*r+δ+η
    let s := variableSaving r δ t
    η+δ < r ∧ 2*r+δ-η+2*r < d/2 ∧ 4*(r+δ)-d/2 < s ∧
      s < 21/1000 ∧ 1/10 < T-2*s-4*t ∧ 6/100 < T-4*s-4*t ∧ T < 4*r := by
  dsimp only [variableSaving]
  rcases le_total (2/10000:ℚ) (5*r+7*δ/2-1/4+3*t) with h|h
  · rw [max_eq_right h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left h]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem openResidual (η δ r t e f : ℚ)
    (ht : 0 < t) (ht' : t ≤ 1/1000000)
    (hd : 1/200 ≤ δ) (hu : δ+10*t ≤ 1/198) (he : 1/25 ≤ η)
    (he' : η ≤ 1/22+t)
    (hr : η+δ+2*t ≤ r) (hr' : r ≤ η+δ+4*t)
    (he₀ : 0 ≤ e) (he₁ : e ≤ 4*t) (hf₀ : 0 ≤ f) (hf₁ : f ≤ 4*t) :
    let d := 1/2+δ-2*r
    let T := 2*r+δ+η
    let s := variableSaving r δ t
    let C := d-2*T+6*s+e+f
    8*s < C ∧ C+4*s < 2*T := by
  dsimp only [variableSaving]
  rcases le_total (2/10000:ℚ) (5*r+7*δ/2-1/4+3*t) with h|h
  · rw [max_eq_right h]
    constructor <;> linarith
  · rw [max_eq_left h]
    constructor <;> linarith

theorem fixedSieveLimit (δ η r s : ℚ)
    (hl : 1/22 ≤ η) (hr : η+δ < r) (hs : 5*r+7*δ/2-1/4 < s)
    (hc : 1/2+δ-2*r+10*s < 4*(2*r+δ+η)) :
    δ/2 < 1/396 := by
  have h := doubleSwitchLimit δ η r s hr hs hc
  linarith [h.1]

end FixedResidueHughes
