import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FixedResidueHughes

theorem fixedCuts (t : ℚ) :
    2*(1/8 : ℚ)+2*(1/32 : ℚ) < 1-t ↔ t < 11/16 := by
  constructor <;> intro h <;> linarith

theorem variableCuts (ρ t : ℚ) (hp : 0 < ρ) (ht : t ≤ 1-ρ) :
    0 < ρ/32 ∧ 2*(ρ/8)+2*(ρ/32)+11*ρ/16 ≤ 1-t ∧ t < 1 := by
  constructor
  · linarith
  constructor <;> linarith

theorem openSchedule (t : ℚ) (h : t < 1) :
    ∃ ρ : ℚ, 0 < ρ ∧ ρ ≤ 1/4 ∧ 2*(ρ/8)+2*(ρ/32) < 1-t := by
  refine ⟨min (1/4) (1-t), lt_min (by norm_num) (by linarith), min_le_left _ _, ?_⟩
  linarith [min_le_right (1/4 : ℚ) (1-t)]

def segmentGain (a δ b : ℚ) := (1/2-a-2*δ)*b/(b+1)

theorem segmentSchedule (a σ δ b : ℚ) (hb : 8 ≤ b)
    (hs : σ < (1/2-a-2*δ-σ)*b) : σ < segmentGain a δ b := by
  unfold segmentGain
  rw [lt_div_iff₀ (by linarith : 0 < b+1)]
  linarith

theorem doubleExchange (a δ b ε : ℚ) (hb : 8 ≤ b)
    (hs : (1/2-a-ε/2) < (ε/2-2*δ)*b) :
    -2 * segmentGain a δ b < -1+2*a+ε := by
  have h := segmentSchedule a (1/2-a-ε/2) δ b hb (by linarith)
  linarith

theorem relativeSieve (r p e : ℚ) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (he : e ≤ r*p) : max (e-r*p) 0 = 0 ∧ max e 0 ≤ r*p := by
  exact ⟨max_eq_right (by linarith), max_le he (mul_nonneg hr hp)⟩

theorem pathBudget (K δ E : ℚ) (hk : 4*E+20 < K*δ) :
    (1/2-K*(δ/2))/2 < -E ∧ 1/2-δ-(E+5) < -E+1/2-δ ∧
    2*E < K*δ/2 := by
  constructor
  · linarith
  constructor <;> linarith

theorem holderCancellation (R : ℚ) (hr : 1 ≤ R) :
    (2*R-1)/(4*R)+(2*R-1)/(4*R)+1/(2*R) = 1 ∧
    2*(1/(4*R))-1/(2*R) = 0 ∧
    2*((1-1/R)/2+(1/R)/4)+1/(2*R) = 1 := by
  have h : 0 < R := by linarith
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

def capped (z : ℚ) := max (1/2) (min 1 (3/4+z/4))

def envelope (a u x : ℚ) := min (-1/2+x/2) (capped (x-u)) - a*x

def corner (u : ℚ) := if u ≤ 2 then (3 : ℚ) else if u ≤ 3 then 5-u else 2

def peak (a u : ℚ) :=
  if u ≤ 2 then 1-3*a else if u ≤ 3 then (4-u)/2-a*(5-u) else 1/2-2*a

theorem crossing (u : ℚ) : capped (corner u-u) = -1/2+corner u/2 := by
  unfold capped corner
  split
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    norm_num
  · split
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      norm_num

theorem peakValue (a u : ℚ) : -1/2 + corner u/2 - a * corner u = peak a u := by
  unfold corner peak
  split
  · ring
  · split <;> ring

theorem cappedSlope (x y d : ℚ) (h : x ≤ y+d) (hd : 0 ≤ d) :
    capped x ≤ capped y+d/4 := by
  unfold capped
  have h₁ := le_max_left (1/2 : ℚ) (min 1 (3/4+y/4))
  have h₂ := le_max_right (1/2 : ℚ) (min 1 (3/4+y/4))
  apply max_le
  · linarith
  rcases le_total 1 (3/4+y/4) with h' | h'
  · rw [min_eq_left h'] at h₂ ⊢
    linarith [min_le_left (1 : ℚ) (3/4+x/4)]
  · rw [min_eq_right h'] at h₂ ⊢
    linarith [min_le_right (1 : ℚ) (3/4+x/4)]

theorem exactMaximum (a u₀ : ℚ) (ha : 1/4 < a) (hb : a < 1/2) :
    IsGreatest {y | ∃ u x, u₀ ≤ u ∧ y = envelope a u x} (peak a u₀) := by
  constructor
  · refine ⟨u₀,corner u₀,le_rfl,?_⟩
    rw [envelope, crossing, min_self, peakValue]
  rintro y ⟨u,x,hu,rfl⟩
  rw [← peakValue, envelope]
  rcases le_total x (corner u₀) with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr h),
      min_le_left (-1/2+x/2) (capped (x-u))]
  · have hs := cappedSlope (x-u) (corner u₀-u₀) (x-corner u₀)
      (by linarith) (by linarith)
    rw [crossing] at hs
    linarith only [hs,mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr h),
      min_le_right (-1/2+x/2) (capped (x-u))]

/-- The logarithmic scales of the precision, degree of imbalance and prime cutoff. -/
def feasible (β κ ω γ : ℚ) :=
  0 < β ∧ β < ω ∧ ω < γ ∧ γ < κ ∧ κ < 1

theorem rateProjection (β κ : ℚ) :
    (∃ ω γ, feasible β κ ω γ) ↔ 0 < β ∧ β < κ ∧ κ < 1 := by
  constructor
  · rintro ⟨ω,γ,h₀,h₁,h₂,h₃,h₄⟩
    exact ⟨h₀,lt_trans h₁ (lt_trans h₂ h₃),h₄⟩
  rintro ⟨h₀,h₁,h₂⟩
  exact ⟨(2*β+κ)/3,(β+2*κ)/3,h₀,by linarith,by linarith,by linarith,h₂⟩

theorem splitBudget (v ε m d : ℚ) (hv : 0 < v) (he : 0 < ε)
    (he' : ε ≤ 1/2) (hm : 16*v ≤ m) (hd : d ≤ v) :
    ε*d-m/8 ≤ -3*v/2 ∧ ε*(-(v/ε)) = -v := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hd he.le,
      mul_le_mul_of_nonneg_right he' hv.le, hm]
  · field_simp

theorem shortDispersion (ν Δ : ℚ) (h : ν ≤ 79/500) (hd : Δ < 1/180) :
    3*ν-1/2+2*Δ < 0 ∧ 3*ν/2-1/4+2*Δ < 0 := by
  constructor <;> linarith

theorem longDispersion (s l δ : ℚ) (hs : s < 4/7) (hl : l ≤ s/2)
    (hd : 0 ≤ δ) (h : (1-s)/2 ≤ l ∨ (s ≤ 551/1000 ∧ 79/500 ≤ l)) :
    3*s-l-3/2-δ < 0 ∧ 3*s/2+l/2-1 < 0 := by
  rcases h with h|⟨h,h'⟩ <;> constructor <;> linarith

theorem spectralLoss (s l e δ : ℚ) :
    (s+(s-l)+l-(e+(s-1/2+δ)+(s-1/2-δ-e)))*(7/64) = 7/64 := by ring

theorem amplified (s l e δ : ℚ) (hs : s ≤ 3/5) (hl : 79/500 ≤ l)
    (hδ : 0 ≤ δ) (hd : δ < 1/180)
    (he : 1/1000 ≤ e) (hlo : 2*s-l-1+1/1000 ≤ e)
    (hhi : e+l ≤ 201/1000) :
    2*s-l-1-e ≤ -1/1000 ∧ 2*s-3/2-e-δ < 0 ∧ s-1+2*δ < 0 ∧
    2*s-l-3/2-e+δ < 0 ∧
    3*(e+l)/2+s/2-3/4+δ/2+7/64 < -3/100 ∧
    e+l+s-1+7/64 < -3/100 ∧ 3*(s-1/2)-δ < 2*l := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Joint truncation of two divisors costs one short-factor threshold. -/
def surplus (k δ : ℚ) := 2/3-2*δ-(1/2+δ)*(1+1/k)-2*k*δ

theorem orderSeven (δ : ℚ) : 0 < surplus 7 δ ↔ δ < 1/180 := by
  unfold surplus
  constructor <;> intro h <;> linarith

theorem bestOrder (k : ℕ) (hk : 0 < k) : surplus k (1/180) ≤ 0 := by
  have hp : (0 : ℚ) < k := by exact_mod_cast hk
  unfold surplus
  field_simp
  rcases (show k ≤ 6 ∨ 7 ≤ k by omega) with h|h
  · have h' : (k : ℚ) ≤ 6 := by exact_mod_cast h
    nlinarith only [sq_nonneg ((k : ℚ)-6), h']
  · have h' : (7 : ℚ) ≤ k := by exact_mod_cast h
    nlinarith only [sq_nonneg ((k : ℚ)-7), h']

theorem factoredSchedule (δ : ℚ) (h : δ < 1/180) :
    ∃ t : ℚ, 2*δ < t ∧ t < 1/50 ∧ 14*δ < 2/3-t-(1/2+δ)*(1+1/7) ∧
      2*δ < 3/250 := by
  refine ⟨2*δ+(1/180-δ),?_⟩
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem combinedDivisors (d₁ d₂ g t δ σ : ℚ) (h : t ≤ d₁+d₂)
    (h₁ : d₁ < t) (h₂ : d₂ < t) (hg : 0 ≤ g) (hs : g ≤ σ)
    (ht : 2*δ+2*σ < t) :
    2*δ < d₁+d₂-2*g ∧ d₁+d₂-2*g < 2*t ∧ (t/2-g ≤ d₁-g ∨ t/2-g ≤ d₂-g) := by
  refine ⟨by linarith,by linarith,?_⟩
  by_cases h' : t/2 ≤ d₁
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem fourPartition (a b c d : ℚ) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 79/500 ≤ d) (hs : a+b+c+d = 1) (h : a+b < 2/3) :
    (d ≤ (1-(a+d))/2) ∧
    (3/5 < a+d → 2/5 < a ∧ a < 1/2 ∧ 1-a < 3/5 ∧ d < 1/5) ∧
    (b+c ≤ 281/500 ∧ (551/1000 < b+c → (1-(b+c))/2 ≤ c)) := by
  refine ⟨by linarith,fun ht => ?_,by linarith,fun ht => ?_⟩
  · refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · linarith

theorem highAmplifier (s l δ : ℚ) (h : 551/1000 ≤ s)
    (hd : 0 ≤ δ) (hd' : δ < 1/180) (hs : s ≤ 3/5)
    (hl : 79/500 ≤ l) (hl' : l ≤ (1-s)/2 ∨ l ≤ 1/5) :
    let e := max 0 (2*s-1-l)+1/1000
    2*s-l-1-e < 0 ∧ e < s-1/2-δ ∧ e < 79/500 ∧ s-1/2+δ < l ∧
    3*(e+l)/2+s/2-3/4+δ/2+7/64 < 0 ∧ e+l+s-1+7/64 < 0 ∧
    3*(s-1/2)-δ ≤ 2*l+3*e := by
  dsimp only
  rcases le_total 0 (2*s-1-l) with hm|hm
  · rw [max_eq_right hm]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rw [max_eq_left hm]
    rcases hl' with h'|h' <;> refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

def gaussSurplus (k δ : ℚ) := 23/45-2*δ/5-2*δ-(1/2+δ)*(1+1/k)-2*k*δ

theorem gaussBest (k : ℕ) (hk : 0 < k) : gaussSurplus k (23/759258) ≤ 0 := by
  have hp : (0 : ℚ) < k := by exact_mod_cast hk
  unfold gaussSurplus
  field_simp
  rcases (show k ≤ 90 ∨ 91 ≤ k by omega) with h|h
  · have h' : (k : ℚ) ≤ 90 := by exact_mod_cast h
    nlinarith only [sq_nonneg ((k : ℚ)-90), h']
  · have h' : (91 : ℚ) ≤ k := by exact_mod_cast h
    nlinarith only [sq_nonneg ((k : ℚ)-91), h']

theorem gaussianShort (ν δ : ℚ) (hν : ν ≤ 3/25) (hd : δ < 23/759258)
    (h : 0 ≤ δ) :
    3*ν-1/2+29*δ/9+1/9 < 0 ∧
    ∃ t s : ℚ, 2*δ < t ∧ t < 1/50 ∧ 508/1000 < s ∧ s < 23/45-2*δ/5 ∧
      182*δ < s-t-(1/2+δ)*(1+1/91) := by
  refine ⟨by linarith, 2*δ+(23/759258-δ), 23/45-2*δ/5-(23/759258-δ), ?_⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem gaussianLong (s l δ s₀ : ℚ) (hb : 508/1000 < s₀)
    (ht : s₀ < 23/45-2*δ/5) (h : 1/2 ≤ s) (hs : s ≤ 3/5)
    (hd : 0 ≤ δ) (hd' : δ ≤ 23/759258) (hl : 3/25 ≤ l) (hl' : l ≤ s/2)
    (hz : s₀ < s → l ≤ 1/5) :
    let e := if s ≤ s₀ then 0 else max 0 (2*s-1-l)+1/1000
    2*s-l-1-e < 0 ∧ e ≤ s-1/2 ∧ e < 3/25 ∧ s-1/2+δ < l ∧
    3*(e+l)/2+s/2-3/4+δ/2+1/9 < 0 ∧
    2*s-3/2-δ+(s-1/2+δ-e)/2+1/9 < 0 := by
  dsimp only
  split
  · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · rename_i hh
    specialize hz (lt_of_not_ge hh)
    rcases le_total 0 (2*s-1-l) with hm|hm
    · rw [max_eq_right hm]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
    · rw [max_eq_left hm]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem densityGate (δ ρ η : ℚ) (h : δ ≤ η) (h' : δ+η < ρ) :
    2*δ < ρ := by linarith

end FixedResidueHughes
