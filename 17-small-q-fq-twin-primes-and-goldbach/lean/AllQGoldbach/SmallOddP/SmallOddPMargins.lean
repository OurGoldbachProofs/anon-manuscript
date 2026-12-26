import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.SmallOddP.SmallOddPMargins

/-- A positive rational test for the exponential of the entropy at (x/N,y/N). -/
def num (N y : ℕ) : ℕ :=
  ((N-y)^(N-y) * (2*N-y)^(2*N-y))^2

def den (N x y : ℕ) : ℕ :=
  (x^x * (N-y-x)^(N-y-x) * y^y * (2*(N-y))^(2*(N-y)))^2

def below (N x y q : ℕ) : Prop := num N y < q^y * den N x y
def above (N x y q : ℕ) : Prop := q^y * den N x y < num N y

theorem universalCorner : above 32 11 12 1070 ∧ below 32 11 12 1071 := by
  unfold above below den num
  decide +kernel

theorem charFiveCorner : above 17 6 7 565 ∧ below 17 6 7 566 := by
  unfold above below den num
  decide +kernel

theorem charSevenCorner : above 56 21 23 546 ∧ below 56 21 23 547 := by
  unfold above below den num
  decide +kernel

theorem auxiliaryCorner : above 200 75 83 508 ∧ below 200 75 83 509 := by
  unfold above below den num
  decide +kernel

theorem branchConversion (p u v : ℚ) :
    (p-1)*(v-u) < 1-u-v ↔ p*v-(p-2)*u < 1 := by
  constructor <;> intro h <;> linarith

theorem auxiliaryLimit {p m a l d : ℚ} (hp : 1 < p) (ha : (p-1)*a < m)
    (hl : p*l < a) (hd : d < a+l) :
    p*(p-1)*d < (p+1)*m := by
  have h₀ : 0 < p := by linarith
  have h₁ := mul_lt_mul_of_pos_left hd (mul_pos h₀ (sub_pos.mpr hp))
  have h₂ := mul_lt_mul_of_pos_left hl (sub_pos.mpr hp)
  have h₃ := mul_lt_mul_of_pos_left ha (show 0 < p+1 by linarith)
  linarith only [h₁,h₂,h₃]

theorem auxiliaryConversion (p u v : ℚ) :
    p*(p-1)*(v-u) < (p+1)*(1-u-v) ↔
    (p^2+1)*(v-u) < (p+1)*(1-2*u) := by
  constructor <;> intro h <;> linarith

/-- Strict feasibility of the three simultaneous length conditions. -/
theorem feasible {p m d : ℚ} (hp : 3 ≤ p)
    (hd : m ≤ (p-1)*d) (h : p*(p-1)*d < (p+1)*m) :
    ∃ a l : ℚ, 0 < l ∧ p*l < a ∧ (p-1)*a < m ∧ d < a+l ∧ p*l < d := by
  have hp' : 0 < p-1 := by linarith
  have h₁ : p*d/(p+1) < m/(p-1) := by
    rw [div_lt_div_iff₀ (by linarith) hp']
    linarith
  obtain ⟨a, ha, hb⟩ : ∃ a : ℚ, p*d/(p+1) < a ∧ a < m/(p-1) :=
    ⟨(p*d/(p+1)+m/(p-1))/2, by linarith, by linarith⟩
  rw [div_lt_iff₀ (by linarith)] at ha
  rw [lt_div_iff₀ hp'] at hb
  have had : a < d := lt_of_mul_lt_mul_left (by linarith : (p-1)*a < (p-1)*d) hp'.le
  have h₂ : d-a < a/p := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨l, hl, hla⟩ : ∃ l : ℚ, d-a < l ∧ l < a/p :=
    ⟨(d-a+a/p)/2, by linarith, by linarith⟩
  rw [lt_div_iff₀ (by linarith)] at hla
  exact ⟨a,l,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem rawMinimum {u v a : ℚ} (hb : 2*a ≤ 1)
    (hh : v ≤ 4*u-1) (hw : u+a*(1-2*u) ≤ v) :
    1+2*a ≤ (3+2*a)*v ∧ 1+a ≤ (3+2*a)*u := by
  have h := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb)
  constructor <;> linarith

theorem sevenMin {u v : ℚ} (h : 3/8 ≤ u) (hw : 4*(1-2*u) ≤ 25*(v-u)) :
    83/200 ≤ v := by linarith

theorem elevenMin {u v : ℚ} (h : 73/195 ≤ u) (hw : 6*(1-2*u) ≤ 61*(v-u)) :
    4747/11895 ≤ v := by linarith

theorem thirteenMin {u v : ℚ} (h : 99/269 ≤ u) (hw : 7*(1-2*u) ≤ 85*(v-u)) :
    8912/22865 ≤ v := by linarith

end ExactOddAsymptotic.SmallOddP.SmallOddPMargins
