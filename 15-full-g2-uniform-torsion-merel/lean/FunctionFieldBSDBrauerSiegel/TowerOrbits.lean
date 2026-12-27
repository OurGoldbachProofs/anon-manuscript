module

public import FunctionFieldBSDBrauerSiegel.ArtinInvariant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

open Finset

/-- Orbit lengths for the non-exceptional characters. -/
def orbitRank {ι : Type*} (I : Finset ι) (extra : ℕ) := I.card + extra

theorem ulmerTower {ι : Type*} (I : Finset ι) (period : ι → ℕ) (N n h extra : ℕ)
    (hn : 2 ≤ n) (partition : (∑ i ∈ I, period i) + h = N+1)
    (short : ∀ i ∈ I, period i ≤ 2*n)
    (exceptional : h ≤ 2 ∨ (h ≤ 6 ∧ 1 ≤ extra)) :
    N ≤ 2*n * orbitRank I extra + 1 := by
  have hsum := sum_le_card_nsmul I period (2*n) short
  rw [smul_eq_mul, mul_comm] at hsum
  have ex : h ≤ 2 + 2*n*extra := by
    rcases exceptional with H | ⟨H, he⟩
    · omega
    · have := Nat.mul_le_mul_left (2*n) he
      omega
  unfold orbitRank
  rw [mul_add]
  linarith only [partition, hsum, ex]

theorem towerSlope {p n r : ℕ} (hp : 1 < p)
    (h : p^n ≤ 2*n*r+1) :
    (1 - 1 / (p : ℝ)^n)/2 ≤
    (r : ℝ) * (Real.log ((p : ℝ)^n) / Real.log p) / (p : ℝ)^n := by
  have hl := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast hp)
  have h' : (p : ℝ)^n ≤ 2*n*r+1 := by exact_mod_cast h
  rw [Real.log_pow, mul_div_cancel_right₀ _ hl.ne']
  field_simp
  linarith

/-- An even exponent with p = 5 has precisely two exceptional characters. -/
theorem fiveEven (n : ℕ) : 5^(2*n) % 6 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

theorem exceptionalSmallLevel :
    (2+4) / 2 + 1 = (4 : ℕ) ∧ 2*1*4+1 < 11 ∧ 2*1*5+1 = 11 := by decide

theorem cyclicCentralFactor (z : ℂ) (m : ℕ) :
    (1-z)*(∑ i ∈ range m, z^i) = 1-z^m ∧
    (∑ i ∈ range m, (1 : ℂ)^i) = m := by
  constructor
  · linear_combination -(mul_geom_sum z m)
  · simp

theorem legendreProduct {ι : Type*} (I : Finset ι) (m : ι → ℕ)
    (pos : ∀ i ∈ I, 0 < m i) :
    1 ≤ (∏ i ∈ I, (m i : ℝ)) ∧
    (∏ i ∈ I, (∑ j ∈ range (m i), (1 : ℝ)^j)) = ∏ i ∈ I, (m i : ℝ) := by
  constructor
  · exact one_le_prod₀ (fun i hi => by exact_mod_cast pos i hi)
  · simp

theorem kloostermanFactor {u v : ℂ} {Q : ℂ} (hq : Q ≠ 0) (h : u*v = Q) :
    (1-u^2/Q)*(1-v^2/Q) = (4*Q-(u+v)^2)/Q := by
  field_simp
  linear_combination (u*v+3*Q) * h

theorem schreierProduct {ι : Type*} (I : Finset ι) (m : ι → ℕ) (u v Q : ι → ℂ)
    (hq : ∀ i ∈ I, Q i ≠ 0) (h : ∀ i ∈ I, u i * v i = Q i) :
    (∏ i ∈ I, (m i : ℂ) * ((1-u i^2/Q i)*(1-v i^2/Q i))) =
    ∏ i ∈ I, (m i : ℂ) * ((4*Q i-(u i+v i)^2)/Q i) := by
  apply prod_congr rfl
  intro i hi
  rw [kloostermanFactor (hq i hi) (h i hi)]

theorem wildInfinity {N a b : ℕ} (h : 6*a = N+b) (hb : b < 6) :
    N + (N+2*b) = 12*a ∧ 1+(N+2) > a := by
  omega

theorem constantBaseRanks (b : ℕ) :
    0 + 4 * (1 : ℤ) * (↑b - 1) + 4 * 1 = 4 * ↑b ∧
    (0 : ℤ) + (↑b - 1) = 0 ↔ b = 1 := by omega

theorem ordinaryPair {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v) :
    u*v/(u*v) = 1 ∧ v*u/(u*v) = 1 ∧ u*u/(u*v) ≠ 1 ∧ v*v/(u*v) ≠ 1 := by
  have h := mul_ne_zero hu hv
  rw [div_self h, mul_comm v u, div_self h, ne_eq, div_eq_one_iff_eq h, ne_eq,
    div_eq_one_iff_eq h]
  simp [hu, hv, hne, hne.symm]

#print axioms ulmerTower
#print axioms towerSlope
#print axioms fiveEven
#print axioms exceptionalSmallLevel
#print axioms cyclicCentralFactor
#print axioms legendreProduct
#print axioms kloostermanFactor
#print axioms schreierProduct
#print axioms wildInfinity
#print axioms constantBaseRanks
#print axioms ordinaryPair

end FunctionFieldBSDBrauerSiegel
