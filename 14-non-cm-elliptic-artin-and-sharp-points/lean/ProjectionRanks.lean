import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace ProjectionRanks

def cut (g k : ℕ) := 4*k*g^2 - 2*g

theorem threshold (g k r : ℝ) (hg : 1 ≤ g) (hk : 1 ≤ k) (hr : 0 < r) :
    (g-1/(2*k))*(1/g+2/r) ≤ 1 ↔ 4*k*g^2-2*g ≤ r := by
  field_simp
  constructor <;> intro h <;> linarith

theorem overlap (g k r : ℝ) (hg : 1 ≤ g) (hk : 1 ≤ k) (hr : 0 < r) :
    2*g^2/(r+2*g) < 1/(2*k) ↔ 4*k*g^2-2*g < r := by
  field_simp
  constructor <;> intro h <;> linarith

theorem gap (g k r : ℝ) (hg : 1 ≤ g) (hk : 1 ≤ k) (hr : 0 < r)
    (h : r < 4*k*g^2-2*g) :
    ∃ γ : ℝ, 1/(2*k) < γ ∧ 1 < (g-γ)*(1/g+2/r) := by
  have p : 1/(2*k) < 2*g^2/(r+2*g) := by field_simp; linarith
  obtain ⟨γ,ha,hb⟩ := exists_between p
  refine ⟨γ,ha,?_⟩
  field_simp at hb ⊢
  linarith

theorem critical (g k : ℝ) (hg : 1 ≤ g) (hk : 1 ≤ k) :
    let R := 4*k*g^2-2*g
    (g-1/(2*k))*(1/g+2/R) = 1 := by
  dsimp
  have hp : 0 < 4*k*g^2-2*g := by
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg g)]
  generalize he : 4*k*g^2-2*g = R at *
  field_simp
  rw [← he]
  ring

theorem examples :
    cut 2 4 = 60 ∧ cut 2 3 = 44 ∧ cut 3 6 = 210 ∧ cut 3 4 = 138 ∧
    cut 4 8 = 504 ∧ cut 4 5 = 312 := by decide

theorem independentRestriction (r a b : ℕ)
    (hr : 44 ≤ r) (ha : r ≤ a+6) (hb : r ≤ b+6) :
    r < 2*a ∧ r < 2*b := by omega

theorem sufficient (a b r : ℕ) (h : 44 ≤ max a b) (h1 : a ≤ r) (h2 : b ≤ r) :
    7 ≤ r-a ∨ 7 ≤ r-b ∨ (44 ≤ r ∧ r < 2*a ∧ r < 2*b) := by omega

theorem forced (a b : ℕ) (h : 7 ≤ a) (k : 44 ≤ b) :
    51 ≤ a+b := by omega

theorem labels (r a b : ℕ) (x : r ≤ a + 6) (y : r ≤ b + 6)
    (u : a ≤ r) (v : b ≤ r) :
    1 ≤ (4+(r-a)+(r-b))/3 ∧ (4+(r-a)+(r-b))/3 ≤ 5 := by omega


-- Rank of the image of a ball after projection to a quotient.
theorem projected (k d r loss : ℝ) (hk : 1 ≤ k) 
    (hr : k*(r-loss) > d*r) (hp : 0 < r) : d/k < (r-loss)/r := by
  rw [div_lt_div_iff₀ (by linarith) hp]
  linarith

theorem criticalMass (A B x y m : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hA : m*x ≤ A) (hB : m*y ≤ B) (hm : 0 ≤ m) :
    m^2*(x*y) ≤ A*B := by
  rw [show m^2*(x*y)=m*x*(m*y) by ring]
  exact mul_le_mul hA hB (by positivity) ((by positivity : 0 ≤ m*x).trans hA)

-- A single nonzero fixed elliptic covector suffices for an upper bound.
theorem oneFactor (r : ℝ) (hr : 0 < r) :
    (2-1/4)*(1/2+2/r) ≤ 1 ↔ 28 ≤ r := by
  field_simp
  constructor <;> intro h <;> linarith

theorem productCut (k : ℕ) :
    cut k 2 = 8*k^2-2*k ∧ cut k 3 = 12*k^2-2*k := by
  simp [cut]

theorem universalRanks (a b : ℕ) (ha : 7 ≤ a) (hb : a ≤ b) :
    (29 ≤ b ∨ 7 ≤ b-a) ↔
      ∀ r : ℕ, b ≤ r → r ≤ a+b → 29 ≤ r ∨ 7 ≤ r-a := by
  constructor
  · intros
    omega
  · intro h
    exact h b le_rfl (by omega)

theorem correlated (a b r : ℕ) (hu : b ≤ r) (hl : a ≤ b)
    (hc : 28 ≤ r) (h : r-a ≤ 6) :
    r < 2*a ∧ r < 2*b ∧ (r=a ↔ a=b ∧ b=r) := by omega

theorem projectionPrice (q : ℝ) (hq : 1 < q) :
    (q^2-1)/(q-1) = q+1 := by
  rw [div_eq_iff (by linarith : q-1 ≠ 0)]
  ring

theorem gapLoss (x : ℝ) (hl : 1/6 ≤ x) (hu : x ≤ 1/4) :
    Real.log (x/(1/6)) ≤ 1/2 := by
  have hi := Real.log_le_sub_one_of_pos (show 0 < x/(1/6) by linarith)
  linarith

theorem graphMass (d y left right : ℝ) (hd : 0 < d)
    (hy : y ≤ d*Real.log ((1/4)/(1/6)))
    (hl : left + right ≤ d/2) : 0 ≤ d - y - left - right := by
  linarith only [hy,hl,mul_le_mul_of_nonneg_left (gapLoss (1/4) (by norm_num) le_rfl) hd.le]

end ProjectionRanks

#print axioms ProjectionRanks.threshold
#print axioms ProjectionRanks.overlap
#print axioms ProjectionRanks.gap
#print axioms ProjectionRanks.critical
#print axioms ProjectionRanks.examples
#print axioms ProjectionRanks.independentRestriction
#print axioms ProjectionRanks.sufficient
#print axioms ProjectionRanks.forced
#print axioms ProjectionRanks.labels
#print axioms ProjectionRanks.projected
#print axioms ProjectionRanks.criticalMass
#print axioms ProjectionRanks.oneFactor
#print axioms ProjectionRanks.productCut
#print axioms ProjectionRanks.universalRanks
#print axioms ProjectionRanks.correlated
#print axioms ProjectionRanks.projectionPrice
#print axioms ProjectionRanks.gapLoss
#print axioms ProjectionRanks.graphMass
