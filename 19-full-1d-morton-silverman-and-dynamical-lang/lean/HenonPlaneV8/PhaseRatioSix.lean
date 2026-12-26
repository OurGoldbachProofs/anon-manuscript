import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace SexticPhaseRatio

/-- The first term of large binary denominator can lose a bit only at a
fourfold disc, and its preceding exponents are then integers. -/
theorem fourfold {k m : ℕ} (hk : k ≤ 6) (hp : 0 < k) (hm : 0 < m)
    (h : (k - 1) * m ≤ 5) (hd : 4 ∣ k) : k = 4 ∧ m = 1 := by
  have h4 : k = 4 := by omega
  rw [h4] at h
  exact ⟨h4, by omega⟩

/-- With an integral centre and one outside root, its distance is 1. -/
theorem oneOutside {q : ℚ} {b : ℕ} (h : q ≤ 2) (hb : 0 < b)
    (h' : (b : ℚ) < q) : b = 1 := by
  have : b < 2 := by exact_mod_cast h'.trans_le h
  omega

/-- Two unequal distances fixed individually by rotations are impossible. -/
theorem twoOutside {q : ℚ} {b c : ℕ} (h : q ≤ 2) (hb : 0 < b) (hc : 0 < c)
    (u : (b : ℚ) < q) (v : (c : ℚ) < q) : b = c :=
  (oneOutside h hb u).trans (oneOutside h hc v).symm

def shrink (a q : ℚ) : ℚ := (4*q + 2*a)/6

theorem shrink_interval {a q : ℚ} (h : a < q) :
    a < shrink a q ∧ shrink a q < q := by
  unfold shrink
  constructor <;> linarith

theorem escape_interval {a r q : ℚ} (h : a < r) (h' : r < q) :
    a < shrink a r ∧ shrink a r < shrink a q := by
  exact ⟨(shrink_interval h).1, by unfold shrink; linarith⟩

/-- When at least two of five roots are outside, the worst loss is affine. -/
theorem rootPair {a q u v r : ℚ} (hu : u ≤ a) (hv : v ≤ a)
    (h : 6*r ≤ 4*q+u+v) : r ≤ shrink a q := by
  unfold shrink
  linarith

/-- A disc meeting only the smaller cluster pays a larger contraction. -/
theorem outerPair {a q r : ℚ} (h : 6*r ≤ 3*q+3*a) :
    r-a ≤ (q-a)/2 := by linarith

theorem affineIteration {u : ℕ → ℚ} {a c : ℚ} (hc : 0 ≤ c)
    (h : ∀ i, u (i+1) - a ≤ c * (u i - a)) (n : ℕ) :
    u n - a ≤ c^n * (u 0 - a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (h n).trans (mul_le_mul_of_nonneg_left ih hc)

theorem ordinaryEnvelope :
    2*(2/3:ℚ)^5*(5/6)^2 < 1/5 ∧
    2*(2/3:ℚ)*(5/6)^2 < 1 ∧
    shrink (1/2) (shrink (1/2) (shrink (1/2) 2)) < 1 ∧
    (2/3:ℚ)^4 * shrink (1/2) (shrink (1/2) (shrink (1/2) 2)) < 1/5 := by
  decide +kernel

/-- Before successive visits to a point of local degree six there is
at least one step of degree at most five. -/
def lap (a q : ℚ) : ℚ := 5/6 * shrink a q

theorem fiveVisits {a q : ℚ} (ha : 1/2 ≤ a) (hq : q ≤ 2) :
    lap a (lap a (lap a (lap a q))) < a := by
  unfold lap shrink
  linarith

theorem highFifth {q : ℚ} (h : q ≤ 2) :
    shrink (1/2) (shrink (1/2) (shrink (1/2) q)) < 1 := by
  unfold shrink
  linarith

/-- At equal half-integer levels the last fourfold source is on a
sixteenth lattice and the preceding contractions exhaust the gap. -/
theorem levelGap {a q : ℚ} {n h : ℤ} (ha : 2*a = h) (hu : 16*q = n)
    (hlt : a < q) : 1/16 ≤ q-a := by
  have h' : (8 : ℚ)*h < n := by linarith
  have hi : 8*h < n := by exact_mod_cast h'
  have hj : (8:ℚ)*h + 1 ≤ n := by exact_mod_cast (show 8*h + 1 ≤ n by omega)
  linarith

theorem levelProducts :
    (1/2:ℚ)*(2/3)^6 < 1/16 ∧ (3/2:ℚ)*(2/3)^6*(1/2)^2 < 1/16 ∧
    (3/2:ℚ)*(2/3)^5*(1/2)^4 < 1/60 := by
  decide +kernel

/-- Worst order for an alternating pair of unequal ceilings. -/
theorem unequalPair {a b q : ℚ} (h : b+1/2 ≤ a) (hq : q ≤ 2) (ha : 1 ≤ a) :
    shrink b (shrink a (shrink b (shrink a (shrink b q)))) < a ∧
    shrink b (shrink a (shrink b (shrink a q))) < a := by
  unfold shrink
  constructor <;> linarith

theorem mixedPair {a q : ℚ} (ha : 1/2 ≤ a) (hq : q ≤ 2) :
    shrink 0 (shrink a (shrink 0 (shrink a (shrink 0 (shrink a q))))) < a ∧
    shrink 0 (shrink a (shrink 0 (shrink a (shrink 0 q)))) < a := by
  unfold shrink
  constructor <;> linarith

theorem crossingGap {q r a b m k : ℚ} (h : 6*r = k*q+b)
    (h₁ : r ≤ a) (h₂ : a < q) (hm : 0 < m) (hk : 0 < k) (hk' : k < 6)
    (hg : ∃ z : ℤ, 2*m*((6-k)*a-b) = z) : 1 < 12*m*(q-r) := by
  obtain ⟨z,hz⟩ := hg
  have hu : 0 < (6-k)*a-b := by linarith [mul_pos hk (sub_pos.mpr h₂)]
  have hv : 0 < (z : ℚ) := hz ▸ mul_pos (by positivity) hu
  have hw : 1 ≤ z := by
    have : 0 < z := by exact_mod_cast hv
    omega
  have hi : (1 : ℚ) ≤ z := by exact_mod_cast hw
  have hh : (6-k)*a-b < 6*(q-r) := by
    linarith [mul_pos (sub_pos.mpr hk') (sub_pos.mpr h₂)]
  linarith [mul_lt_mul_of_pos_left hh hm]

theorem chargedBits {s u v : ℕ} (track : s+v = 3+u) (budget : u ≤ v+6) :
    s ≤ 9 := by omega

theorem phaseBound {s t : ℕ} (hs : s ≤ 9) (ht : t ≤ 1) :
    2^s*3^t ≤ 1536 := by
  calc
    2^s*3^t ≤ 2^9*3^1 := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) hs) (Nat.pow_le_pow_right (by decide) ht)
    _ = 1536 := by decide

#print axioms fourfold
#print axioms oneOutside
#print axioms twoOutside
#print axioms shrink_interval
#print axioms escape_interval
#print axioms rootPair
#print axioms outerPair
#print axioms affineIteration
#print axioms ordinaryEnvelope
#print axioms fiveVisits
#print axioms highFifth
#print axioms levelGap
#print axioms levelProducts
#print axioms unequalPair
#print axioms mixedPair
#print axioms crossingGap
#print axioms chargedBits
#print axioms phaseBound
end SexticPhaseRatio
