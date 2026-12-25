import TwistCompatibility.Elliptic.Instances.Reciprocal

noncomputable section
namespace TwistCompatibility.Elliptic.Descent
open TwistCompatibility.Genus2.Curves (bits)

theorem spread_bits (k x j : ℕ) (hj : j < k) :
    (spread k x).testBit (2*j) = x.testBit j ∧
    (spread k x).testBit (2*j+1) = false := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero =>
      have h : x%2 < 2^2 := by omega
      rw [spread,add_comm,Nat.testBit_two_pow_mul_add _ h,Nat.testBit_two_pow_mul_add _ h]
      simpa using Nat.testBit_lt_two_pow (show x%2 < 2^1 by omega)
    | succ j =>
      have h : x%2 < 2^2 := by omega
      rw [spread,add_comm,Nat.testBit_two_pow_mul_add _ h,Nat.testBit_two_pow_mul_add _ h,
        ite_eq_right (by omega),ite_eq_right (by omega),show 2*(j+1)-2=2*j by omega,
        show 2*(j+1)+1-2=2*j+1 by omega,Nat.testBit_succ x j]
      exact ih _ _ (by omega)

theorem double_bits (x j : ℕ) :
    (2*x).testBit (2*j+1) = x.testBit (2*j) := by
  rw [Nat.testBit_succ]
  simp

theorem double_spread (k x j : ℕ) (hj : j < k) :
    (2*spread k x).testBit (2*j) = false := by
  cases j with
  | zero => simp
  | succ j =>
    rw [show 2*(j+1)=2*j+1+1 by omega,Nat.testBit_succ]
    simpa using (spread_bits k x j (by omega)).2

def slot (c : Curve) (j : Fin (src c).length) (m : Fin 2) : Fin (dim c) :=
  ⟨2*j.val + m.val,by
    have hj := j.isLt
    simp [src] at hj
    unfold dim
    omega⟩

theorem unit_slot (c : Curve) (q : ℕ) (j : Fin (src c).length) (m i : Fin 2) :
    (unitRow c q i).testBit (slot c j m).val =
    (decide (i = m) && decide (jacobiSym (src c)[j.val] q ≠ 1)) := by
  have hs := spread_bits _ (sourceWord q (src c)) _ j.isLt
  rw [source_bit _ _ _ j.isLt] at hs
  fin_cases i <;> fin_cases m <;> simp [unitRow,slot,hs,double_bits,double_spread _ _ _ j.isLt]

/-- The two new-place equations read the Legendre symbols of the old
sources in the two respective copies of the square-class space. -/
theorem unit_column (c : Curve) {q : ℕ} [Fact q.Prime]
    (h : ∀ a ∈ src c, a.gcd q = 1) (j : Fin (src c).length) (m i : Fin 2) :
    unitAt c q (Pi.single (slot c j m) 1) i =
      if i = m ∧ legendreSym q (src c)[j.val] = -1 then 1 else 0 := by
  rw [unitAt_apply,dotProduct_single,mul_one,bits,unit_slot,
      jacobiSym.legendreSym.to_jacobiSym]
  rcases jacobiSym.eq_one_or_neg_one (h _ (List.getElem_mem j.isLt)) with hq|hq <;> simp [hq]

end TwistCompatibility.Elliptic.Descent
