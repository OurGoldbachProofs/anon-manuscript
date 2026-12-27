import SerreUniformitySiegelAndNonSplitCartan.SusIndexProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
open scoped MatrixGroups

def lowerChart {R : Type} [CommRing R] : (R × R) ⊕ R → SL(2, R)
  | .inl (a,b) => ⟨!![1+a*b,a;b,1], by simp [det_fin_two]⟩
  | .inr c => ⟨!![c,-1;1,0], by simp [det_fin_two]⟩

theorem lowerChartInjective {R : Type} [CommRing R] [Nontrivial R] :
    Function.Injective (@lowerChart R _) := by
  rintro (⟨a,b⟩|c) (⟨d,e⟩|f) h
  · have j := congrArg (fun x : SL(2, R) => x.val 0 1) h
    have k := congrArg (fun x : SL(2, R) => x.val 1 0) h
    simp [lowerChart] at j k
    rw [j,k]
  · have j := congrArg (fun x : SL(2, R) => x.val 1 1) h
    simp [lowerChart] at j
  · have j := congrArg (fun x : SL(2, R) => x.val 1 1) h
    simp [lowerChart] at j
  · have j := congrArg (fun x : SL(2, R) => x.val 0 0) h
    simp [lowerChart] at j
    rw [j]

theorem chartBounds (n : ℕ) (hn : 2 ≤ n) :
    n^2+n ≤ Nat.card SL(2, ZMod n) ∧ Nat.card SL(2, ZMod n) ≤ n^4 := by
  let : NeZero n := ⟨by omega⟩
  let : Fact (1 < n) := ⟨hn⟩
  constructor
  · have h := Nat.card_le_card_of_injective _ (lowerChartInjective (R := ZMod n))
    simpa only [Nat.card_sum, Nat.card_prod, Nat.card_zmod, sq] using h
  · have h := Nat.card_le_card_of_injective
      (fun a : SL(2, ZMod n) => (a.val : Fin 2 → Fin 2 → ZMod n)) Subtype.val_injective
    change Nat.card SL(2, ZMod n) ≤ Nat.card (Fin 2 → Fin 2 → ZMod n) at h
    simpa only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul] using h

theorem factorialLast (n k : ℕ) : n ^ k ≤ (n+k).factorial := by
  induction k with
  | zero => rw [pow_zero, add_zero]; exact Nat.factorial_pos n
  | succ k ih =>
    rw [pow_succ', ← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem doubleDepthFactorial (p : Nat.Primes) (e : ℕ) (he : 0 < e) :
    slSize p (2*e) ≤ (slSize p e).factorial := by
  have hn : 2 ≤ p.val ^ e := p.property.two_le.trans (Nat.le_self_pow he.ne' _)
  unfold slSize
  rw [mul_comm 2 e, pow_mul]
  have h := (chartBounds ((p.val ^ e)^2) (by nlinarith)).2
  refine h.trans (?_ : _ ≤ _)
  rw [← pow_mul]
  change (p.val ^ e)^8 ≤ _
  refine le_trans ?_ (Nat.factorial_le (chartBounds _ hn).1)
  generalize p.val ^ e = n at *
  by_cases h2 : n = 2
  · subst n
    decide
  · exact (factorialLast n 8).trans (Nat.factorial_le (by nlinarith [show 3 ≤ n by omega]))

end SerreUniformitySiegelAndNonSplitCartan
