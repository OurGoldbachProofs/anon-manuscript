import Mathlib
import DiagonalRamseyBookDescent.DrbInduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

variable {g : SmallColor} {n m e k l : ℕ} {X : Finset ℕ} {p δ K : ℝ}

def redCount (g : SmallColor) (S : Finset ℕ) : ℝ :=
  ∑ i ∈ S, ((smallNbr g true S i).card : ℝ)

theorem sumRowOne (n : ℕ) (g : SmallColor) (X : Finset ℕ) (p : ℝ) :
    ∑ i ∈ X, row n (centered (edgeOf g true) p) X 1 i =
      redCount g X - p * (X.card:ℝ)^2 := by
  have e : ∀ i, row n (centered (edgeOf g true) p) X 1 i =
      (smallNbr g true X i).card - (X.card:ℝ)*p := by
    intro i
    simp only [row,centered,Pi.one_apply,one_pow,one_mul,Finset.sum_sub_distrib,Finset.sum_boole,
      Finset.sum_const,nsmul_eq_mul,nbrEq]
  simp only [e,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,redCount]
  ring

theorem sumEnergyLower (n : ℕ) (X : Finset ℕ) (f : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (he : (X.card:ℝ)*u ≤ ∑ i ∈ X, f i) :
    (X.card:ℝ)*u^(n+1) ≤ energy n X f := by
  have t := tangentEnergy n X (fun _ => u) f zero_le_one
  simp only [one_pow,mul_one,energy,pairing,max_eq_left hu,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at t
  have a := mul_le_mul_of_nonneg_left he (show 0 ≤ ((n:ℝ)+1)*u^n by positivity)
  unfold energy
  rw [pow_succ u] at t ⊢
  linarith only [t,a]

theorem densityBudget (deg : m+1 = (n+1)*(e+1)) (hbudget : budget n m e g p X X K) (hd : 0 < δ) (hp : 0 < X.card)
    (he : (p+δ)*(X.card:ℝ)^2 ≤ redCount g X) :
    δ^(m+1)*(X.card:ℝ)^(e+2) ≤ K := by
  have h := hbudget 1 zero_le_one
  simp only [mass,Pi.one_apply,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,score] at h
  have u := sumEnergyLower m X (row n (centered (edgeOf g true) p) X 1)
    (show 0 ≤ δ*(X.card:ℝ) by positivity) (by rw [sumRowOne]; linarith only [he])
  have a := u.trans h
  have id1 : m+1 = n*(e+1)+(e+1) := by nlinarith
  rw [mul_pow, show (X.card:ℝ)^(m+1) = (X.card:ℝ)^(n*(e+1))*(X.card:ℝ)^(e+1) by
    rw [← pow_add,id1]] at a
  apply le_of_mul_le_mul_left _ (show 0 < (X.card:ℝ)^(n*(e+1)) by positivity)
  rw [pow_succ (X.card:ℝ) (e+1)]
  linarith only [a]

theorem redBlueCount (g : SmallColor) (X : Finset ℕ) :
    redCount g X + redCount (swapped g) X + X.card = (X.card:ℝ)^2 := by
  have h : ∀ i ∈ X, ((smallNbr g true X i).card:ℝ) +
      (smallNbr (swapped g) true X i).card + 1 = X.card := by
    intro i hi
    rw [show smallNbr (swapped g) true X i = smallNbr g false X i by
      simp [smallNbr,swapped]]
    exact_mod_cast smallNbrSum g hi
  have e := Finset.sum_congr rfl h
  simpa [Finset.sum_add_distrib,redCount,sq] using e

theorem denseAlternative (g : SmallColor) (hsize : 1 ≤ (1-2*(p+δ))*X.card) :
    (p+δ)*(X.card:ℝ)^2 ≤ redCount g X ∨
    (p+δ)*(X.card:ℝ)^2 ≤ redCount (swapped g) X := by
  have e := mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α := ℝ) X.card)
  have t := redBlueCount g X
  by_contra! h
  linarith only [t,e,h.1,h.2]

theorem lowBlueDense {y : ℝ} (hy : 0 < y) (hsize : y ≤ ((1-p-δ)*y-1)*X.card)
    (hb : ∀ i ∈ X, ((smallNbr g false X i).card:ℝ)*y ≤ X.card) :
    (p+δ)*(X.card:ℝ)^2 ≤ redCount g X := by
  have h : ∀ i ∈ X, (p+δ)*X.card ≤ ((smallNbr g true X i).card:ℝ) := by
    intro i hi
    have cnt : ((smallNbr g true X i).card:ℝ) + (smallNbr g false X i).card + 1 = X.card :=
      by exact_mod_cast smallNbrSum g hi
    apply le_of_mul_le_mul_right _ hy
    linarith only [hb i hi,hsize,congrArg (fun a : ℝ => a*y) cnt]
  have e := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul] at e
  unfold redCount
  linarith only [e]

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.sumRowOne
#print axioms DiagonalRamseyBookDescent.sumEnergyLower
#print axioms DiagonalRamseyBookDescent.densityBudget
#print axioms DiagonalRamseyBookDescent.redBlueCount
#print axioms DiagonalRamseyBookDescent.denseAlternative
#print axioms DiagonalRamseyBookDescent.lowBlueDense
