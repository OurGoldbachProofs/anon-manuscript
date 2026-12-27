import Mathlib
import DiagonalRamseyBookDescent.DrbIncidence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

variable {g : SmallColor} {X Y : Finset ℕ} {p : ℝ}

theorem redOverlap (hg : smallSym g) (X Y : Finset ℕ) :
    ∑ v ∈ X, incidence g X (smallNbr g true Y v) =
      ∑ j ∈ Y, ((smallNbr g true X j).card:ℝ)^2 := by
  let f (j : ℕ) := ((smallNbr g true X j).card:ℝ)
  have eq (v : ℕ) : incidence g X (smallNbr g true Y v) =
      ∑ j ∈ Y, if edgeOf g true j v then f j else 0 := by
    rw [incidenceFlip hg, ← nbrEq, incidence, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have iff : edgeOf g true v j ↔ edgeOf g true j v := by
      simp only [edgeOf, hg v j, ne_comm (a := j)]
    simp only [iff,f]
  simp_rw [eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,nbrEq,sq]

theorem redPivot (hg : smallSym g) (hy : 0 < Y.card)
    (he : p*X.card*Y.card ≤ incidence g X Y) (hp : 0 < p) (hx : 0 < X.card)
    (rows : rowFloor g X Y p) :
    ∃ v ∈ X, p*Y.card ≤ ((smallNbr g true Y v).card:ℝ) ∧
      p*X.card*(smallNbr g true Y v).card ≤ incidence g X (smallNbr g true Y v) := by
  have u := pairedJensen g Y X
  rw [incidenceFlip hg Y X, ← redOverlap hg] at u
  by_contra! fail
  have lost := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hx)
    (fun v hv => fail v hv (rows v hv))
  rw [← Finset.mul_sum] at lost
  change _ < p*X.card*incidence g X Y at lost
  have yy : (0:ℝ) < Y.card := by exact_mod_cast hy
  have b := mul_lt_mul_of_pos_left lost yy
  have i : 0 ≤ incidence g X Y := le_trans (by positivity) he
  linarith only [b,u,mul_le_mul_of_nonneg_right he i]

theorem incidenceRoot (g : SmallColor) (X P : Finset ℕ) {v : ℕ} (hv : v ∈ X) :
    incidence g X P = incidence g (smallNbr g true X v) P +
      incidence g (smallNbr g false X v) P + (smallNbr g true P v).card := by
  have a := Finset.sum_filter_add_sum_filter_not (X.erase v) (fun j => g v j = true)
    (fun j => ((smallNbr g true P j).card:ℝ))
  simp only [Bool.not_eq_true] at a
  unfold incidence
  rw [← Finset.sum_erase_add _ _ hv,← a]
  rfl

/-- A deficit on the red side forces an excess on the blue side after paying for the root. -/
theorem densityBoost (g : SmallColor) (X P : Finset ℕ) {v : ℕ} (hv : v ∈ X)
    (hp : p*X.card*P.card ≤ incidence g X P) (loss : ℝ) :
    let R := smallNbr g true X v
    let B := smallNbr g false X v
    p*R.card*P.card - loss ≤ incidence g R P ∨
      p*B.card*P.card + loss - (1-p)*P.card < incidence g B P := by
  intro R B
  have size : (R.card:ℝ) + B.card + 1 = X.card := by exact_mod_cast smallNbrSum g hv
  have cap : ((smallNbr g true P v).card:ℝ) ≤ P.card :=
    by exact_mod_cast Finset.card_le_card (smallNbrSub ..)
  rw [incidenceRoot g X P hv,← size] at hp
  by_cases a : p*R.card*P.card - loss ≤ incidence g R P
  · exact .inl a
  right
  change _ ≤ incidence g R P + incidence g B P + _ at hp
  linarith only [hp, cap, lt_of_not_ge a]

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.redOverlap
#print axioms DiagonalRamseyBookDescent.redPivot
#print axioms DiagonalRamseyBookDescent.incidenceRoot
#print axioms DiagonalRamseyBookDescent.densityBoost
