import Mathlib
import DiagonalRamseyBookDescent.DrbBoost
import DiagonalRamseyBookDescent.DrbObstructions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

variable {g : SmallColor} {X Y : Finset ℕ} {p : ℝ} {a b k l t : ℕ}

/-- The same identity works with arbitrary real row weights. -/
theorem blueAverage (hg : smallSym g) (X : Finset ℕ) (w : ℕ → ℝ) :
    ∑ i ∈ X, ∑ j ∈ smallNbr g false X i, w j =
      ∑ j ∈ X, ((smallNbr g false X j).card:ℝ) * w j := by
  simp_rw [← nbrEq, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have r (i : ℕ) : edgeOf g false i j ↔ edgeOf g false j i := by
    simp only [edgeOf,hg i j,ne_comm (a := i)]
  simp_rw [r]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem chooseBlueRegular (hg : smallSym g) (hx : 0 < X.card)
    (deg : ∀ i ∈ X, (smallNbr g false X i).card = a)
    (h : p*X.card*Y.card ≤ incidence g X Y) :
    ∃ i ∈ X, p*a*Y.card ≤ incidence g (smallNbr g false X i) Y := by
  have total : ∑ i ∈ X, incidence g (smallNbr g false X i) Y =
      (a:ℝ)*incidence g X Y := by
    unfold incidence
    rw [blueAverage hg,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [deg j hj]
  by_contra! bad
  have u := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hx) bad
  rw [total,Finset.sum_const,nsmul_eq_mul] at u
  linarith only [u,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) a)]

theorem alternateBlue (hg : smallSym g)
    (hx : 0 < X.card) (hy : 0 < Y.card)
    (dx : ∀ i ∈ X, (smallNbr g false X i).card = a)
    (dy : ∀ j ∈ Y, (smallNbr g false Y j).card = b)
    (h : p*X.card*Y.card ≤ incidence g X Y)
    (bad : avoiding g X Y k (l+1) (t+1)) :
    ∃ i ∈ X, ∃ j ∈ Y,
      let R := smallNbr g false X i
      let S := smallNbr g false Y j
      R.card = a ∧ S.card = b ∧ p*a*b ≤ incidence g R S ∧ avoiding g R S k l t := by
  obtain ⟨i,hi,ri⟩ := chooseBlueRegular hg hx dx h
  let R := smallNbr g false X i
  have y : p*Y.card*R.card ≤ incidence g Y R := by
    rw [incidenceFlip hg, show R.card = a from dx i hi]
    linarith only [ri]
  obtain ⟨j,hj,rj⟩ := chooseBlueRegular hg hy dy y
  refine ⟨i,hi,j,hj,dx i hi,dy j hj,?_,?_⟩
  · rw [incidenceFlip hg,show R.card = a from dx i hi] at rj
    linarith only [rj]
  · have first := avoidBlue hg hi bad
    exact ⟨fun r => first.1 (smallIncl
      (Finset.union_subset_union (Finset.Subset.refl R) (smallNbrSub ..)) r),
      fun s => first.2.1 (smallExtend hg hj s),first.2.2⟩

/-- A blue four-cycle. Each neighborhood contains one point of each block. -/
def cyclePair (i j : Fin 4) : Bool := !(i.val % 2 == j.val % 2)

theorem alternateTight :
    (∀ i j : Fin 4, cyclePair i j = cyclePair j i) ∧
    (∀ i : Fin 4, cyclePair i i = false ∧
      (cyclePair i 0).toNat + (cyclePair i 1).toNat +
      (cyclePair i 2).toNat + (cyclePair i 3).toNat = 2) ∧
    (∀ i j : Fin 4,
      ((cyclePair i 0 && blockEdge 0 j).toNat + (cyclePair i 1 && blockEdge 1 j).toNat) +
      ((cyclePair i 2 && blockEdge 2 j).toNat + (cyclePair i 3 && blockEdge 3 j).toNat) = 1) :=
  by decide +kernel

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.blueAverage
#print axioms DiagonalRamseyBookDescent.chooseBlueRegular
#print axioms DiagonalRamseyBookDescent.alternateBlue
#print axioms DiagonalRamseyBookDescent.alternateTight
