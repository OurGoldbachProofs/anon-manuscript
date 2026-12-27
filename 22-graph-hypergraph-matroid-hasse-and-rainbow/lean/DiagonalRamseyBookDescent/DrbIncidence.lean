import Mathlib
import DiagonalRamseyBookDescent.DrbRetain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

def incidence (g : SmallColor) (X Y : Finset ℕ) : ℝ :=
  ∑ i ∈ X, ((smallNbr g true Y i).card:ℝ)

theorem incidenceFlip {g : SmallColor} (hg : smallSym g) (X Y : Finset ℕ) :
    incidence g X Y = incidence g Y X := by
  unfold incidence
  simp_rw [← nbrEq, ← Finset.sum_boole (R := ℝ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  by_cases h : edgeOf g true j i
  · have h' : edgeOf g true i j := ⟨Ne.symm h.1,(hg i j).trans h.2⟩
    simp [h,h']
  · have h' : ¬edgeOf g true i j := fun hi => h ⟨Ne.symm hi.1,(hg j i).trans hi.2⟩
    simp [h,h']

theorem incidenceSplit (g : SmallColor) (X Y R : Finset ℕ) (hr : R ⊆ X) :
    incidence g X Y = incidence g R Y + incidence g (X \ R) Y :=
  (add_comm _ _).trans (Finset.sum_sdiff hr) |>.symm

theorem pairedJensen (g : SmallColor) (X Y : Finset ℕ) :
    incidence g X Y ^ 2 ≤ (X.card:ℝ) * ∑ i ∈ X, ((smallNbr g true Y i).card:ℝ)^2 := by
  simpa [incidence] using Finset.sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℝ))
    (fun i => ((smallNbr g true Y i).card:ℝ))

theorem incidenceMono (g : SmallColor) (X : Finset ℕ) {R Y : Finset ℕ} (hr : R ⊆ Y) :
    incidence g X R ≤ incidence g X Y := by
  apply Finset.sum_le_sum
  intro i _
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.erase_subset_erase _ hr)

theorem majorDegree {g : SmallColor} (hg : smallSym g) {X : Finset ℕ} {i : ℕ}
    (hm : ∀ j ∈ X, (smallNbr g true X j).card ≤ (smallNbr g true X i).card) :
    let R := smallNbr g true X i
    incidence g X X ≤ incidence g R R + 2*((X.card:ℝ)-R.card)*R.card := by
  intro R
  have hr : R ⊆ X := smallNbrSub ..
  have a : incidence g (X \ R) X ≤ ((X.card:ℝ)-R.card)*R.card := by
    have b : ∀ j ∈ X \ R, ((smallNbr g true X j).card:ℝ) ≤ R.card :=
      fun j hj => Nat.cast_le.mpr (hm j (Finset.mem_sdiff.mp hj).1)
    have t := Finset.sum_le_sum b
    rw [Finset.sum_const,nsmul_eq_mul, Finset.card_sdiff_of_subset hr,
      Nat.cast_sub (Finset.card_le_card hr)] at t
    exact t
  have b := incidenceMono g (X \ R) hr
  have c := incidenceSplit g X X R hr
  have d := incidenceSplit g X R R hr
  rw [incidenceFlip hg R X] at c
  linarith only [a,b,c,d]

theorem turanBound {g : SmallColor} (hg : smallSym g) (X : Finset ℕ) (r : ℕ)
    (h : ¬smallClique g true X (r+2)) :
    ((r:ℝ)+1)*redCount g X ≤ r*(X.card:ℝ)^2 := by
  induction r generalizing X with
  | zero =>
    have zero : redCount g X = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_contra ne
      have hc : 0 < (smallNbr g true X i).card :=
        Nat.pos_of_ne_zero (fun hz => ne (by rw [hz,Nat.cast_zero]))
      exact h (smallExtend hg hi (smallOne _ _ _ hc))
    simp [zero]
  | succ r ih =>
    rcases X.eq_empty_or_nonempty with e|ne
    · simp [e,redCount]
    obtain ⟨i,hi,hm⟩ := Finset.exists_max_image X (fun j => (smallNbr g true X j).card) ne
    let R := smallNbr g true X i
    have a := ih R (fun bad => h (smallExtend hg hi bad))
    have b : redCount g X ≤ redCount g R + 2*((X.card:ℝ)-R.card)*R.card := majorDegree hg hm
    push_cast
    have c := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ r+2 by positivity)
    have d := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ (r+1)*(r+2) by positivity)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < r+1 by positivity)
    linarith only [c,d,sq_nonneg (((r:ℝ)+1)*X.card - ((r:ℝ)+2)*R.card)]

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.incidenceFlip
#print axioms DiagonalRamseyBookDescent.incidenceSplit
#print axioms DiagonalRamseyBookDescent.pairedJensen
#print axioms DiagonalRamseyBookDescent.incidenceMono
#print axioms DiagonalRamseyBookDescent.majorDegree
#print axioms DiagonalRamseyBookDescent.turanBound
