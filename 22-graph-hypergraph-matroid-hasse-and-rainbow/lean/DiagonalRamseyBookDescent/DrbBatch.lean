import Mathlib
import DiagonalRamseyBookDescent.DrbObstructions
import DiagonalRamseyBookDescent.DrbRetain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

theorem discreteSupport (a d j : ℕ) :
    a.choose (j+1) + d * a.choose j ≤ d.choose (j+1) + a * a.choose j := by
  rcases le_total a d with h | h
  · induction d, h using Nat.le_induction with
    | base => exact le_rfl
    | succ x _ ih =>
      rw [Nat.choose_succ_succ', Nat.succ_mul]
      have u := Nat.choose_le_choose j (show a ≤ x by assumption)
      omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have u : (d+m).choose j ≤ (d+m+1).choose j := Nat.choose_le_succ (d+m) j
      have v := Nat.mul_le_mul_left m u
      have e : (d+m).choose (j+1) ≤ d.choose (j+1) + m*(d+m).choose j := by
        rw [Nat.add_mul] at ih
        omega
      rw [← Nat.add_assoc, Nat.choose_succ_succ', Nat.add_mul (d+m), Nat.add_mul d, one_mul]
      omega

theorem chooseJensen (X : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ)
    (h : X.card * a ≤ ∑ i ∈ X, f i) :
    X.card * a.choose b ≤ ∑ i ∈ X, (f i).choose b := by
  cases b with
  | zero => simp
  | succ j =>
    have s := Finset.sum_le_sum (s := X) (fun i _ => discreteSupport a (f i) j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      smul_eq_mul,smul_eq_mul,← Finset.sum_mul,← mul_assoc] at s
    have u := Nat.mul_le_mul_right (a.choose j) h
    omega

def batchNeighbors (g : SmallColor) (U X S : Finset ℕ) : Finset ℕ :=
  X.filter fun i => S ⊆ smallNbr g false U i

theorem batchCount (g : SmallColor) (U X : Finset ℕ) (b : ℕ) :
    ∑ S ∈ U.powersetCard b, (batchNeighbors g U X S).card =
      ∑ i ∈ X, (smallNbr g false U i).card.choose b := by
  unfold batchNeighbors
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter, ← Finset.card_powersetCard]
  congr 1
  ext S
  simp only [Finset.mem_filter,Finset.mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans (smallNbrSub ..),h.2⟩,h.1⟩⟩

theorem bigBlueStep {g : SmallColor} {U X Y : Finset ℕ} {a b k l t : ℕ} {p : ℝ}
    (hg : smallSym g) (hu : U ⊆ X) (hb : b ≤ U.card)
    (cl : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → g i j = false)
    (degree : X.card * a ≤ ∑ i ∈ X, (smallNbr g false U i).card)
    (row : rowFloor g X Y p) (bad : avoiding g X Y k l (b+t)) :
    ∃ S ⊆ U, S.card = b ∧ ∃ T ⊆ X, Disjoint S T ∧
      X.card * a.choose b ≤ U.card.choose b * T.card ∧
      (∀ i ∈ S, ∀ j ∈ T, g i j = false) ∧ rowFloor g T Y p ∧ avoiding g T Y k l t := by
  have ne : (U.powersetCard b).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_powersetCard]; exact Nat.choose_pos hb)
  obtain ⟨S,hs,maxS⟩ := Finset.exists_max_image (U.powersetCard b)
    (fun S => (batchNeighbors g U X S).card) ne
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hs
  let T := batchNeighbors g U X S
  have tt : T ⊆ X := Finset.filter_subset ..
  have both (i) (hi : i ∈ S) (j) (hj : j ∈ T) : i ≠ j ∧ g i j = false := by
    have h1 := (Finset.mem_filter.mp hj).2 hi
    exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1,
      (hg i j).trans (Finset.mem_filter.mp h1).2⟩
  have ds : Disjoint S T := Finset.disjoint_left.mpr fun i hi hj => (both i hi i hj).1 rfl
  have cross : ∀ i ∈ S, ∀ j ∈ T, g i j = false := fun i hi j hj => (both i hi j hj).2
  refine ⟨S,sub,card,T,tt,ds,?_,cross,retainedRestrict row tt,
    fun c => bad.1 (smallIncl (Finset.union_subset_union tt (Finset.Subset.refl Y)) c),
    bad.2.1,?_⟩
  · have low := chooseJensen X _ a b degree
    rw [← batchCount] at low
    have up := Finset.sum_le_sum maxS
    rw [Finset.sum_const,smul_eq_mul,Finset.card_powersetCard] at up
    exact low.trans up
  · rintro ⟨V,v,cv,clv⟩
    apply bad.2.2
    rw [Nat.add_assoc]
    exact manyBluePivots hg (sub.trans hu) (v.trans tt) card cv (Disjoint.mono_right v ds)
      (fun i hi j hj => cl i (sub hi) j (sub hj)) clv (fun i hi j hj => cross i hi j (v hj))

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.discreteSupport
#print axioms DiagonalRamseyBookDescent.chooseJensen
#print axioms DiagonalRamseyBookDescent.batchCount
#print axioms DiagonalRamseyBookDescent.bigBlueStep
