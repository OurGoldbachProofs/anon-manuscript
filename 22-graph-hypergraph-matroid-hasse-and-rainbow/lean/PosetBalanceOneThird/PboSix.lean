import PosetBalanceOneThird.PboGap
import PosetBalanceOneThird.PboMean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird


noncomputable section

def filtered {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (l : List α) : Finset (List α) :=
  (l.permutations'.filter fun u => decide (u.Pairwise (fun a b => a ≠ b ∧ ¬ b < a))).toFinset

theorem filter_first {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (l : List α) : direct l = filtered l := by
  ext u
  simp [direct,filtered]

/-- An induced order on a six-point subset of the product of two chains. -/
def six : List (ℕ × ℕ) := [(3,0),(0,2),(1,1),(5,3),(2,4),(4,5)]

/- This particular incomparable pair at mean distance one has balance 3/11.
A different pair in the same poset is exactly balanced. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sharp_pair :
    let s := six.toFinset
    let x := (2,4)
    let y := (5,3)
    x ∈ s ∧ y ∈ s ∧ ¬ x ≤ y ∧ ¬ y ≤ x ∧ ways s = 22 ∧
    totalRank s x + ways s = totalRank s y ∧
    11 * minority s x y = 3 * ways s ∧
    2 * minority s (0,2) (1,1) = ways s ∧
    gapCount s x y 1 = 6 ∧ gapCount s x y 2 = 8 ∧ gapCount s x y 3 = 2 ∧
    gapCount s y x 1 = 6 := by
  let _ : DecidableLE (ℕ × ℕ) := fun a b => inferInstanceAs (Decidable (a.1 ≤ b.1 ∧ a.2 ≤ b.2))
  let _ : DecidableLT (ℕ × ℕ) := fun a b =>
    decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm
  dsimp only [ways,totalRank,minority,votes,gapCount]
  rw [direct_correct six (by decide),filter_first]
  decide +kernel +revert

theorem six_exact : exactBalance six.toFinset 2 := by
  obtain ⟨_,_,_,_,_,_,_,h,_⟩ := sharp_pair
  refine ⟨orders_pos _,⟨(0,2),by decide,(1,1),by decide,by decide,h.ge⟩,?_⟩
  intro x hx y _
  by_cases ne : x = y
  · subst y
    simp [minority,votes_self]
  have ht := vote_total hx ne
  unfold minority
  omega

end
end PosetBalanceOneThird
