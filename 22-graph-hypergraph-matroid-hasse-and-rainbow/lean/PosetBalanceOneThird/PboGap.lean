import PosetBalanceOneThird.PboOrdinal
import PosetBalanceOneThird.PboStanley

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace PosetBalanceOneThird

noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

/-- The gap k is directed. Equality at zero for two distinct points never occurs. -/
def gapCount (s : Finset α) (x y : α) (k : ℕ) : ℕ :=
  ((orders s).filter fun l => l.idxOf x + k = l.idxOf y).card

def jointRank (s : Finset α) (x y : α) (i k : ℕ) : ℕ :=
  ((orders s).filter fun l => l.idxOf x = i ∧ l.idxOf y = i+k).card

variable [Fintype α]

theorem rank_filter (y : α) (k : ℕ) :
    rankCount y k = ((orders Finset.univ).filter fun l => l.idxOf y = k).card := by
  rw [rankCount,← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext l
  rw [Finset.mem_coe,Finset.mem_filter,mem_orders]
  constructor
  · rintro ⟨he,u,v,rfl,rfl⟩
    have hn : y ∉ u := fun h =>
      (List.nodup_append.mp (extension_nodup he)).2.2 _ h y (by simp) rfl
    exact ⟨he,by simp [List.idxOf_append_of_notMem hn]⟩
  rintro ⟨he,rfl⟩
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ((he.1 y).mpr (Finset.mem_univ y))
  have hn : y ∉ u := fun h =>
    (List.nodup_append.mp (extension_nodup he)).2.2 _ h y (by simp) rfl
  exact ⟨he,u,v,rfl,by simp [List.idxOf_append_of_notMem hn]⟩

theorem fixed_rank [DecidableLT α] (x : α) (hx : ∀ a, a ≤ x ∨ x ≤ a)
    (l : List α) (hl : l ∈ orders Finset.univ) :
    l.idxOf x = (Finset.univ.filter fun a => a < x).card := by
  have he := mem_orders.mp hl
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ((he.1 x).mpr (Finset.mem_univ x))
  obtain ⟨hu,hr,hf⟩ := List.pairwise_append.mp he.2
  have hn : x ∉ u := fun e => (hf _ e _ (by simp)).1 rfl
  have h : (Finset.univ.filter fun a => a < x) = u.toFinset := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · intro ha
      have hm := (he.1 a).mpr (Finset.mem_univ a)
      rw [List.mem_append,List.mem_cons] at hm
      exact hm.resolve_right fun h =>
        (List.pairwise_cons.mp hr).1 _ (h.resolve_left ha.ne) |>.2 <| ha
    intro ha
    have hc := hf a ha x (by simp)
    rcases hx a with hax|hxa
    · exact lt_of_le_of_ne hax hc.1
    exact (hc.2 (lt_of_le_of_ne hxa hc.1.symm)).elim
  rw [h,List.toFinset_card_of_nodup (show u.Nodup from hu.imp fun h => h.1)]
  simp [List.idxOf_append_of_notMem hn]

theorem gap_at_cut [DecidableLT α] (x y : α) (hx : ∀ a, a ≤ x ∨ x ≤ a) (k : ℕ) :
    gapCount Finset.univ x y k =
      rankCount y ((Finset.univ.filter fun a => a < x).card + k) := by
  rw [gapCount,rank_filter]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro l hl
  rw [fixed_rank x hx l hl,eq_comm]

theorem kahn_saks_cut (x y : α) (hx : ∀ a, a ≤ x ∨ x ≤ a) (k : ℕ) :
    gapCount Finset.univ x y (k+1) * gapCount Finset.univ x y (k+3) ≤
      gapCount Finset.univ x y (k+2) ^ 2 := by
  classical
  rw [gap_at_cut x y hx, gap_at_cut x y hx, gap_at_cut x y hx]
  exact stanley y (_ + (k+1))

end

noncomputable section

/-- Permutation enumeration used only for the four-letter obstruction. -/
def direct {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (l : List α) : Finset (List α) :=
  l.permutations'.toFinset.filter fun u => u.Pairwise (fun a b => a ≠ b ∧ ¬ b < a)

theorem direct_correct {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (l : List α) (hn : l.Nodup) : orders l.toFinset = direct l := by
  ext u
  rw [mem_orders,direct,Finset.mem_filter,List.mem_toFinset,List.mem_permutations']
  constructor
  · intro h
    refine ⟨(List.perm_ext_iff_of_nodup (extension_nodup h) hn).mpr ?_,h.2⟩
    simpa using h.1
  rintro ⟨he,hu⟩
  exact ⟨fun a => by simpa using he.mem_iff (a := a),hu⟩

def twoChains : List (Finset ℕ) := [{0},{1},{0,2},{1,3}]

/- At k=2 the local min/max comparison fails by a factor of two,
although the actual gap inequality on the same order holds. -/
set_option maxHeartbeats 1800000 in
theorem shifted_comparison_fails :
    let s := twoChains.toFinset
    let h := jointRank s {0} {1,3}
    let n := gapCount s {0} {1,3}
    h 1 1 = 1 ∧ h 0 3 = 2 ∧ h 0 2 = 1 ∧ h 1 2 = 1 ∧
    h 1 1 * h 0 3 > h 0 2 * h 1 2 ∧ n 1 * n 3 ≤ n 2 ^ 2 := by
  dsimp only [jointRank,gapCount]
  rw [direct_correct twoChains (by decide)]
  decide +kernel

end
end PosetBalanceOneThird
