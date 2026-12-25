module
public import Determinants
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace PrimeArcBounds

theorem absorb_small {ι : Type*} [DecidableEq ι] (w : ι → ℝ) {s : Finset ι} {L U : ℝ}
    (wide : L+L/2 < U) (gap : ∀ t ⊆ s, (∑ i ∈ t, w i) ≤ L ∨ U ≤ ∑ i ∈ t, w i)
    (r : Finset ι) (hr : r ⊆ s) (lo : (∑ i ∈ r, w i) ≤ L)
    (b : Finset ι) (hb : b ⊆ s) (small : ∀ i ∈ b, w i ≤ L/2) :
    (∑ i ∈ r ∪ b, w i) ≤ L := by
  classical
  induction b using Finset.induction_on with
  | empty => simpa using lo
  | @insert i t hi ih =>
    have hsub := Finset.insert_subset_iff.mp hb
    have ht := ih hsub.2 (fun j hj => small j (Finset.mem_insert_of_mem hj))
    have he : r ∪ insert i t = insert i (r ∪ t) := by ext; simp
    rw [he]
    by_cases h : i ∈ r ∪ t
    · rwa [Finset.insert_eq_of_mem h]
    rcases gap _ (Finset.insert_subset hsub.1 (Finset.union_subset hr hsub.2)) with a|a
    · exact a
    · rw [Finset.sum_insert h] at a
      linarith [small i (Finset.mem_insert_self _ _)]

/-- Separate the atoms above L/2. There are five of them and even
the largest can absorb the whole small remainder. -/
theorem five_large {ι : Type*} (w : ι → ℝ) (s : Finset ι)
    {L U : ℝ} (hl : 0 < L) (cap : L < 1/2) (hu : 2/3 < U)
    (wide : L+L/2 < U) (pos : ∀ i ∈ s, 0 ≤ w i)
    (atom : ∀ i ∈ s, w i ≤ L) (mass : ∑ i ∈ s, w i = 2)
    (gap : ∀ t ⊆ s, (∑ i ∈ t, w i) ≤ L ∨ U ≤ ∑ i ∈ t, w i) :
    let a := s.filter fun i => L/2 < w i
    a.card = 5 ∧ U ≤ 4/5 ∧ ∃ i ∈ a, (2-L)/4 ≤ w i := by
  classical
  let a := s.filter fun i => L/2 < w i
  let b := s \ a
  have ha : a ⊆ s := Finset.filter_subset _ _
  have hb : b ⊆ s := Finset.sdiff_subset
  have small (i) (hi : i ∈ b) : w i ≤ L/2 := by
    obtain ⟨his,hia⟩ := Finset.mem_sdiff.mp hi
    exact le_of_not_gt fun h => hia (Finset.mem_filter.mpr ⟨his,h⟩)
  have eq : (∑ i ∈ b, w i) + (∑ i ∈ a, w i) = 2 := (Finset.sum_sdiff ha).trans mass
  have hn : 0 ≤ ∑ i ∈ b, w i := Finset.sum_nonneg fun i hi => pos _ (hb hi)
  have ne : a.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have ht := absorb_small w wide gap ∅ (Finset.empty_subset s)
      (by rw [Finset.sum_empty]; exact hl.le) b hb small
    rw [he,Finset.sum_empty] at eq
    rw [Finset.empty_union] at ht
    linarith
  obtain ⟨i,hi,hmax⟩ := a.exists_max_image w ne
  have hs := absorb_small w wide gap {i} (Finset.singleton_subset_iff.mpr (ha hi))
    (by rw [Finset.sum_singleton]; exact atom _ (ha hi)) b hb small
  have fresh : i ∉ b := fun h => (Finset.mem_sdiff.mp h).2 hi
  rw [Finset.singleton_union, Finset.sum_insert fresh] at hs
  have sum := Finset.sum_le_sum (s := a) hmax
  rw [Finset.sum_const, nsmul_eq_mul] at sum
  have lower : 5 ≤ a.card := by
    by_contra! h
    have hc : (a.card : ℝ) ≤ 4 := by exact_mod_cast (show a.card ≤ 4 by omega)
    linarith [mul_le_mul_of_nonneg_right hc (pos i (ha hi)),atom i (ha hi)]
  obtain ⟨j,hj,hmin⟩ := a.exists_min_image w ne
  have pair (k) (hk : k ∈ a.erase j) : max (U-w j) (U/2) ≤ w k := by
    obtain ⟨hkj,hka⟩ := Finset.mem_erase.mp hk
    have hp := gap {k,j} (Finset.insert_subset (ha hka) (Finset.singleton_subset_iff.mpr (ha hj)))
    rw [Finset.sum_insert (by simpa using hkj : k ∉ ({j} : Finset ι)), Finset.sum_singleton] at hp
    have hw : L/2 < w k := (Finset.mem_filter.mp hka).2
    have hw' : L/2 < w j := (Finset.mem_filter.mp hj).2
    rcases hp with h|h
    · exfalso; linarith
    · exact max_le (by linarith) (by linarith [hmin k hka])
  have he := Finset.sum_le_sum pair
  rw [Finset.sum_const, nsmul_eq_mul] at he
  have hq := a.sum_erase_add w hj
  have lm := le_max_left (U-w j) (U/2)
  have rm := le_max_right (U-w j) (U/2)
  have hp : 0 ≤ max (U-w j) (U/2) := by linarith
  have card : a.card = 5 := by
    by_contra hc
    have h : (5:ℝ) ≤ (a.erase j).card := by
      rw [Finset.card_erase_of_mem hj]
      exact_mod_cast (show 5 ≤ a.card-1 by omega)
    linarith [mul_le_mul_of_nonneg_right h hp]
  rw [Finset.card_erase_of_mem hj, card] at he
  rw [card] at sum
  norm_num at he sum
  exact ⟨card,by linarith,i,hi,by linarith⟩

#print axioms absorb_small
#print axioms five_large
end PrimeArcBounds
