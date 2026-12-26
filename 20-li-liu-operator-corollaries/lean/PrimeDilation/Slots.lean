module
public import PrimeDilation.Grid
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace PrimeDilation

/-- After setting one atom y aside, the other atoms have been joined
until no two groups can be joined without crossing the gap. -/
theorem small_slot {ι : Type*} (w : ι → ℝ) (s : Finset ι)
    {y L U : ℝ} (hy : y ≤ 1/4) (low : L < 1/2) (high : 11/16 < U)
    (mass : (∑ j ∈ s, w j) + y = 2)
    (cap : ∀ j ∈ s, w j ≤ L)
    (pairs : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → U ≤ w j + w k)
    (test : ∀ j ∈ s, y + w j ≤ L ∨ U ≤ y + w j) : y+L < U := by
  classical
  by_contra! h
  have n : 4 ≤ s.card := by
    by_contra! hn
    have hsum := Finset.sum_le_sum cap
    rw [Finset.sum_const,nsmul_eq_mul] at hsum
    have hc : (s.card : ℝ) ≤ 3 := by exact_mod_cast (show s.card ≤ 3 by omega)
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ L by linarith)]
  have ne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image w ne
  have small : y+w j ≤ L := by
    rcases test j hj with a|a
    · exact a
    have aux := Finset.sum_le_sum hmin
    rw [Finset.sum_const,nsmul_eq_mul] at aux
    have hc : (4:ℝ) ≤ s.card := by exact_mod_cast n
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ w j by linarith)]
  have other (k) (hk : k ∈ s.erase j) : U-y ≤ w k := by
    obtain ⟨hn,hs⟩ := Finset.mem_erase.mp hk
    rcases test k hs with hx|hx
    · linarith [pairs k hs j hj hn]
    · linarith
  have eq := s.sum_erase_add w hj
  have many : 4 ≤ (s.erase j).card := by
    by_contra! ht
    have aux := Finset.sum_le_sum (s := s.erase j)
      (fun i hi => cap i (Finset.mem_of_mem_erase hi))
    rw [Finset.sum_const,nsmul_eq_mul] at aux
    have hc : ((s.erase j).card : ℝ) ≤ 3 := by
      exact_mod_cast (show (s.erase j).card ≤ 3 by omega)
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ L by linarith)]
  have aux := Finset.sum_le_sum other
  rw [Finset.sum_const,nsmul_eq_mul] at aux
  have hc : (4:ℝ) ≤ (s.erase j).card := by exact_mod_cast many
  have hjp : 0 ≤ w j := by
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (s.erase j).card by omega)
    obtain ⟨hn,hs⟩ := Finset.mem_erase.mp hk
    linarith [pairs k hs j hj hn,cap k hs]
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ U-y by linarith)]

/-- A refinement allowing the gap to start arbitrarily close to one half. -/
theorem absorb {ι : Type*} [DecidableEq ι] (w : ι → ℝ) {s : Finset ι} {L U : ℝ}
    (gap : ∀ t ⊆ s, (∑ i ∈ t, w i) ≤ L ∨ U ≤ ∑ i ∈ t, w i)
    (r : Finset ι) (hr : r ⊆ s) (base : (∑ i ∈ r, w i) ≤ L)
    (b : Finset ι) (hb : b ⊆ s) (small : ∀ i ∈ b, L+w i < U) :
    (∑ i ∈ r ∪ b, w i) ≤ L := by
  induction b using Finset.induction_on with
  | empty => simpa using base
  | @insert i t hi ih =>
    obtain ⟨hs,ht⟩ := Finset.insert_subset_iff.mp hb
    have hh := ih ht (fun j hj => small j (Finset.mem_insert_of_mem hj))
    rw [show r ∪ insert i t = insert i (r ∪ t) by ext; simp]
    by_cases he : i ∈ r ∪ t
    · rwa [Finset.insert_eq_of_mem he]
    rcases gap _ (Finset.insert_subset hs (Finset.union_subset hr ht)) with ok|bad
    · exact ok
    rw [Finset.sum_insert he] at bad
    linarith [small i (Finset.mem_insert_self _ _)]

theorem cardinality {n L U small M m : ℝ} 
    (integral : n ≤ 4 ∨ n = 5 ∨ 6 ≤ n) (cost : n*M+small ≥ 2)
    (price : M+small ≤ L) (maxpos : 0 ≤ M) (rem : 0 ≤ small)
    (cap : L < 1/2) (floorU : 2/3 < U)
    (packing : n=1 ∨ n*U ≤ 4) (least : 4*(U-m)+m ≤ 2 ∨ n ≠ 5) :
    n = 5 ∧ U ≤ 4/5 ∧ (4*U-2)/3 ≤ m ∧ (2-L)/4 ≤ M := by
  have lo : 4 < n := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h maxpos]
  have hi := packing.resolve_left (by linarith)
  have ne : n = 5 := by
    rcases integral with h|h|h
    · linarith
    · exact h
    · linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ U by linarith)]
  subst n
  have := least.resolve_right (by simp)
  exact ⟨rfl,by linarith,by linarith,by linarith⟩

/-- Use the second and third smallest slots. -/
theorem middle_slots {m a b c d x : ℝ} (ord : m ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d)
    (sum : m+a+b+c+d ≤ 2) (pair : 1-x ≤ m+a) :
    0 ≤ x-1/5 ∧ 2/5-(x-1/5)/2 ≤ a ∧ a ≤ b ∧ b ≤ 2/5+(x-1/5)/3 ∧
    1-x ≤ a+b := by
  obtain ⟨_,_,_,_⟩ := ord
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms small_slot
#print axioms absorb
#print axioms cardinality
#print axioms middle_slots
end PrimeDilation
