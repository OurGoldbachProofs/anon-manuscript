import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SubsetWindow

/-- Remove a maximum admissible subsum. Its complement has no very small
term, since adding any one of its terms crosses the entire gap. -/
theorem choose_large {ι : Type} [DecidableEq ι] (s : Finset ι) (w : ι → ℝ)
    {x e : ℝ} (hx : 0 ≤ x) (big : x < ∑ i ∈ s, w i)
    (pos : ∀ i ∈ s, 0 < w i) (small : ∀ i ∈ s, w i ≤ x)
    (gap : ∀ t ⊆ s, (∑ i ∈ t, w i) ≤ x ∨ e ≤ ∑ i ∈ t, w i) :
    ∃ t ⊆ s, e ≤ 2 * (∑ i ∈ t, w i) ∧ (∑ i ∈ t, w i) ≤ x := by
  let F := s.powerset.filter (fun t => (∑ i ∈ t, w i) ≤ x)
  have hF : F.Nonempty := ⟨∅, by simp [F, hx]⟩
  obtain ⟨t, ht, hm⟩ := Finset.exists_max_image F (fun u => ∑ i ∈ u, w i) hF
  have hh := Finset.mem_filter.mp ht
  have st := Finset.mem_powerset.mp hh.1
  have ne : ¬ s ⊆ t := by
    intro hs
    have eq := Finset.Subset.antisymm hs st
    exact big.not_ge (eq.symm ▸ hh.2)
  obtain ⟨i, hi, hnot⟩ := Finset.not_subset.mp ne
  have hsub : insert i t ⊆ s := Finset.insert_subset hi st
  have hpos := pos i hi
  · have hsingle : {i} ∈ F := by simp [F, hi, small i hi]
    have cmp := hm {i} hsingle
    simp only [Finset.sum_singleton] at cmp
    refine ⟨t, st, ?_, hh.2⟩
    rcases gap (insert i t) hsub with le|ge
    · have ins : insert i t ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, le⟩
      have cmp' := hm _ ins
      rw [Finset.sum_insert hnot] at cmp'
      linarith
    · rw [Finset.sum_insert hnot] at ge
      linarith


theorem gap_cost {ι : Type} [DecidableEq ι] (w : ι → ℝ)
    {x e : ℝ} (hx : 0 ≤ x) (k : ℕ) (s : Finset ι)
    (big : (k+1 : ℝ)*x < ∑ i ∈ s, w i)
    (pos : ∀ i ∈ s, 0 < w i) (small : ∀ i ∈ s, w i ≤ x)
    (gap : ∀ t ⊆ s, (∑ i ∈ t, w i) ≤ x ∨ e ≤ ∑ i ∈ t, w i) :
    (k+2 : ℝ)*e ≤ 2 * ∑ i ∈ s, w i := by
  induction k generalizing s with
  | zero =>
    norm_num at big ⊢
    rcases gap s (Finset.Subset.refl _) with h|h <;> linarith
  | succ k ih =>
    push_cast at big ⊢
    have hx' : x < ∑ i ∈ s, w i := by
      nlinarith only [big, hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hx]
    obtain ⟨t, ht, he, hu⟩ := choose_large s w hx hx' pos small gap
    have split := Finset.sum_sdiff ht (f := w)
    have hs : s \ t ⊆ s := Finset.sdiff_subset
    have rem := ih (s \ t) (by linarith) (fun i hi => pos i (hs hi))
      (fun i hi => small i (hs hi)) (fun u hu => gap u (hu.trans hs))
    linarith

theorem window {ι : Type} [DecidableEq ι] (s : Finset ι) (w : ι → ℝ)
    {x e : ℝ} (hx : 0 ≤ x) (k : ℕ) (tot : ∑ i ∈ s, w i = 1)
    (left : (k+1 : ℝ)*x < 1) (right : 2 < (k+2 : ℝ)*e)
    (pos : ∀ i ∈ s, 0 < w i) (small : ∀ i ∈ s, w i < e) :
    ∃ t ⊆ s, x < (∑ i ∈ t, w i) ∧ (∑ i ∈ t, w i) < e := by
  by_contra! h
  have gap : ∀ t ⊆ s, (∑ i ∈ t, w i) ≤ x ∨ e ≤ ∑ i ∈ t, w i := by
    intro t ht
    exact or_iff_not_imp_left.mpr fun hn => h t ht (not_le.mp hn)
  have h' : ∀ i ∈ s, w i ≤ x := by
    intro i hi
    have hh := gap {i} (Finset.singleton_subset_iff.mpr hi)
    rw [Finset.sum_singleton] at hh
    exact hh.resolve_right (small i hi).not_ge
  have bound := gap_cost w hx k s (by rw [tot]; exact left) pos h' gap
  linarith

end SubsetWindow

#print axioms SubsetWindow.choose_large
#print axioms SubsetWindow.gap_cost
#print axioms SubsetWindow.window
