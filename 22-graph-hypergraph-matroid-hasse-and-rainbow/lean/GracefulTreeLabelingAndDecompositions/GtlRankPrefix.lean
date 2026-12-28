import GracefulTreeLabelingAndDecompositions.GtlRanks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {q l : ℕ} {a : ℕ → ℕ}

def prependRanks (l : ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  if i < l then (l-1-i)/2 else a (i-l) + (l+(i-l)%2)/2

theorem prepend_bound (h : RankedPath q a) {i : ℕ} (b : i < l+q) :
    2*prependRanks l a i + i%2 < l+q := by
  unfold prependRanks
  split
  · omega
  · have := h.bound (i-l) (by omega)
    omega

theorem prepend_inj (h : RankedPath q a) {i j : ℕ} (b : i < l+q) (c : j < l+q)
    (s : i%2 = j%2) (e : prependRanks l a i = prependRanks l a j) : i = j := by
  unfold prependRanks at e
  split_ifs at e
  · omega
  · omega
  · omega
  · have := h.inj (i-l) (j-l) (by omega) (by omega) (by omega) (by omega)
    omega

theorem prepend_cover (h : RankedPath q a) (p : 0 < l) (r : a 0 = (l-1)/2)
    {d : ℕ} (e : d+1 < l+q) :
    ∃ i, i+1 < l+q ∧ prependRanks l a i + prependRanks l a (i+1) = d := by
  by_cases b : d+1 < l
  · refine ⟨l-2-d,by omega,?_⟩
    unfold prependRanks
    split_ifs <;> omega
  by_cases c : d+1 = l
  · refine ⟨d,e,?_⟩
    unfold prependRanks
    have t : d+1-l = 0 := by omega
    rw [t,r]
    split_ifs <;> omega
  obtain ⟨i,t,w⟩ := h.cover (d-l) (by omega)
  refine ⟨l+i,by omega,?_⟩
  simp only [prependRanks,ite_eq_right (show ¬l+i < l by omega),
    ite_eq_right (show ¬l+i+1 < l by omega),show l+i-l = i by omega,
    show l+i+1-l = i+1 by omega]
  omega

theorem ranks_prepend (h : RankedPath q a) (p : 0 < l) (r : a 0 = (l-1)/2) :
    RankedPath (l+q) (prependRanks l a) :=
  ⟨fun _ => prepend_bound h,fun _ _ => prepend_inj h,fun _ => prepend_cover h p r⟩

end GracefulTreeLabelingAndDecompositions
