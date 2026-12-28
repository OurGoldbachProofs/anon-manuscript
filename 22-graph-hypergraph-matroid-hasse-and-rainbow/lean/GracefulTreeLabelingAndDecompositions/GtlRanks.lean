import GracefulTreeLabelingAndDecompositions.GtlLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

-- Alternating vertex classes use independent ranks starting at zero.
structure RankedPath (q : ℕ) (a : ℕ → ℕ) : Prop where
  bound : ∀ i, i < q → 2*a i+i%2 < q
  inj : ∀ i j, i < q → j < q → i%2 = j%2 → a i = a j → i = j
  cover : ∀ d, d+1 < q → ∃ i, i+1 < q ∧ a i+a (i+1) = d

def Endpoint (q r : ℕ) : Prop := ∃ a, RankedPath q a ∧ a 0 = r

theorem ranks_forward (q : ℕ) : RankedPath q (fun i => i/2) where
  bound := by intro i h; omega
  inj := by intro i j _ _ a b; omega
  cover := by intro d h; exact ⟨d,h,by omega⟩

def reverseRanks (q : ℕ) (a : ℕ → ℕ) (i : ℕ) := (q-1-i%2)/2 - a i

theorem ranks_reverse {q : ℕ} {a : ℕ → ℕ} (h : RankedPath q a) :
    RankedPath q (reverseRanks q a) where
  bound := by
    intro i p
    have := h.bound i p
    unfold reverseRanks
    omega
  inj := by
    intro i j p t e r
    have := h.bound i p
    have := h.bound j t
    unfold reverseRanks at r
    exact h.inj i j p t e (by omega)
  cover := by
    intro d p
    obtain ⟨i,t,e⟩ := h.cover (q-2-d) (by omega)
    have := h.bound i (by omega)
    have := h.bound (i+1) t
    exact ⟨i,t,by unfold reverseRanks; omega⟩

theorem endpoint_reverse {q r : ℕ} (h : Endpoint q ((q-1)/2-r)) (b : 2*r < q) :
    Endpoint q r := by
  obtain ⟨a,s,t⟩ := h
  exact ⟨_,ranks_reverse s,by unfold reverseRanks; omega⟩

end GracefulTreeLabelingAndDecompositions
