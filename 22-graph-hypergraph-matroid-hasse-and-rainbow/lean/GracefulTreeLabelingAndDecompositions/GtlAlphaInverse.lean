import GracefulTreeLabelingAndDecompositions.GtlLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

def inverseLabel (m k a : ℕ) := if a ≤ k then k-a else m+k+1-a

theorem inverse_bound {a : ℕ} (h : k ≤ m) (b : a ≤ m) : inverseLabel m k a ≤ m := by
  unfold inverseLabel
  split <;> omega

theorem inverse_low {a : ℕ} (b : a ≤ m) : inverseLabel m k a ≤ k ↔ a ≤ k := by
  unfold inverseLabel
  split <;> omega

theorem inverse_twice {a : ℕ} (b : a ≤ m) :
    inverseLabel m k (inverseLabel m k a) = a := by
  unfold inverseLabel
  split_ifs <;> omega

theorem inverse_gap (h : IsAlpha G m k f) {x y : V} (a : G.Adj x y) :
    gap (inverseLabel m k (f x)) (inverseLabel m k (f y)) = m+1-gap (f x) (f y) := by
  have := h.cross a
  have := h.bound x
  have := h.bound y
  unfold gap inverseLabel
  split_ifs <;> omega

theorem IsAlpha.inverse (h : IsAlpha G m k f) :
    IsAlpha G m k (fun x => inverseLabel m k (f x)) where
  bound x := inverse_bound h.cut (h.bound x)
  inj := by
    intro x y e
    apply h.inj
    have r := congrArg (inverseLabel m k) e
    exact (inverse_twice (k := k) (h.bound x)).symm.trans (r.trans (inverse_twice (h.bound y)))
  covers := by
    intro d p q
    obtain ⟨x,y,a,e⟩ := h.covers (m+1-d) (by omega) (by omega)
    exact ⟨x,y,a,(inverse_gap h a).trans (by omega)⟩
  unique := by
    intro x y u v a b e
    rw [inverse_gap h a,inverse_gap h b] at e
    have := gap_bound (h.bound x) (h.bound y)
    have := gap_bound (h.bound u) (h.bound v)
    exact h.unique a b (by omega)
  cut := h.cut
  cross := by
    intro x y a
    dsimp only
    have := h.cross a
    have := inverse_low (k := k) (h.bound x)
    have := inverse_low (k := k) (h.bound y)
    omega

end GracefulTreeLabelingAndDecompositions
