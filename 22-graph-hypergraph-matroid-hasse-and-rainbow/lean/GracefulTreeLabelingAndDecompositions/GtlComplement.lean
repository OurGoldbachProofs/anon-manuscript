import GracefulTreeLabelingAndDecompositions.GtlLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

def complement (m : ℕ) (g : V → ℕ) (x : V) : ℕ := m - g x

theorem complement_twice (b : ∀ x, f x ≤ m) : complement m (complement m f) = f := by
  funext x
  exact Nat.sub_sub_self (b x)

theorem complement_gap (b : ∀ x, f x ≤ m) (x y : V) :
    gap (complement m f x) (complement m f y) = gap (f x) (f y) := by
  have := b x
  have := b y
  unfold gap complement
  omega

theorem IsGraceful.complemented (h : IsGraceful G m f) : IsGraceful G m (complement m f) where
  bound _ := Nat.sub_le _ _
  inj := by
    intro x y e
    apply h.inj
    have := h.bound x
    have := h.bound y
    unfold complement at e
    omega
  covers := by
    intro d p q
    obtain ⟨x,y,a,e⟩ := h.covers d p q
    exact ⟨x,y,a,(complement_gap h.bound x y).trans e⟩
  unique := by
    intro x y u v a b e
    rw [complement_gap h.bound,complement_gap h.bound] at e
    exact h.unique a b e

theorem IsAlpha.complemented (h : IsAlpha G m k f) :
    IsAlpha G m (m-k-1) (complement m f) where
  toIsGraceful := h.toIsGraceful.complemented
  cut := by omega
  cross := by
    intro x y a
    have := h.cross a
    have := h.bound x
    have := h.bound y
    unfold complement
    omega

end GracefulTreeLabelingAndDecompositions
