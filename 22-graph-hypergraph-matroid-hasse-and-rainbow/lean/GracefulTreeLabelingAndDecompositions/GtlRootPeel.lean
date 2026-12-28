import GracefulTreeLabelingAndDecompositions.GtlLeafRestriction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

def RootZero (G : SimpleGraph V) (a : V) (m : ℕ) : Prop :=
  ∃ u, IsGraceful G m u ∧ u a = 0

theorem peel_top {a : V} {g : Option V → ℕ}
    (h : IsGraceful (addLeaf G a) (m+1) g) (z : g none = m+1) :
    IsGraceful G m (fun x => g (some x)) where
  bound x := by
    have := h.bound (some x)
    have e := h.inj.ne (show some x ≠ none by simp)
    omega
  inj := fun _ _ r => Option.some.inj (h.inj r)
  covers := by
    intro d p q
    obtain ⟨x,y,e,r⟩ := h.covers d p (by omega)
    have t := leaf_forces_zero h z
    cases x with
    | none =>
      rw [leaf_only e,t,z] at r
      unfold gap at r
      omega
    | some x =>
      cases y with
      | none =>
        rw [leaf_only e.symm,t,z] at r
        unfold gap at r
        omega
      | some y => exact ⟨x,y,leaf_restrict e,r⟩
  unique := by
    intro x y u v s t r
    have := h.unique (old_edge a s) (old_edge a t) r
    simpa only [Same,Option.some.injEq] using this

theorem root_peel [Finite V] (G : SimpleGraph V) (a : V) (m : ℕ) :
    RootZero (addLeaf G a) none (m+1) ↔ RootZero G a m := by
  constructor
  · rintro ⟨u,h,e⟩
    have r : complement (m+1) u none = m+1 := by simp [complement,e]
    exact ⟨_,peel_top h.complemented r,leaf_forces_zero h.complemented r⟩
  · rintro ⟨u,h,e⟩
    exact ⟨_,(leaf_graceful h e).complemented,Nat.sub_self _⟩

end GracefulTreeLabelingAndDecompositions
