import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

-- The integer rank presentation of a finite matroid.
structure RankMat (E : Type) where
  r : Finset E → ℕ
  bound : ∀ X, r X ≤ X.card
  mono : ∀ {X Y}, X ⊆ Y → r X ≤ r Y
  submod : ∀ X Y, ∀ [DecidableEq E], r (X ∩ Y) + r (X ∪ Y) ≤ r X + r Y

variable {E : Type} [DecidableEq E] (M : RankMat E)
variable {X Y : Finset E} {e : E}

def InSpan (X : Finset E) (e : E) : Prop := M.r (insert e X) = M.r X

theorem spanSelf (he : e ∈ X) : InSpan M X e := by
  simp [InSpan, Finset.insert_eq_of_mem he]

theorem spanMono (h : X ⊆ Y) (he : InSpan M X e) : InSpan M Y e := by
  have hh := M.submod (insert e X) Y
  have h₁ := M.mono (show X ⊆ insert e X ∩ Y from fun i hi =>
    Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hi, h hi⟩)
  have h₂ := M.mono (show insert e Y ⊆ insert e X ∪ Y by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_insert] at *
    rcases hi with h' | h'
    · exact .inl (.inl h')
    · exact .inr h')
  have h₃ := M.mono (Finset.subset_insert e Y)
  unfold InSpan at *
  omega

theorem spanRank (h : ∀ x ∈ X, InSpan M Y x) : M.r (X ∪ Y) = M.r Y := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert a X _ ih =>
    rw [Finset.insert_union, show M.r (insert a (X ∪ Y)) = M.r (X ∪ Y) from
      spanMono M Finset.subset_union_right (h a (by simp))]
    exact ih fun x hx => h x (Finset.mem_insert_of_mem hx)

theorem spanOfSpanned (h : ∀ x ∈ X, InSpan M Y x) (he : InSpan M X e) :
    InSpan M Y e := by
  have h₁ := spanRank M h
  have h₂ := spanMono M (Finset.subset_union_left (s₁ := X) (s₂ := Y)) he
  have h₃ := M.mono (Finset.insert_subset_insert e (Finset.subset_union_right (s₁ := X) (s₂ := Y)))
  have h₄ := M.mono (Finset.subset_insert e Y)
  unfold InSpan at *
  omega

theorem spanEqual (h : X ⊆ Y) (hr : M.r Y = M.r X) :
    InSpan M Y e ↔ InSpan M X e := by
  refine ⟨fun he => ?_, spanMono M h⟩
  have h₁ := M.mono (Finset.insert_subset_insert e h)
  have h₂ := M.mono (Finset.subset_insert e X)
  unfold InSpan at *
  omega

theorem rankStep (X : Finset E) (e : E) : M.r (insert e X) ≤ M.r X + 1 := by
  have h := M.submod {e} X
  have hb := M.bound {e}
  simp only [Finset.singleton_union, Finset.card_singleton] at h hb
  omega

theorem independentSubset (h : X ⊆ Y) (hi : M.r Y = Y.card) : M.r X = X.card := by
  have h₁ := M.submod (Y \ X) X
  have h₂ := M.bound (Y \ X)
  have h₃ := M.bound X
  rw [Finset.sdiff_union_of_subset h] at h₁
  rw [Finset.card_sdiff_of_subset h] at h₂
  have := Finset.card_le_card h
  omega

theorem spanInter (hi : M.r (X ∪ Y) = (X ∪ Y).card)
    (ha : InSpan M X e) (hb : InSpan M Y e) : InSpan M (X ∩ Y) e := by
  have h := M.submod (insert e X) (insert e Y)
  rw [← Finset.insert_inter_distrib, Finset.insert_union, Finset.union_insert,
    Finset.insert_idem] at h
  have h₁ := M.mono (Finset.subset_insert e (X ∪ Y))
  have h₂ := M.bound X
  have h₃ := M.bound Y
  have h₄ := Finset.card_union_add_card_inter X Y
  have h₅ := independentSubset M (show X ∩ Y ⊆ X ∪ Y from
    (Finset.inter_subset_left).trans Finset.subset_union_left) hi
  have h₆ := M.mono (Finset.subset_insert e (X ∩ Y))
  unfold InSpan at *
  omega

theorem rankExchange (h : M.r X < M.r Y) :
    ∃ y ∈ Y, M.r X < M.r (insert y X) := by
  by_contra! hn
  have hh := spanRank M (X := Y) (Y := X) fun y hy =>
    le_antisymm (hn y hy) (M.mono (Finset.subset_insert y X))
  exact h.not_ge ((M.mono Finset.subset_union_left).trans hh.le)

end RotaLorentzianAndAbsorption
