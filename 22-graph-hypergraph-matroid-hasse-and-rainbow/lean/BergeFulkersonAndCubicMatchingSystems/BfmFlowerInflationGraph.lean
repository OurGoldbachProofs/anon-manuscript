import BergeFulkersonAndCubicMatchingSystems.BfmFlowerInflation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

namespace Tri

variable {V E : Type} [DecidableEq E]

theorem sameTriangle (G : Maz.Graph V E) (v : V) (f : Point V → Bool)
    (h : ∀ i, f (source G (.inr (v,i))) = f (target G (.inr (v,i)))) (a : Fin 3) :
    f (v,a) = f (v,0) := by
  fin_cases a
  · rfl
  · exact (h 2).symm
  · exact h 1

theorem bridgeless (G : Maz.Graph V E) (hb : Maz.Bridgeless G) :
    Maz.Bridgeless (inflate G) := by
  rintro (e | ⟨v,i⟩) f h
  · have hi (v : V) (i : Fin 3) :=
      sameTriangle G v f (fun j => h (.inr (v,j)) (by simp)) i
    have he (d : E) (hne : d ≠ e) : f (G.left d, 0) = f (G.right d, 0) := by
      have hh := h (.inl d) (by simp [hne])
      change f (G.left d, _) = f (G.right d, _) at hh
      rw [hi, hi (G.right d)] at hh
      exact hh
    change f (G.left e, _) = f (G.right e, _)
    rw [hi, hi (G.right e)]
    exact hb e (fun v => f (v,0)) he
  · have h₁ : ∀ j : Fin 3, j ≠ i → f (v, front j) = f (v, back j) :=
      fun j hj => h (.inr (v,j)) (by simp [hj])
    change f (v, front i) = f (v, back i)
    fin_cases i
    · exact ((h₁ 1 (by decide)).trans (h₁ 2 (by decide))).symm
    · exact ((h₁ 2 (by decide)).trans (h₁ 0 (by decide))).symm
    · exact ((h₁ 0 (by decide)).trans (h₁ 1 (by decide))).symm

theorem simple (G : Maz.Graph V E) : Maz.Simple (inflate G) := by
  intro e d
  change (source G e = source G d ∧ target G e = target G d) ∨
    (source G e = target G d ∧ target G e = source G d) → e = d
  rcases e with e | ⟨u,i⟩ <;> rcases d with d | ⟨v,j⟩
  · rintro (⟨h,_⟩ | ⟨h,_⟩)
    · have hd := (extPort G _ _ d).mpr (.inl h.symm)
      have he := (extPort G _ _ e).mpr (.inl rfl)
      exact congrArg Sum.inl (he.trans hd.symm)
    · have hd := (extPort G _ _ d).mpr (.inr h.symm)
      have he := (extPort G _ _ e).mpr (.inl rfl)
      exact congrArg Sum.inl (he.trans hd.symm)
  · rintro (⟨h,k⟩ | ⟨h,k⟩) <;>
      exact (G.proper e ((congrArg Prod.fst h).trans (congrArg Prod.fst k).symm)).elim
  · rintro (⟨h,k⟩ | ⟨h,k⟩)
    · exact (G.proper d ((congrArg Prod.fst h).symm.trans (congrArg Prod.fst k))).elim
    · exact (G.proper d ((congrArg Prod.fst k).symm.trans (congrArg Prod.fst h))).elim
  · simp only [source, target, Prod.mk.injEq, Sum.inr.injEq]
    rintro (⟨⟨h,he⟩,_⟩ | ⟨⟨_,he⟩,⟨_,hf⟩⟩)
    · exact ⟨h, by rw [← bf i, he, bf]⟩
    · have ht : ∀ x y, front x = back y → back x ≠ front y := by decide
      exact (ht _ _ he hf).elim

end Tri

end Bfm.Flower
