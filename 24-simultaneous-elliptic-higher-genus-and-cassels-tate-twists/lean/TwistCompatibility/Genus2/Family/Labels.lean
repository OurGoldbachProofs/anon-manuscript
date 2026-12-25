import TwistCompatibility.Genus2.Family.Branch

noncomputable section
namespace TwistCompatibility.Genus2.Family

/-- Put one representative of each two-point orbit first. -/
theorem orbits {α : Type} [LinearOrder α] [Fintype α] (f : α → α)
    (hi : Function.Involutive f) (hf : ∀ x, f x ≠ x) :
    ∃ e : ({x // x < f x} × Bool) ≃ α, ∀ a b, e (a,!b) = f (e (a,b)) := by
  let S := {x // x < f x}
  let g : S × Bool → α := fun x => if x.2 then f x.1.val else x.1.val
  have hinj : Function.Injective g := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    have hx := x.property
    have hy := y.property
    change x.val < f x.val at hx
    change y.val < f y.val at hy
    cases b <;> cases c <;> simp only [g,Bool.false_eq_true,↓reduceIte] at h
    · exact Prod.ext (Subtype.ext h) rfl
    · rw [h,hi y.val] at hx
      exact False.elim (lt_asymm hx hy)
    · rw [← h,hi x.val] at hy
      exact False.elim (lt_asymm hx hy)
    · exact Prod.ext (Subtype.ext (hi.injective h)) rfl
  have hsur : Function.Surjective g := by
    intro x
    rcases lt_or_gt_of_ne (hf x) with h|h
    · have h' : f x < f (f x) := by rw [hi x]; exact h
      exact ⟨(⟨f x,h'⟩,true),hi x⟩
    · exact ⟨(⟨x,h⟩,false),rfl⟩
  refine ⟨Equiv.ofBijective g ⟨hinj,hsur⟩, fun a b => ?_⟩
  change g (a,!b) = f (g (a,b))
  cases b <;> simp [g,hi a.val]

def label : Fin 6 ≃ (Fin 3 × Bool) where
  toFun := ![(0,false),(0,true),(1,false),(2,false),(2,true),(1,true)]
  invFun := fun z => if z.2 then ![1,5,4] z.1 else ![0,2,3] z.1
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by rintro ⟨i,b⟩; fin_cases i <;> cases b <;> decide

theorem relabel {α : Type} [Fintype α] (h6 : Fintype.card α = 6) (f : α → α)
    (hi : Function.Involutive f) (hf : ∀ x, f x ≠ x) :
    ∃ e : Fin 6 ≃ α, ∀ i, e (swap i) = f (e i) := by
  classical
  let e₀ := Fintype.equivFin α
  let : LinearOrder α := LinearOrder.lift' e₀ e₀.injective
  obtain ⟨g,hg⟩ := orbits f hi hf
  have hcard := Fintype.card_congr g
  rw [Fintype.card_prod,Fintype.card_bool] at hcard
  let e : {x // x < f x} ≃ Fin 3 := Fintype.equivFinOfCardEq (by omega)
  let u := label.trans ((Equiv.prodCongr e.symm (Equiv.refl Bool)).trans g)
  refine ⟨u,fun i => ?_⟩
  change g (e.symm (label (swap i)).1, (label (swap i)).2) =
    f (g (e.symm (label i).1, (label i).2))
  have h : label (swap i) = ((label i).1, !(label i).2) := by fin_cases i <;> decide
  rw [h]
  exact hg _ _

end TwistCompatibility.Genus2.Family
