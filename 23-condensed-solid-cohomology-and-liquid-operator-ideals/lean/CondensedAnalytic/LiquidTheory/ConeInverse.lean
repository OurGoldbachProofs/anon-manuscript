import CondensedAnalytic.LiquidTheory.Attach

/-! A square-zero observation for a distinguished triangle:
a map of its third term that vanishes on both edges has square zero.
This lets us invert endomorphisms without functorially choosing fillers. -/
noncomputable section
open CategoryTheory Limits Pretriangulated
namespace CondensedAnalytic.LiquidTheory.Telescope

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem edge_square_zero {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (mem : Triangle.mk f g h ∈ distTriang _) {a : Z ⟶ Z}
    (hg : g ≫ a = 0) (hh : a ≫ h = 0) : a ≫ a = 0 := by
  obtain ⟨u,hu⟩ := Triangle.yoneda_exact₃ _ mem a hg
  change a = h ≫ u at hu
  calc
    a ≫ a = a ≫ h ≫ u := congrArg (a ≫ ·) hu
    _ = 0 := by rw [← Category.assoc, hh, zero_comp]

theorem fixes_edges {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (mem : Triangle.mk f g h ∈ distTriang _) {a : Z ⟶ Z}
    (hg : g ≫ a = g) (hh : a ≫ h = h) : IsIso a := by
  have hs : (𝟙 Z - a) ≫ (𝟙 Z - a) = 0 :=
    edge_square_zero mem (by rw [Preadditive.comp_sub, Category.comp_id, hg, sub_self])
      (by rw [Preadditive.sub_comp, Category.id_comp, hh, sub_self])
  have hr : a - a ≫ a = 𝟙 Z - a := by
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id,
      sub_eq_zero] at hs
    exact hs.symm
  refine ⟨𝟙 Z + (𝟙 Z - a), ?_, ?_⟩
  · rw [Preadditive.comp_add, Category.comp_id, Preadditive.comp_sub, Category.comp_id,
      hr, add_sub_cancel]
  · rw [Preadditive.add_comp, Category.id_comp, Preadditive.sub_comp, Category.id_comp,
      hr, add_sub_cancel]

lemma product_fixes_edges {X Z : C} {f : X ⟶ X} {g : X ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (mem : Triangle.mk f g h ∈ distTriang _)
    {a b : X ⟶ X} {u v : Z ⟶ Z}
    (hg : g ≫ u = a ≫ g) (hh : h ≫ a⟦(1 : ℤ)⟧' = u ≫ h)
    (hg' : g ≫ v = b ≫ g) (hh' : h ≫ b⟦(1 : ℤ)⟧' = v ≫ h)
    (hab : a ≫ b = 𝟙 X - f) : IsIso (u ≫ v) := by
  have h₀ : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ mem
  have h₁ : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ mem
  apply fixes_edges mem
  · rw [← Category.assoc, hg, Category.assoc, hg', ← Category.assoc, hab,
      Preadditive.sub_comp, Category.id_comp, h₀, sub_zero]
  · rw [Category.assoc, ← hh', ← Category.assoc, ← hh, Category.assoc,
      ← Functor.map_comp, hab, Functor.map_sub, CategoryTheory.Functor.map_id,
      Preadditive.comp_sub, Category.comp_id, h₁, sub_zero]

theorem cone_inverse {X Z : C} {f : X ⟶ X} {g : X ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (mem : Triangle.mk f g h ∈ distTriang _)
    {a b : X ⟶ X} {u : Z ⟶ Z}
    (hg : g ≫ u = a ≫ g) (hh : h ≫ a⟦(1 : ℤ)⟧' = u ≫ h)
    (hab : a ≫ b = 𝟙 X - f) (hba : b ≫ a = 𝟙 X - f) : IsIso u := by
  have hc : f ≫ b = b ≫ f := by
    calc
      f ≫ b = (𝟙 X - b ≫ a) ≫ b := by rw [hba, sub_sub_cancel]
      _ = b ≫ (𝟙 X - a ≫ b) := by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
          Category.comp_id, Category.assoc]
      _ = b ≫ f := by rw [hab, sub_sub_cancel]
  obtain ⟨v,hv,hw⟩ := complete_distinguished_triangle_morphism _ _ mem mem b b hc
  have := product_fixes_edges mem hg hh hv hw hab
  have := product_fixes_edges mem hv hw hg hh hba
  have : IsSplitMono u := ⟨⟨v ≫ inv (u ≫ v), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩
  have : Epi u := epi_of_epi v u
  exact isIso_of_epi_of_isSplitMono u

end CondensedAnalytic.LiquidTheory.Telescope
