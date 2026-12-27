import BergeFulkersonAndCubicMatchingSystems.BfmOrientedContradiction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-- Local disorderedness on the closed neighbourhood of vertex 1
is inconsistent with a Petersen oriented fourfold cover. -/
theorem noDirectedPetersen : ¬ ∃ D : Fin 6 → Fin 15 → Dir,
    (∀ j v, Legal (atVertex Maz.ps Maz.pl (D j) v)) ∧
    (∀ e, Balanced (fun j => D j e)) ∧
    ∀ v, (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 6) →
      Function.Injective (fun j => atVertex Maz.ps Maz.pl (D j) v) := by
  rintro ⟨D, hv, he, hi⟩
  obtain ⟨r, hr, hm⟩ := directedRows D hv he
  have h (v : Fin 10) (hs : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 6)
      (i j : Fin 6) (hne : i ≠ j) : visit (D (r i)) v ≠ visit (D (r j)) v :=
    fun h₀ => hne (hr (hi v hs h₀))
  exact incompatible _ _ _ _ (hm 0) (hm 1) (hm 3) (hm 4) (hv _) (hv _) (hv _) (hv _)
    (h 1 (by decide) 0 1 (by decide)) (h 6 (by decide) 1 3 (by decide))
    (h 0 (by decide) 3 4 (by decide)) (h 2 (by decide) 4 0 (by decide))

theorem someOrderedPetersen (D : Fin 6 → Fin 15 → Dir)
    (hv : ∀ j v, Legal (atVertex Maz.ps Maz.pl (D j) v))
    (he : ∀ e, Balanced (fun j => D j e)) :
    ∃ v, (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 6) ∧
      ∃ i j, i ≠ j ∧ visit (D i) v = visit (D j) v := by
  by_contra h
  refine noDirectedPetersen ⟨D, hv, he, fun v hs i j hh => ?_⟩
  by_contra hij
  exact h ⟨v, hs, i, j, hij, hh⟩

end Bfm.Flower
