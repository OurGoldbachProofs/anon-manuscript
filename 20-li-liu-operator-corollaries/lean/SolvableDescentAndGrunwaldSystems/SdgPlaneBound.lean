import SolvableDescentAndGrunwaldSystems.SdgPlaneCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

noncomputable def canonicalPlanes : Finset planeSeven :=
  Finset.univ \ (excluded 0 ∪ excluded 1)

theorem plane_bound : canonicalPlanes.card ≤ 127^7 - 2*63^7 + 32^7 := by
  have h₀ := first_column_size 0 firstRow first_inj (fun _ => rfl)
  have h₁ := first_column_size 1 (exchangeHead ∘ firstRow)
    (exchange_involutive.injective.comp first_inj)
    (fun a => by change (firstRow a).val (Equiv.swap 0 1 1) = true; rw [Equiv.swap_apply_right]; rfl)
  have hi := both_columns_bound
  have hu := Finset.card_union_add_card_inter (excluded 0) (excluded 1)
  rw [canonicalPlanes,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  have ht : Fintype.card planeSeven = 127^7 := by
    change Fintype.card (Fin 7 → shortRow 7) = _
    rw [Fintype.card_fun,shortRow_size,Fintype.card_fin]
    rfl
  omega

end SolvableDescentAndGrunwaldSystems
