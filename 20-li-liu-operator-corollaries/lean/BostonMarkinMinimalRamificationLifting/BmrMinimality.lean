import BostonMarkinMinimalRamificationLifting.BmrInterfaces
import BostonMarkinMinimalRamificationLifting.BmrDiagonalRank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {c m d : ℕ}

theorem exact_support (kw : KroneckerWeberAbelianization) {s : Index d → ℕ}
    {S : Finset ℕ} (hs : S ⊆ Finset.univ.image s) (hr : Realizes (model c m d) S) :
    S = Finset.univ.image s ∧ S.card = d+2 := by
  have hl := kw _ S hr
  rw [(model_ranks c m d).2] at hl
  have hu : (Finset.univ.image s).card ≤ d+2 :=
    Finset.card_image_le.trans_eq (Finset.card_univ.trans (places_card d))
  exact ⟨Finset.eq_of_subset_of_card_le hs (hu.trans hl),
    le_antisymm ((Finset.card_le_card hs).trans hu) hl⟩

end BostonMarkinMinimalRamificationLifting

end
