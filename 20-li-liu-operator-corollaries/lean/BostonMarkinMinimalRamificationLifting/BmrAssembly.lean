import BostonMarkinMinimalRamificationLifting.BmrMinimality
import BostonMarkinMinimalRamificationLifting.BmrTameRows
import BostonMarkinMinimalRamificationLifting.BmrSupport
import BostonMarkinMinimalRamificationLifting.BmrDiagonalTheorem

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

theorem realization_from_rows (kw : KroneckerWeberAbelianization) {d : ℕ}
    (s : Index d → ℕ) (hs : GoodSupport s) (F : FrobeniusSystem d)
    (k : KochShafarevichPresentation s F) (h : HigherMasseyRealization F)
    (hχ : CyclotomicFrobenius F) (c m : ℕ) :
    Realizes (model c m d) (Finset.univ.image s) := by
  obtain ⟨S,hs',hr⟩ := k _ (model_two c m d) _ (model_generates c m d)
    (all_tame_rows hs F h hχ)
  rw [← (exact_support kw hs' hr).1]
  exact hr

theorem in_cubes (d : ℕ) (kw : KroneckerWeberAbelianization) (ch : EffectiveERHChebotarev)
    (globalData : ∀ s : Index d → ℕ, GoodSupport s → ∃ F : FrobeniusSystem d,
      KochShafarevichPresentation s F ∧ HigherMasseyRealization F ∧ CyclotomicFrobenius F) :
    ∃ q : Fin d → ℕ, window d q ∧
      ∃ S : Finset ℕ, S = Finset.univ.image (supportTuple q) ∧ S.card = d+2 ∧
      (∀ p ∈ S, p < (d+5)^3) ∧ ∀ c m, Realizes (model c m d) S := by
  obtain ⟨q,hq⟩ := choose_window ch d
  have hs := support_good hq
  obtain ⟨F,k,h,hχ⟩ := globalData _ hs
  have hr := realization_from_rows kw _ hs F k h hχ
  refine ⟨q,hq,_,rfl, (exact_support kw (Finset.Subset.refl _) (hr 3 1)).2,?_,hr⟩
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact support_small hq i

end BostonMarkinMinimalRamificationLifting

end
