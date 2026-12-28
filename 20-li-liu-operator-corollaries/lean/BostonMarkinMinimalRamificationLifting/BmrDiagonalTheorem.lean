import BostonMarkinMinimalRamificationLifting.BmrDiagonalClass
import BostonMarkinMinimalRamificationLifting.BmrDiagonalRank
import BostonMarkinMinimalRamificationLifting.BmrDiagonalObstruction
import BostonMarkinMinimalRamificationLifting.BmrUnbounded

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

theorem diagonal_family (c d N : ℕ) (hc : 3 ≤ c) :
    ∃ m, N < Nat.card (model c m d) ∧ IsPGroup 2 (model c m d) ∧
      Group.nilpotencyClass (model c m d) = c ∧ ¬ Semiabelian (model c m d) ∧
      Group.rank (model c m d) = d+2 ∧
      Group.rank (Group.Abelianization (model c m d)) = d+2 := by
  obtain ⟨m,hm⟩ := model_unbounded c d N
  exact ⟨m,hm,model_two c m d,model_class c m d hc,model_not_kns c m d,model_ranks c m d⟩

end BostonMarkinMinimalRamificationLifting

end
