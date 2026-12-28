import BostonMarkinMinimalRamificationLifting.BmrPureRows
import BostonMarkinMinimalRamificationLifting.BmrDiagonalTheorem

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

theorem algebraic_family (c d N : ℕ) (hc : 3 ≤ c) (s : Places d → ℕ)
    (hs : s none = 113) (he : ∀ i, s (some (some i)) % 8 = 1) :
    ∃ m, N < Nat.card (model c m d) ∧ IsPGroup 2 (model c m d) ∧
      Group.nilpotencyClass (model c m d) = c ∧ ¬ Semiabelian (model c m d) ∧
      Group.rank (model c m d) = d+2 ∧ Group.rank (Group.Abelianization (model c m d)) = d+2 ∧
      freeRows (model c m d) s {i | i ≠ some none} := by
  obtain ⟨m,hm,ht,hcl,hsa,hr,hab⟩ := diagonal_family c d N hc
  exact ⟨m,hm,ht,hcl,hsa,hr,hab,model_free_rows hc m d s hs he⟩

end BostonMarkinMinimalRamificationLifting

end
