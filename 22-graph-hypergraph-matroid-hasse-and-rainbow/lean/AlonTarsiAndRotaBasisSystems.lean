import AlonTarsiAndRotaBasisSystems.AtrResults
import AlonTarsiAndRotaBasisSystems.AtrRouting
import AlonTarsiAndRotaBasisSystems.AtrSectors
import AlonTarsiAndRotaBasisSystems.AtrSupport
import AlonTarsiAndRotaBasisSystems.AtrDriskoFree
import AlonTarsiAndRotaBasisSystems.AtrThreeSmall
import AlonTarsiAndRotaBasisSystems.AtrOrderLaminar
import AlonTarsiAndRotaBasisSystems.AtrTrapExchange
import AlonTarsiAndRotaBasisSystems.AtrTrapDistance
import AlonTarsiAndRotaBasisSystems.AtrTrapPadding

/-!
# Signed Latin counts and disjoint transversal bases

The column certificates use permutations of labelled occurrences. The
integer counts are in the row-times-column convention. See also the
transport results for prescribed positions and the two shear actions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Atr

theorem exact_small (n : ℕ) (h : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8) :
    imbalance (Fin n) ≠ 0 := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [order2.1]; decide
  · rw [order4.1]; decide
  · rw [order6.1]; decide
  · rw [order8.1]; decide

theorem rota_small {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {n : ℕ} (h : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8)
    (B : Fin n → Module.Basis (Fin n) K V) : Rota B :=
  huang_rota_zero (exact_small n h) B

end Atr
