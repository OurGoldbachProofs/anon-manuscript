import GraphMatroidUltimateCore.SixDet

/-!
Residual edges for the cyclic orders of the first and third and fourth bases.
A connected union of six edges with degree two at each of six vertices is a cycle.
-/

namespace GraphMatroidUltimate

open Equiv Finset

def sixResidual (s : Fin 6 → Fin 6) (i : Fin 6) : Finset (Fin 6) :=
  univ \ {i, i + 1, i + 2, s i}

def sixAllowed (s : Fin 6 → Fin 6) : Prop :=
  ∀ i : Fin 6, s i ≠ i ∧ s i ≠ i + 1 ∧ s i ≠ i + 2

instance (s : Fin 6 → Fin 6) : Decidable (sixAllowed s) := by
  unfold sixAllowed
  infer_instance

def sixConnected (s : Fin 6 → Fin 6) : Prop :=
  ∀ X ∈ (univ : Finset (Fin 6)).powerset, 0 ∈ X → X ≠ univ →
    ∃ i : Fin 6, ¬sixResidual s i ⊆ X ∧ ¬Disjoint (sixResidual s i) X

instance (s : Fin 6 → Fin 6) : Decidable (sixConnected s) := by
  unfold sixConnected
  infer_instance

def sixSupport : Finset (Perm (Fin 6)) :=
  univ.filter fun s : Perm (Fin 6) => sixAllowed s ∧ sixConnected s

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem sixSupport_eq : sixSupport = sixPatterns := by
  decide +kernel

end GraphMatroidUltimate
