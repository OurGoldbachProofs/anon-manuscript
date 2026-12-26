import TwistCompatibility.Genus2.DyadicH.OddData

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH.OddDisk
open Elliptic.DyadicPadic
open Module
local notation "𝔽" => ZMod 2
local notation "R" => ZMod 8

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
theorem independent (k : Fin 7) (u : R) (D : Cl2) (hu : u.val%2 = 1) :
    LinearIndependent 𝔽 (basis (k.val+2) u D) := by
  apply independent_of_test
  revert k u D
  decide +kernel

def table (k : Fin 7) (u : R) (D : Cl2) :=
  Submodule.span 𝔽 (Set.range (basis (k.val+2) u D))

theorem table_dimension (k : Fin 7) (u : R) (D : Cl2) (hu : u.val%2 = 1) :
    finrank 𝔽 (table k u D) = 6 := by
  rw [table,finrank_span_eq_card (independent k u D hu),Fintype.card_fin]

end TwistCompatibility.Genus2.DyadicH.OddDisk
