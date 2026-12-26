import TwistCompatibility.Genus2.DyadicH.OddData

noncomputable section
namespace TwistCompatibility.Genus2.DyadicH.EvenDisk
open Elliptic.DyadicPadic
open OddDisk (unit torsion)
open Module
local notation "R" => ZMod 8
local notation "𝔽" => ZMod 2

def outerRow (a : R) (D : Cl2) : Five :=
  ![entry D (-a),entry D (-1),entry D 0,entry D 1,entry D a]

def branch (a : R) (D H : Cl2) :=
  torsion D (unit (a-1)) (unit (1+a)) H

def basis (a : R) (D H : Cl2) : Fin 6 → Five :=
  let v := branch a D H
  ![v 0,v 1,v 2,v 3,outerRow a D,mirror (outerRow a (D+H))]

def table (a : R) (D H : Cl2) := Submodule.span 𝔽 (Set.range (basis a D H))

theorem outer_trace (a : R) (D : Cl2) (ha : a.val%2 = 0) :
    ∑ i, outerRow a D i = 0 := by
  rw [← OddDisk.trace_eq]
  revert a D
  decide +kernel

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
theorem independent (a : R) (D H : Cl2) (ha : a.val%2 = 0) :
    LinearIndependent 𝔽 (basis a D H) := by
  apply independent_of_test
  revert a D H
  decide +kernel

theorem table_dimension (a : R) (D H : Cl2) (ha : a.val%2 = 0) :
    finrank 𝔽 (table a D H) = 6 := by
  rw [table,finrank_span_eq_card (independent a D H ha),Fintype.card_fin]

def tested (v : Fin 6 → Five) (i j : Fin 6) :=
  let z := mirror (v i)
  let w := v j
  hilbert2 (z 0) (w 0) + hilbert2 (z 1) (w 1) + hilbert2 (z 2) (w 2) +
    hilbert2 (z 3) (w 3) + hilbert2 (z 4) (w 4)

theorem tested_pair (v : Fin 6 → Five) (i j : Fin 6) :
    tested v i j = pairing (mirror (v i)) (v j) := by
  simp [tested,pairing,Fin.sum_univ_succ,add_assoc]

theorem obstruction (a : R) (D H : Cl2) (ha : a.val%2 = 0) :
    let v := basis a D H
    tested v 0 1 = 0 → tested v 0 2 = 0 → tested v 0 3 = 0 →
    tested v 0 4 = 0 → tested v 2 4 = 0 → tested v 1 3 = 0 → H = 0 := by
  revert a D H
  decide +kernel

end TwistCompatibility.Genus2.DyadicH.EvenDisk
