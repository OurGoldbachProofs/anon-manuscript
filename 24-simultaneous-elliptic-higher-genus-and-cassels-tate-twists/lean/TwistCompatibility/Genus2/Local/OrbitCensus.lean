import TwistCompatibility.Genus2.Local.OrbitNilpotent
import TwistCompatibility.Genus2.Local.OrbitEvaluation

noncomputable section
namespace TwistCompatibility.Genus2.Local.Orbit

open Matrix
open TwistCompatibility.Genus2.Curves
open TwistCompatibility.Genus2.Curves.Extension.Weil
open TwistCompatibility.Genus2.Curves.Pencil (operator)

local notation "𝔹" => ZMod 2
local notation "𝕂" => GaloisField 2 2

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

theorem tally_0 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 0) = (320,320) := by
  rw [tally_exact hw (d := (1,2,4,8)) (by decide +kernel)]
  exact identity_count

theorem tally_1 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 1) = (320,160) := by
  rw [model_classes.2.1.tally_eq ω,part_addresses.2.1,
    tally_exact hw (d := (14,13,11,7)) (by decide +kernel)]
  exact alternating_count

theorem tally_7 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 7) = (320,160) := by
  rw [model_classes.2.2.2.1.tally_eq ω,part_addresses.2.2.2.1,
    tally_exact hw (d := (2,1,8,4)) (by decide +kernel)]
  exact two_pair_count

theorem tally_2 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 2) = (320,320) := by
  rw [tally_exact hw (d := (12,12,4,8)) (by decide +kernel)]
  decide +kernel

theorem tally_3 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 3) = (320,320) := by
  rw [tally_exact hw (d := (2,12,4,8)) (by decide +kernel)]
  decide +kernel

theorem tally_6 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 6) = (320,192) := by
  rw [tally_exact hw (d := (7,12,10,8)) (by decide +kernel)]
  decide +kernel

theorem tally_20 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 20) = (320,240) := by
  rw [tally_exact hw (d := (10,15,10,8)) (by decide +kernel)]
  decide +kernel

theorem tally_21 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 21) = (320,240) := by
  rw [tally_exact hw (d := (4,15,10,8)) (by decide +kernel)]
  decide +kernel

theorem tally_40 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 40) = (320,128) := by
  rw [tally_exact hw (d := (6,9,9,6)) (by decide +kernel)]
  decide +kernel

theorem tally_41 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 41) = (320,240) := by
  rw [tally_exact hw (d := (8,9,9,6)) (by decide +kernel)]
  decide +kernel

theorem tally_42 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 42) = (320,320) := by
  rw [tally_exact hw (d := (11,7,9,6)) (by decide +kernel)]
  decide +kernel

theorem tally_43 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 43) = (320,240) := by
  rw [tally_exact hw (d := (5,7,9,6)) (by decide +kernel)]
  decide +kernel

theorem tally_145 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 145) = (352,240) := by
  rw [tally_exact hw (d := (15,15,15,8)) (by decide +kernel)]
  decide +kernel

theorem tally_152 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 152) = (352,240) := by
  rw [tally_exact hw (d := (6,15,15,6)) (by decide +kernel)]
  decide +kernel

theorem tally_366 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 366) = (576,256) := by
  rw [tally_exact hw (d := (0,0,0,0)) (by decide +kernel)]
  decide +kernel

theorem tally_367 {ω : 𝕂} (hw : ω^2 = 1 + ω) : tally ω (form 367) = (352,240) := by
  rw [tally_exact hw (d := (14,0,0,0)) (by decide +kernel)]
  decide +kernel

theorem all_tallies {ω : 𝕂} (hw : ω^2 = 1 + ω) :
    reps.map (fun r => tally ω (form r)) =
      [(320,320),(320,160),(320,320),(320,320),(320,192),(320,160),(320,240),(320,240),(320,128),(320,240),(320,320),(320,240),(352,240),(352,240),(576,256),(352,240)] := by
  simp only [reps,List.map_cons,List.map_nil,tally_0 hw,
    tally_1 hw,
    tally_2 hw,
    tally_3 hw,
    tally_6 hw,
    tally_7 hw,
    tally_20 hw,
    tally_21 hw,
    tally_40 hw,
    tally_41 hw,
    tally_42 hw,
    tally_43 hw,
    tally_145 hw,
    tally_152 hw,
    tally_366 hw,
    tally_367 hw]


end TwistCompatibility.Genus2.Local.Orbit
