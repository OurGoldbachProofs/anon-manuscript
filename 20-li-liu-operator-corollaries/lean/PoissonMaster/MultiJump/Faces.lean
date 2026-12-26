import PoissonMaster.MultiJump.FaceRow0
import PoissonMaster.MultiJump.FaceRow1
import PoissonMaster.MultiJump.FaceRow2
import PoissonMaster.MultiJump.FaceRow3
import PoissonMaster.MultiJump.FaceRow4
import PoissonMaster.MultiJump.FaceRow5
import PoissonMaster.MultiJump.FaceRow6
import PoissonMaster.MultiJump.FaceRow7
import PoissonMaster.MultiJump.FaceRow8
import PoissonMaster.MultiJump.FaceRow9
import PoissonMaster.MultiJump.FaceRow10
import PoissonMaster.MultiJump.FaceRow11
import PoissonMaster.MultiJump.FaceRow12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000

namespace PoissonMaster.MultiJump.Faces
open PoissonMaster.MultiJump.Events PoissonMaster.MultiJump.Logarithms

theorem boxes : (indices.zip ((av 0 0).zip (av 0 1))).all (fun (js,l,u) =>
    js.isEmpty || js == [7] ||
    decide (l < face logs js false ∧ face logs js true < u)) = true  := by
  rw [logs_cache]
  change rows.all enclosed = true
  have parts : rows = ((rows.drop 0).take 5) ++
      ((rows.drop 5).take 5) ++
      ((rows.drop 10).take 5) ++
      ((rows.drop 15).take 5) ++
      ((rows.drop 20).take 5) ++
      ((rows.drop 25).take 5) ++
      ((rows.drop 30).take 5) ++
      ((rows.drop 35).take 5) ++
      ((rows.drop 40).take 5) ++
      ((rows.drop 45).take 5) ++
      ((rows.drop 50).take 5) ++
      ((rows.drop 55).take 5) ++
      ((rows.drop 60).take 5) := by decide +kernel
  rw [parts]
  simp only [List.all_append, block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, Bool.and_true]
end PoissonMaster.MultiJump.Faces
