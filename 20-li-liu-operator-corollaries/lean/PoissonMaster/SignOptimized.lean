import PoissonMaster.SignOptPart0
import PoissonMaster.SignOptPart1
import PoissonMaster.SignOptPart2
import PoissonMaster.SignOptPart3
import PoissonMaster.SignOptPart4
import PoissonMaster.SignOptPart5
import PoissonMaster.SignOptPart6
import PoissonMaster.SignOptPart7
import PoissonMaster.SignOptPart8
set_option maxHeartbeats 40000000
set_option maxRecDepth 40000
namespace PoissonMaster.SOS.Optimized

theorem massExact : Fast.energy (expand d tape) = G :=
  Fast.energy_result checkTape.2.1
    (Fast.combine (fun u v => Fast.mass u v) material
      material0 material1 material2 material3 material4 material5 material6 material7 material8 rfl
      massRow0 massRow1 massRow2 massRow3 massRow4 massRow5 massRow6 massRow7 massRow8)
    (by
        have hd : Fast.D = 4643646992206011743344856926482608315832557078065840736714626846688266224745296845964714045889942178191664548113089833304193275384301740316920760646805861565312102813304403453284078765015677037046899914623969918976 := by decide +kernel
        have hf : Fast.fac = 3628800 := by decide +kernel
        rw [hd,hf]
        norm_num [G])

theorem scoreExact : Fast.score (expand d tape) tape (0::0::prod d rev) = B :=
  Fast.score_result checkTape.2.1 checkTape.1 checkTape.2.2
    (Fast.combine (fun u v => Fast.edge u v) material
      material0 material1 material2 material3 material4 material5 material6 material7 material8 rfl
      edgeRow0 edgeRow1 edgeRow2 edgeRow3 edgeRow4 edgeRow5 edgeRow6 edgeRow7 edgeRow8)
    (Fast.combine (fun u v => Fast.centre u v) material
      material0 material1 material2 material3 material4 material5 material6 material7 material8 rfl
      centreRow0 centreRow1 centreRow2 centreRow3 centreRow4 centreRow5 centreRow6 centreRow7 centreRow8)
    (Fast.combine (Fast.charge polyPenalty) inputs
      inputs0 inputs1 inputs2 inputs3 inputs4 inputs5 inputs6 inputs7 inputs8 rfl
      chargeRow0 chargeRow1 chargeRow2 chargeRow3 chargeRow4 chargeRow5 chargeRow6 chargeRow7 chargeRow8)
    (by
        have hd : Fast.D = 4643646992206011743344856926482608315832557078065840736714626846688266224745296845964714045889942178191664548113089833304193275384301740316920760646805861565312102813304403453284078765015677037046899914623969918976 := by decide +kernel
        have hf : Fast.fac = 3628800 := by decide +kernel
        rw [hd,hf]
        norm_num [B])

end PoissonMaster.SOS.Optimized
