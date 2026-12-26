import CondensedZenith.UpperPlan

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

lemma bandThree8 {u : ℝ} (hl : 4380/100000 ≤ u) (hr : u ≤ 4452/100000) :
    ThreeBand u := by
  refine ⟨⟨13140/100000,13356/100000,1458053/1000000,279578/10000000,183761/100000,91728077/100000000,91592836/100000000,393772/1000000,742/1000000,175/1000,1234939/10000000,4541064/10000000000,16/100⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],926439/1000000,859849/1000000,954180/1000000,8468890/10000000,70378/100000,?_⟩
  constructor
  · constructor
    · norm_num
    · norm_num
    · norm_num [allowance]
    · norm_num [Rebate.gain,dense,line,slope3,bonus,tariff,base,charge]
    · norm_num [dense,line,slope3,bonus,tariff,base,charge,topFee]
    all_goals
      norm_num [Window.side,Window.check,Window.bound,contact,tax,shape,
        CondensedFrontier.Price.slope,Rebate.net,Rebate.gain,proceeds,target,dense,line,slope3,bonus,tariff,base,charge,topFee]
  · constructor <;> norm_num [base,line,slope3,bonus,charge,tariff]
  · norm_num [affordable,charge,tariff,line,slope3]
  all_goals norm_num


end CondensedZenith.Cost
