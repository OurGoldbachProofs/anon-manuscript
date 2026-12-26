import CondensedZenith.UpperPlan

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

lemma bandThree3 {u : ℝ} (hl : 2950/100000 ≤ u) (hr : u ≤ 3300/100000) :
    ThreeBand u := by
  refine ⟨⟨8850/100000,9900/100000,1608552/1000000,151564/10000000,186011/100000,94283671/100000000,93607408/100000000,278717/1000000,1011/1000000,197/1000,1423506/10000000,6868045/10000000000,9/100⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],946693/1000000,896813/1000000,968020/1000000,8528461/10000000,69258/100000,?_⟩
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
