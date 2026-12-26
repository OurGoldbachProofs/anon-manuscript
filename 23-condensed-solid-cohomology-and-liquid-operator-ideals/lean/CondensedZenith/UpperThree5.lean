import CondensedZenith.UpperPlan

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

lemma bandThree5 {u : ℝ} (hl : 3650/100000 ≤ u) (hr : u ≤ 4000/100000) :
    ThreeBand u := by
  refine ⟨⟨10950/100000,12000/100000,1511751/1000000,212817/10000000,186677/100000,93101234/100000000,92442444/100000000,337119/1000000,893/1000000,181/1000,1285921/10000000,5842405/10000000000,16/100⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],936384/1000000,871924/1000000,961045/1000000,8498419/10000000,69749/100000,?_⟩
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
