import CondensedZenith.UpperPlan

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

lemma bandThree6 {u : ℝ} (hl : 4000/100000 ≤ u) (hr : u ≤ 4230/100000) :
    ThreeBand u := by
  refine ⟨⟨12000/100000,12690/100000,1485224/1000000,244649/10000000,185252/100000,92442444/100000000,92009947/100000000,364866/1000000,824/1000000,178/1000,1260387/10000000,5248000/10000000000,16/100⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],931514/1000000,862708/1000000,957695/1000000,8484005/10000000,70037/100000,?_⟩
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
