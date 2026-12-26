import CondensedZenith.UpperPlan

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

lemma bandThree7 {u : ℝ} (hl : 4230/100000 ≤ u) (hr : u ≤ 4380/100000) :
    ThreeBand u := by
  refine ⟨⟨12690/100000,13140/100000,1468030/1000000,266468/10000000,184311/100000,92009947/100000000,91728077/100000000,382512/1000000,775/1000000,176/1000,1243412/10000000,4827777/10000000000,16/100⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],928416/1000000,860965/1000000,955552/1000000,8474790/10000000,70241/100000,?_⟩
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
