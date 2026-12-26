import CondensedZenith.UpperPlan

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

lemma bandThree4 {u : ℝ} (hl : 3300/100000 ≤ u) (hr : u ≤ 3650/100000) :
    ThreeBand u := by
  refine ⟨⟨9900/100000,10950/100000,1557053/1000000,180863/10000000,186681/100000,93695017/100000000,93028625/100000000,308487/1000000,955/1000000,190/1000,1363026/10000000,6382420/10000000000,13/100⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],941433/1000000,884301/1000000,964477/1000000,8513197/10000000,69491/100000,?_⟩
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
