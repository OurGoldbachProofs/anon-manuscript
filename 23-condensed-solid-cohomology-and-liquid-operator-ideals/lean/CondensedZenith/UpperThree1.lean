import CondensedZenith.UpperPlan

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

lemma bandThree1 {u : ℝ} (hl : 2250/100000 ≤ u) (hr : u ≤ 2600/100000) :
    ThreeBand u := by
  refine ⟨⟨6750/100000,7800/100000,1679093/1000000,92866/10000000,189375/100000,95637915/100000000,94960532/100000000,215355/1000000,1105/1000000,212/1000,1554544/10000000,7676125/10000000000,9/100⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],957722/1000000,922340/1000000,975475/1000000,8560613/10000000,68866/100000,?_⟩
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
