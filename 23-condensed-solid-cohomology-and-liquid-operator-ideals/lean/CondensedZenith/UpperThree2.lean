import CondensedZenith.UpperPlan

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

lemma bandThree2 {u : ℝ} (hl : 2600/100000 ≤ u) (hr : u ≤ 2950/100000) :
    ThreeBand u := by
  refine ⟨⟨7800/100000,8850/100000,1643555/1000000,120586/10000000,187717/100000,94960532/100000000,94283671/100000000,247661/1000000,1061/1000000,205/1000,1493154/10000000,7299280/10000000000,9/100⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],952109/1000000,909504/1000000,971688/1000000,8544276/10000000,69049/100000,?_⟩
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
