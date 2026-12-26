import CondensedZenith.UpperPlan

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

lemma bandSeven1 {u : ℝ} (hl : 10400/100000 ≤ u) (hr : u ≤ 13300/100000) :
    SevenBand u := by
  refine ⟨⟨10400/100000,13300/100000,1563559/1000000,247568/10000000,175927/100000,93078688/100000000,91159010/100000000,315458/1000000,1235/1000000,230/1000,1714247/10000000,8800000/10000000000,0/100⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],1077903/10000000,801336/10000000,12848129/10000000,?_⟩
  constructor
  · constructor
    · norm_num
    · norm_num
    · norm_num [allowance]
    · norm_num [Rebate.gain,sparse,sevenRate]
    · norm_num [sparse,sevenRate,topFee]
    all_goals
      norm_num [Window.side,Window.check,Window.bound,contact,tax,shape,
        CondensedFrontier.Price.slope,Rebate.net,Rebate.gain,proceeds,target,sparse,sevenRate,topFee]
  all_goals norm_num [SlopeOK,affordable,sevenRate]


end CondensedZenith.Cost
