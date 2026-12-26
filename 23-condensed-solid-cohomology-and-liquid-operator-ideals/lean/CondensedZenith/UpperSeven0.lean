import CondensedZenith.UpperPlan

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

lemma bandSeven0 {u : ℝ} (hl : 6400/100000 ≤ u) (hr : u ≤ 10400/100000) :
    SevenBand u := by
  refine ⟨⟨6400/100000,10400/100000,1683152/1000000,123192/10000000,181118/100000,95736053/100000000,93078688/100000000,202324/1000000,1235/1000000,272/1000,2096441/10000000,8800000/10000000000,0/100⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],1064425/10000000,793934/10000000,12991631/10000000,?_⟩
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
