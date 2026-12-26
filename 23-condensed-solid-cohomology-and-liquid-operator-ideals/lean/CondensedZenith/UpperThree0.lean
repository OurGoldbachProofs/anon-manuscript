import CondensedZenith.UpperPlan

noncomputable section
namespace CondensedZenith.Cost
open CondensedFrontier.Price (shape)
open CondensedApex.Roll (contact tax Triple base bonus line tariff slope3 charge)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

lemma bandThree0 {u : ℝ} (hl : 1900/100000 ≤ u) (hr : u ≤ 2250/100000) :
    ThreeBand u := by
  refine ⟨⟨5700/100000,6750/100000,1761352/1000000,72695/10000000,185299/100000,96201911/100000000,95503199/100000000,182101/1000000,1142/1000000,220/1000,1625201/10000000,7998581/10000000000,0/100⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],963630/1000000,935190/1000000,979343/1000000,8577308/10000000,68712/100000,?_⟩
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
