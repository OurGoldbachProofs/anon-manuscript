import CondensedCrown.UpperPlan

noncomputable section
namespace CondensedCrown.Cut
open CondensedApex.Roll (line slope3 base bonus)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000

lemma bandThree8 {w : ℝ} (hl : 1510000/10000000/3 ≤ w)
    (hr : w ≤ 5180000/100000000) : ThreeBand w := by
  refine ⟨⟨1510000/10000000,1554000/10000000,4347151/10000000,1189/1000000-22195/100000*(1510000/10000000/3)^2,1650000/10000000,1150749/10000000⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],
    ⟨9190389/10000000,8205608/10000000,9475777/10000000,7470741/10000000,1250000/10000000,8385510/10000000⟩,?_⟩
  constructor
  · constructor
    · norm_num
    · norm_num
    · norm_num [Rate.gain,dense,slope3,line]
    · norm_num [highGain,lowGain,weight,dense,slope3,line,columnFee,allowed,safe]
    · constructor
      · refine ⟨4508085/10000000,9033319/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
      · refine ⟨4347151/10000000,9048258/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
    · constructor
      · refine ⟨4602848/10000000,9005839/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
      · refine ⟨4442864/10000000,9020951/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
  · constructor <;> norm_num [Ballot.reward,Ballot.deduct,bonus,base,slope3,line,safe,affordable]
  all_goals norm_num

end CondensedCrown.Cut
