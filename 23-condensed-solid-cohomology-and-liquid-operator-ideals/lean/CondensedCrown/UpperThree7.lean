import CondensedCrown.UpperPlan

noncomputable section
namespace CondensedCrown.Cut
open CondensedApex.Roll (line slope3 base bonus)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000

lemma bandThree7 {w : ℝ} (hl : 1450000/10000000/3 ≤ w)
    (hr : w ≤ 1510000/10000000/3) : ThreeBand w := by
  refine ⟨⟨1450000/10000000,1510000/10000000,4213807/10000000,1189/1000000-22195/100000*(1450000/10000000/3)^2,1660000/10000000,1159123/10000000⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],
    ⟨9212839/10000000,8261687/10000000,9489870/10000000,7482600/10000000,1240000/10000000,8419255/10000000⟩,?_⟩
  constructor
  · constructor
    · norm_num
    · norm_num
    · norm_num [Rate.gain,dense,slope3,line]
    · norm_num [highGain,lowGain,weight,dense,slope3,line,columnFee,allowed,safe]
    · constructor
      · refine ⟨4376045/10000000,9070818/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
      · refine ⟨4213807/10000000,9085527/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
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
  · constructor <;> norm_num [Ballot.reward,Ballot.deduct,bonus,base,slope3,line,safe,affordable]
  all_goals norm_num

end CondensedCrown.Cut
