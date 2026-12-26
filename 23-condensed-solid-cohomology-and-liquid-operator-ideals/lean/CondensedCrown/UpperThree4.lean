import CondensedCrown.UpperPlan

noncomputable section
namespace CondensedCrown.Cut
open CondensedApex.Roll (line slope3 base bonus)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000

lemma bandThree4 {w : ℝ} (hl : 3500000/100000000 ≤ w)
    (hr : w ≤ 4000000/100000000) : ThreeBand w := by
  refine ⟨⟨1050000/10000000,1200000/10000000,3236262/10000000,1189/1000000-22195/100000*(1050000/10000000/3)^2,1730000/10000000,1218022/10000000⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],
    ⟨9376462/10000000,8656704/10000000,9593380/10000000,7552741/10000000,1180000/10000000,8630650/10000000⟩,?_⟩
  constructor
  · constructor
    · norm_num
    · norm_num
    · norm_num [Rate.gain,dense,slope3,line]
    · norm_num [highGain,lowGain,weight,dense,slope3,line,columnFee,allowed,safe]
    · constructor
      · refine ⟨3407367/10000000,9322031/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
      · refine ⟨3236262/10000000,9335361/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
    · constructor
      · refine ⟨3789327/10000000,9227523/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
      · refine ⟨3621587/10000000,9241340/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
  · constructor <;> norm_num [Ballot.reward,Ballot.deduct,bonus,base,slope3,line,safe,affordable]
  all_goals norm_num

end CondensedCrown.Cut
