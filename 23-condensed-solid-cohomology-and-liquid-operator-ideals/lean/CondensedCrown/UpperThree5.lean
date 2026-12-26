import CondensedCrown.UpperPlan

noncomputable section
namespace CondensedCrown.Cut
open CondensedApex.Roll (line slope3 base bonus)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000

lemma bandThree5 {w : ℝ} (hl : 4000000/100000000 ≤ w)
    (hr : w ≤ 4500000/100000000) : ThreeBand w := by
  refine ⟨⟨1200000/10000000,1350000/10000000,3621587/10000000,1189/1000000-22195/100000*(1200000/10000000/3)^2,1710000/10000000,1201144/10000000⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],
    ⟨9305351/10000000,8487836/10000000,9548222/10000000,7514416/10000000,1210000/10000000,8522987/10000000⟩,?_⟩
  constructor
  · constructor
    · norm_num
    · norm_num
    · norm_num [Rate.gain,dense,slope3,line]
    · norm_num [highGain,lowGain,weight,dense,slope3,line,columnFee,allowed,safe]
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
    · constructor
      · refine ⟨4148569/10000000,9133400/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
      · refine ⟨3984146/10000000,9147739/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
  · constructor <;> norm_num [Ballot.reward,Ballot.deduct,bonus,base,slope3,line,safe,affordable]
  all_goals norm_num

end CondensedCrown.Cut
