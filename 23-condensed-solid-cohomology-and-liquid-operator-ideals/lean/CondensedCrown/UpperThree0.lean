import CondensedCrown.UpperPlan

noncomputable section
namespace CondensedCrown.Cut
open CondensedApex.Roll (line slope3 base bonus)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000

lemma bandThree0 {w : ℝ} (hl : 2280000/100000000 ≤ w)
    (hr : w ≤ 2500000/100000000) : ThreeBand w := by
  refine ⟨⟨684000/10000000,750000/10000000,2192242/10000000,1189/1000000-22195/100000*(684000/10000000/3)^2,1770000/10000000,1251895/10000000⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],
    ⟨9586264/10000000,9133352/10000000,9728104/10000000,7628279/10000000,1120000/10000000,8858812/10000000⟩,?_⟩
  constructor
  · constructor
    · norm_num
    · norm_num
    · norm_num [Rate.gain,dense,slope3,line]
    · norm_num [highGain,lowGain,weight,dense,slope3,line,columnFee,allowed,safe]
    · constructor
      · refine ⟨2371782/10000000,9554787/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
      · refine ⟨2192242/10000000,9567052/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
    · constructor
      · refine ⟨2570015/10000000,9512552/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
      · refine ⟨2392020/10000000,9524998/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          dense,slope3,line,columnFee,allowed,safe]
  · constructor <;> norm_num [Ballot.reward,Ballot.deduct,bonus,base,slope3,line,safe,affordable]
  all_goals norm_num

end CondensedCrown.Cut
