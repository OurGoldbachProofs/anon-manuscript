import CondensedCrown.UpperPlan

noncomputable section
namespace CondensedCrown.Cut
open CondensedApex.Roll (line slope3 base bonus)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000

lemma bandSeven0 {w : ℝ} (hl : 640000/10000000 ≤ w)
    (hr : w ≤ 1300000/10000000) : SevenBand w := by
  refine ⟨⟨640000/10000000,1300000/10000000,2056095/10000000,1189/1000000,2370000/10000000,1777043/10000000⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],
    1064808/10000000,794146/10000000,12991413/10000000,?_⟩
  constructor
  · constructor
    · norm_num
    · norm_num
    · norm_num [Rate.gain,sparse,sevenRate]
    · norm_num [highGain,lowGain,weight,sparse,sevenRate,columnFee,allowed,safe]
    · constructor
      · refine ⟨2236673/10000000,9583015/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          sparse,sevenRate,columnFee,allowed,safe]
      · refine ⟨2056095/10000000,9595162/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          sparse,sevenRate,columnFee,allowed,safe]
    · constructor
      · refine ⟨4031270/10000000,9164737/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          sparse,sevenRate,columnFee,allowed,safe]
      · refine ⟨3865746/10000000,9178898/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          sparse,sevenRate,columnFee,allowed,safe]
  all_goals norm_num [SlopeOK,affordable,sevenRate,safe]

end CondensedCrown.Cut
