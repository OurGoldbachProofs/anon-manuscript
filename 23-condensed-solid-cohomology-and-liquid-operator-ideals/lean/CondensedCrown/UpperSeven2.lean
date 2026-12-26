import CondensedCrown.UpperPlan

noncomputable section
namespace CondensedCrown.Cut
open CondensedApex.Roll (line slope3 base bonus)
open CondensedApex.Scale (SlopeOK)

set_option maxRecDepth 5000

lemma bandSeven2 {w : ℝ} (hl : 1490000/10000000 ≤ w)
    (hr : w ≤ 1596000/10000000) : SevenBand w := by
  refine ⟨⟨1490000/10000000,1596000/10000000,4303067/10000000,1189/1000000,2140000/10000000,1572159/10000000⟩,
    by dsimp; linarith only [hl],by dsimp; linarith only [hr],
    1092193/10000000,809092/10000000,12702796/10000000,?_⟩
  constructor
  · constructor
    · norm_num
    · norm_num
    · norm_num [Rate.gain,sparse,sevenRate]
    · norm_num [highGain,lowGain,weight,sparse,sevenRate,columnFee,allowed,safe]
    · constructor
      · refine ⟨4464436/10000000,9045815/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          sparse,sevenRate,columnFee,allowed,safe]
      · refine ⟨4303067/10000000,9060677/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          sparse,sevenRate,columnFee,allowed,safe]
    · constructor
      · refine ⟨4691699/10000000,8979620/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          sparse,sevenRate,columnFee,allowed,safe]
      · refine ⟨4532620/10000000,8994901/10000000,?_⟩
        refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
        · norm_num [Contact,curve,velocity,noise]
        all_goals norm_num [Band.test,target,proceeds,highGain,lowGain,weight,Rate.gain,Rate.net,
          sparse,sevenRate,columnFee,allowed,safe]
  all_goals norm_num [SlopeOK,affordable,sevenRate,safe]

end CondensedCrown.Cut
