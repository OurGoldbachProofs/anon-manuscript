import CondensedApex.UpperTriple

noncomputable section
namespace CondensedApex.Roll
open CondensedFrontier.Price
set_option maxRecDepth 5000

lemma chart0 {U : ℝ} (hl : 1840/100000 ≤ U) (hr : U ≤ 2000/100000) : Chart U := by
  refine ⟨968597/1000000,935014/1000000,979289/1000000,182564/1000000,8575850/10000000,
    179/1000,1268889/10000000,1778448/1000000,61824/10000000,186651/100000,1840/100000,2000/100000,96321733/100000000,96002234/100000000,hl,hr,?_⟩
  constructor
  · constructor <;> norm_num [tariff,bonus,charge,base,line,slope3]
  · norm_num
  · norm_num
  · norm_num [test,saving3,tariff,bonus,charge,base,line,slope3]
  all_goals
    norm_num [face,contact,shape,CondensedFrontier.Price.slope,vertex,lower,tax,
      test,saving3,tariff,bonus,charge,base,line,slope3]

lemma chart1 {U : ℝ} (hl : 2000/100000 ≤ U) (hr : U ≤ 2200/100000) : Chart U := by
  refine ⟨965765/1000000,928914/1000000,977444/1000000,198458/1000000,8567885/10000000,
    178/1000,1260387/10000000,1758586/1000000,74767/10000000,185827/100000,2000/100000,2200/100000,96002234/100000000,95602987/100000000,hl,hr,?_⟩
  constructor
  · constructor <;> norm_num [tariff,bonus,charge,base,line,slope3]
  · norm_num
  · norm_num
  · norm_num [test,saving3,tariff,bonus,charge,base,line,slope3]
  all_goals
    norm_num [face,contact,shape,CondensedFrontier.Price.slope,vertex,lower,tax,
      test,saving3,tariff,bonus,charge,base,line,slope3]

lemma chart2 {U : ℝ} (hl : 2200/100000 ≤ U) (hr : U ≤ 2450/100000) : Chart U := by
  refine ⟨962358/1000000,921516/1000000,975230/1000000,217456/1000000,8558329/10000000,
    177/1000,1251895/10000000,1733978/1000000,91009/10000000,184560/100000,2200/100000,2450/100000,95602987/100000000,95104148/100000000,hl,hr,?_⟩
  constructor
  · constructor <;> norm_num [tariff,bonus,charge,base,line,slope3]
  · norm_num
  · norm_num
  · norm_num [test,saving3,tariff,bonus,charge,base,line,slope3]
  all_goals
    norm_num [face,contact,shape,CondensedFrontier.Price.slope,vertex,lower,tax,
      test,saving3,tariff,bonus,charge,base,line,slope3]

lemma chart3 {U : ℝ} (hl : 2450/100000 ≤ U) (hr : U ≤ 2700/100000) : Chart U := by
  refine ⟨958179/1000000,912349/1000000,972521/1000000,240579/1000000,8546644/10000000,
    176/1000,1243412/10000000,1706913/1000000,110901/10000000,183132/100000,2450/100000,2700/100000,95104148/100000000,94605583/100000000,hl,hr,?_⟩
  constructor
  · constructor <;> norm_num [tariff,bonus,charge,base,line,slope3]
  · norm_num
  · norm_num
  · norm_num [test,saving3,tariff,bonus,charge,base,line,slope3]
  all_goals
    norm_num [face,contact,shape,CondensedFrontier.Price.slope,vertex,lower,tax,
      test,saving3,tariff,bonus,charge,base,line,slope3]

lemma chart4 {U : ℝ} (hl : 2700/100000 ≤ U) (hr : U ≤ 2950/100000) : Chart U := by
  refine ⟨954085/1000000,903267/1000000,969876/1000000,263032/1000000,8535241/10000000,
    175/1000,1234939/10000000,1680148/1000000,132581/10000000,181698/100000,2700/100000,2950/100000,94605583/100000000,94107323/100000000,hl,hr,?_⟩
  constructor
  · constructor <;> norm_num [tariff,bonus,charge,base,line,slope3]
  · norm_num
  · norm_num
  · norm_num [test,saving3,tariff,bonus,charge,base,line,slope3]
  all_goals
    norm_num [face,contact,shape,CondensedFrontier.Price.slope,vertex,lower,tax,
      test,saving3,tariff,bonus,charge,base,line,slope3]

lemma chart5 {U : ℝ} (hl : 2950/100000 ≤ U) (hr : U ≤ 3200/100000) : Chart U := by
  refine ⟨950078/1000000,894273/1000000,967294/1000000,284828/1000000,8524116/10000000,
    168/1000,1175902/10000000,1653680/1000000,156005/10000000,180262/100000,2950/100000,3200/100000,94107323/100000000,93609399/100000000,hl,hr,?_⟩
  constructor
  · constructor <;> norm_num [tariff,bonus,charge,base,line,slope3]
  · norm_num
  · norm_num
  · norm_num [test,saving3,tariff,bonus,charge,base,line,slope3]
  all_goals
    norm_num [face,contact,shape,CondensedFrontier.Price.slope,vertex,lower,tax,
      test,saving3,tariff,bonus,charge,base,line,slope3]

lemma chart6 {U : ℝ} (hl : 3200/100000 ≤ U) (hr : U ≤ 3400/100000) : Chart U := by
  refine ⟨946156/1000000,885368/1000000,964776/1000000,305981/1000000,8513268/10000000,
    161/1000,1117354/10000000,1630110/1000000,178632/10000000,178956/100000,3200/100000,3400/100000,93609399/100000000,93211324/100000000,hl,hr,?_⟩
  constructor
  · constructor <;> norm_num [tariff,bonus,charge,base,line,slope3]
  · norm_num
  · norm_num
  · norm_num [test,saving3,tariff,bonus,charge,base,line,slope3]
  all_goals
    norm_num [face,contact,shape,CondensedFrontier.Price.slope,vertex,lower,tax,
      test,saving3,tariff,bonus,charge,base,line,slope3]

lemma chart7 {U : ℝ} (hl : 3400/100000 ≤ U) (hr : U ≤ 3550/100000) : Chart U := by
  refine ⟨943079/1000000,878307/1000000,962806/1000000,322453/1000000,8504784/10000000,
    156/1000,1075844/10000000,1611943/1000000,197163/10000000,177935/100000,3400/100000,3550/100000,93211324/100000000,92912933/100000000,hl,hr,?_⟩
  constructor
  · constructor <;> norm_num [tariff,bonus,charge,base,line,slope3]
  · norm_num
  · norm_num
  · norm_num [test,saving3,tariff,bonus,charge,base,line,slope3]
  all_goals
    norm_num [face,contact,shape,CondensedFrontier.Price.slope,vertex,lower,tax,
      test,saving3,tariff,bonus,charge,base,line,slope3]

lemma chart8 {U : ℝ} (hl : 3550/100000 ≤ U) (hr : U ≤ 3630/100000) : Chart U := by
  refine ⟨940807/1000000,873049/1000000,961354/1000000,334549/1000000,8498533/10000000,
    153/1000,1051065/10000000,1600086/1000000,209791/10000000,177249/100000,3550/100000,3630/100000,92912933/100000000,92753851/100000000,hl,hr,?_⟩
  constructor
  · constructor <;> norm_num [tariff,bonus,charge,base,line,slope3]
  · norm_num
  · norm_num
  · norm_num [test,saving3,tariff,bonus,charge,base,line,slope3]
  all_goals
    norm_num [face,contact,shape,CondensedFrontier.Price.slope,vertex,lower,tax,
      test,saving3,tariff,bonus,charge,base,line,slope3]

lemma chart9 {U : ℝ} (hl : 3630/100000 ≤ U) (hr : U ≤ 3660/100000) : Chart U := by
  refine ⟨939608/1000000,870258/1000000,960588/1000000,340911/1000000,8495239/10000000,
    152/1000,1042827/10000000,1594434/1000000,215946/10000000,176912/100000,3630/100000,3660/100000,92753851/100000000,92694207/100000000,hl,hr,?_⟩
  constructor
  · constructor <;> norm_num [tariff,bonus,charge,base,line,slope3]
  · norm_num
  · norm_num
  · norm_num [test,saving3,tariff,bonus,charge,base,line,slope3]
  all_goals
    norm_num [face,contact,shape,CondensedFrontier.Price.slope,vertex,lower,tax,
      test,saving3,tariff,bonus,charge,base,line,slope3]

theorem chart {U : ℝ} (hl : 184/10000 ≤ U) (hr : U ≤ 366/10000) : Chart U := by
  rcases le_total U (2000/100000) with hz|ha0
  · exact chart0 (by linarith only [hl]) hz
  rcases le_total U (2200/100000) with hz|ha1
  · exact chart1 ha0 hz
  rcases le_total U (2450/100000) with hz|ha2
  · exact chart2 ha1 hz
  rcases le_total U (2700/100000) with hz|ha3
  · exact chart3 ha2 hz
  rcases le_total U (2950/100000) with hz|ha4
  · exact chart4 ha3 hz
  rcases le_total U (3200/100000) with hz|ha5
  · exact chart5 ha4 hz
  rcases le_total U (3400/100000) with hz|ha6
  · exact chart6 ha5 hz
  rcases le_total U (3550/100000) with hz|ha7
  · exact chart7 ha6 hz
  rcases le_total U (3630/100000) with hz|ha8
  · exact chart8 ha7 hz
  exact chart9 ha8 (by linarith only [hr])

end CondensedApex.Roll
