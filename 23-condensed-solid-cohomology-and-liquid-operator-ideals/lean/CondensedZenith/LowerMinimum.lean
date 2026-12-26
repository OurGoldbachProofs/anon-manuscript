import CondensedZenith.LowerWindow

/-! Compact representatives for the full real four-term problem. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
open Finset

abbrev Family := I → Vec
abbrev Pairs := Family × Family

def compactBox : Set Family :=
  Set.Icc (fun _ _ => -1000) (fun _ _ => 1000)

def domain : Set Pairs :=
  (compactBox ×ˢ compactBox) ∩ {a : Pairs | frame a.1 a.2}

lemma compactDomain : IsCompact domain := by
  have hb : IsCompact compactBox := isCompact_Icc
  apply (hb.prod hb).inter_right
  unfold frame
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ continuous_const
  fun_prop

lemma objective : Continuous (fun z : Pairs => claim z.1 z.2) := by
  unfold claim
  apply continuous_finsetSum
  intro i _
  unfold root
  apply Continuous.rpow_const _ (fun _ => Or.inr (by norm_num))
  simp only [bill,mass_rank,lengthV,lift]
  fun_prop

lemma lengthBound (x : Vec) : (3/4)*lengthV x ≤ lengthV (lift x) := by
  unfold lengthV
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h : 3/4 ≤ wt i := by fin_cases i <;> norm_num [wt,rad]
  rw [lift,abs_mul,abs_of_pos (wtPos _)]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

lemma shortLengths {x y : Family} (hc : claim x y ≤ capRoot) (i : I) :
    lengthV (x i) * lengthV (y i) ≤ 1000 := by
  have hn (j : I) : 0 ≤ bill (x j) (y j) := mass_nn _
  have hh : root (bill (x i) (y i)) ≤ capRoot :=
    (single_le_sum (f := fun j => root (bill (x j) (y j)))
      (fun j _ => root_nn (hn j)) (mem_univ i)).trans hc
  have hu := pow_le_pow_left₀ (root_nn (hn i)) hh 3
  rw [root_cube (hn i),bill,mass_rank] at hu
  have hb := mul_le_mul (lengthBound (x i)) (lengthBound (y i))
    (mul_nonneg (by norm_num) (length_nn _)) (length_nn _)
  unfold capRoot at hu
  linarith only [hu,hb]

lemma inBox (x : Family) (h : ∀ i j, |x i j| ≤ 1000) : x ∈ compactBox :=
  ⟨fun i j => (abs_le.mp (h i j)).1,fun i j => (abs_le.mp (h i j)).2⟩

theorem representative {x y : Family} (h : frame x y) (hc : claim x y ≤ capRoot) :
    ∃ z ∈ domain, claim z.1 z.2 = claim x y := by
  let l (i : I) := lengthV (x i)
  have hp (i : I) : 0 < l i := by
    have ht := trace_bound (trace_four h i)
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0:ℝ)<4) ht) (length_nn _)
  let u (i j : I) := x i j / l i
  let v (i j : I) := l i*y i j
  have same (i j k : I) : u i j * v i k = x i j * y i k := by
    unfold u v
    rw [← mul_assoc,div_mul_cancel₀ _ (hp i).ne']
  refine ⟨(u,v),⟨⟨inBox u ?_,inBox v ?_⟩,?_⟩,?_⟩
  · intro i j
    unfold u; rw [abs_div,abs_of_pos (hp _)]
    exact ((div_le_one (hp i)).mpr (length_coord _ _)).trans (by norm_num)
  · intro i j
    unfold v; rw [abs_mul,abs_of_pos (hp _)]
    exact (mul_le_mul_of_nonneg_left (length_coord _ _) (hp _).le).trans (shortLengths hc i)
  · intro i j
    exact (sum_congr rfl fun k _ => same k i j).trans (h i j)
  refine sum_congr rfl fun i _ => congrArg root ?_
  change bill (u i) (v i) = bill (x i) (y i)
  rw [priceExpansion,priceExpansion]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [← abs_mul,← abs_mul,same]

theorem minimum :
    ∃ x y : Family, frame x y ∧ claim x y ≤ ceiling ∧
      ∀ u v : Family, frame u v → claim x y ≤ claim u v := by
  obtain ⟨w,hw,he⟩ := representative exhibit
    (exampleBound.trans (by norm_num [ceiling,capRoot]))
  obtain ⟨z,hz,hmin⟩ := compactDomain.exists_isMinOn ⟨w,hw⟩ objective.continuousOn
  have hu := ((hmin hw).trans_eq he).trans exampleBound
  refine ⟨z.1,z.2,hz.2,hu,?_⟩
  intro x y hf
  rcases le_total (claim x y) capRoot with hc|hc
  · obtain ⟨a,ha,hb⟩ := representative hf hc
    exact (hmin ha).trans_eq hb
  exact hu.trans ((by norm_num [ceiling,capRoot] : ceiling ≤ capRoot).trans hc)

end CondensedZenith.Anisotropic
