import CondensedDeepExt.C3RankLaw
import CondensedDeepExt.C3Mobius

noncomputable section
open Polynomial Finset CondensedDeep.Grass
namespace CondensedDeepExt.C3Witness
open C3Mobius C3RankLaw

def z (q l t : ℕ) : ℝ := ∑ j ∈ range 32, μ q 31 j *
  ∑ d ∈ range (l+1), prob q l j d * prob q d (72-l) (l-t)

variable {q d l k : ℕ}

lemma geometric_eval (hq : 11 ≤ q) (d j : ℕ) :
    (differences q d).eval (((q:ℝ)⁻¹)^j) = framePrice q j d * (((q:ℝ)⁻¹)^j)^d := by
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [differences,eval_prod,framePrice,
    show (((q:ℝ)⁻¹)^j)^d = ∏ _ ∈ range d, ((q:ℝ)⁻¹)^j by simp,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [eval_sub,eval_one,eval_mul,eval_C,eval_X,sub_mul,inv_pow,mul_inv_cancel₀ (by positivity)]

def rankPoly (q l d : ℕ) : Polynomial ℝ :=
  C (framePrice q l d / framePrice q d d) * (X^(l-d) * differences q d)

lemma rank_degree (hd : d ≤ l) : (rankPoly q l d).natDegree ≤ l := by
  unfold rankPoly
  refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
  exact (Nat.add_le_add (natDegree_X_pow_le _) (degree_le q d)).trans_eq (Nat.sub_add_cancel hd)

lemma rank_eval (hq : 11 ≤ q) (hd : d ≤ l) (j : ℕ) :
    prob q l j d = (rankPoly q l d).eval (((q:ℝ)⁻¹)^j) := by
  rw [rankPoly,eval_mul,eval_C,eval_mul,eval_pow,eval_X,geometric_eval hq,
    mul_left_comm _ (framePrice q j d),← pow_add,Nat.sub_add_cancel hd,← pow_mul,
    mul_comm j l,inv_pow,prob]
  ring

theorem rank_annihilate (hq : 11 ≤ q) (hd : d ≤ l) (hl : l < k) :
    ∑ j ∈ range (k+1), μ q k j * prob q l j d = 0 :=
  annihilate hq ((rank_degree hd).trans_lt hl) (fun j _ => rank_eval hq hd j)

/-- A rank mixture with arbitrary terminal weights is killed before the threshold. -/
theorem mixture_zero (hq : 11 ≤ q) (hl : l < k) (f : ℕ → ℝ) :
    ∑ j ∈ range (k+1), μ q k j * ∑ d ∈ range (l+1), prob q l j d * f d = 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun d hd => ?_
  simp_rw [← mul_assoc]
  rw [← sum_mul, rank_annihilate hq (Nat.le_of_lt_succ (mem_range.mp hd)) hl, zero_mul]

theorem z_zero (hq : 11 ≤ q) (hl : l < 31) (t : ℕ) : z q l t = 0 :=
  mixture_zero hq hl (fun d => prob q d (72-l) (l-t))

end CondensedDeepExt.C3Witness
