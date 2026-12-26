import CondensedZenith.FakeRank
import CondensedZenith.DirectMatrix

noncomputable section
open Finset Module Matrix CondensedZenith.Fake CondensedDeep.Grass
open scoped Classical
namespace CondensedCrown.Shell

variable {I : Type} [Fintype I] {D c t : ℝ} {P A T : Matrix I I ℝ}

def mass (P : Matrix I I ℝ) (a : ℝ) := ∑ i, ∑ j, |P i j| ^ a

lemma trace_holder (P E : Matrix I I ℝ) :
    |(P*E).trace| ≤ (mass P (7/4))^(4/7:ℝ) * (mass E (7/3))^(3/7:ℝ) := by
  have hp : Real.HolderConjugate (7/4) (7/3) := by constructor <;> norm_num
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg (univ : Finset (I × I))
    (f := fun i => |P i.1 i.2|) (g := fun i => |E i.2 i.1|) hp
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
  simp only [Fintype.sum_prod_type,show (1:ℝ)/(7/4) = 4/7 by norm_num,
    show (1:ℝ)/(7/3) = 3/7 by norm_num] at hh
  refine le_trans ?_ (hh.trans_eq ?_)
  · rw [Matrix.trace]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [diag_apply,Matrix.mul_apply]
    simpa only [abs_mul] using abs_sum_le_sum_abs (fun j => P i j * E j i) univ
  unfold mass
  congr 2
  exact sum_comm

lemma amplification (ht : Pᵀ = P) (hi : P * P = t • P) (h : 0 < t)
    (E : Matrix I I ℝ) : energy (P*E) ≤ t^2 * energy E := by
  have hs : (t⁻¹ • P)ᵀ = t⁻¹ • P := by rw [transpose_smul,ht]
  have hh : (t⁻¹ • P) * (t⁻¹ • P) = t⁻¹ • P := by
    rw [smul_mul_assoc,mul_smul_comm,hi,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ h.ne',mul_one]
  have he := contract _ E hs hh
  rw [smul_mul_assoc,energy,transpose_smul,smul_mul_assoc,mul_smul_comm,trace_smul,
    trace_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_two,inv_pow,inv_mul_le_iff₀
      (by positivity : 0 < t^2)] at he
  exact he

theorem obstruction (ht : Pᵀ = P) (hi : P * P = t • P) (hp : P.trace = Fintype.card I)
    (hw : P*A = c • P) (h : 0 < t) (hd : t ≤ D)
    (hs : |c| * Fintype.card I / 2 ≤ |(P*T).trace|) :
    (|c| * Fintype.card I / 2)^2 ≤
      T.rank * (2*(c^2 * (D * Fintype.card I) + D^2 * energy (T-A))) := by
  have hz : energy (P*A) ≤ c^2 * (D * Fintype.card I) := by
    rw [hw,energy,transpose_smul,ht,smul_mul_assoc,mul_smul_comm,hi,
      trace_smul,trace_smul,trace_smul,hp,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity)) (sq_nonneg c)
  have hh := energy_add (P*A) (P*(T-A))
  rw [Matrix.mul_sub,add_sub_cancel] at hh
  have he := amplification ht hi h (T-A)
  rw [Matrix.mul_sub] at he
  have hx := he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.le hd 2)
    (energy_nonneg (T-A)))
  have hu := pow_le_pow_left₀ (by positivity) hs 2
  rw [sq_abs] at hu
  exact (hu.trans (trace_rank_bound _)).trans (mul_le_mul
    (by exact_mod_cast Matrix.rank_mul_le_right P T)
    (hh.trans (mul_le_mul_of_nonneg_left (add_le_add hz hx) (by norm_num)))
    (energy_nonneg _) (by positivity))

end CondensedCrown.Shell
