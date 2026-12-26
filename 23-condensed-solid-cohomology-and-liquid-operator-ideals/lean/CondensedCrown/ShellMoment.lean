import CondensedCrown.ShellWeight
import CondensedCrown.ShellSums

noncomputable section
open Finset Module Matrix CondensedZenith.Fake CondensedDeep.Grass
open scoped Classical
namespace CondensedCrown.Shell

variable {q l b : ℕ} [Fact q.Prime] {U Y : Type}
    [AddCommGroup U] [Module (ZMod q) U] [Fintype U]
    [AddCommGroup Y] [Module (ZMod q) Y] [Fintype Y]
variable [Fintype (U →ₗ[ZMod q] Y)]

variable (hq : 5 ≤ q) (hu : finrank (ZMod q) U = l)
    (hy : finrank (ZMod q) Y = b) (hs : 4*l ≤ 3*b)

def normCap (l : ℕ) : ℝ := ((l:ℝ)+1)*2

omit [Fintype Y] [Fintype (U →ₗ[ZMod q] Y)] in
lemma size_le (hu : finrank (ZMod q) U = l) (A : U →ₗ[ZMod q] Y) : height A ≤ l := by
  have ht := A.finrank_range_add_finrank_ker
  unfold height
  omega

include hq hu hy hs

lemma cells {r : ℕ} (hr : r ≤ l) :
    ((univ.filter fun A : U →ₗ[ZMod q] Y => height A = r).card:ℝ) ≤
      2 * (q:ℝ)^((r:ℝ)*(l+(b:ℝ)-r)) := by
  have hb : l ≤ b := by omega
  have h := rank_deficiency_count (by omega : 3 ≤ q) hu hy hb (Nat.sub_le l r)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
  have hh := Nat.le_trans (Nat.mul_le_mul_right _ (show
      (univ.filter fun A : U →ₗ[ZMod q] Y => height A = r).card ≤
      (univ.filter fun A : U →ₗ[ZMod q] Y => l-r ≤ finrank (ZMod q) A.ker).card from
    card_le_card fun A hA => by
      have h' := (mem_filter.mp hA).2
      have ht := A.finrank_range_add_finrank_ker
      unfold height at h'
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩)) h
  have he : ((univ.filter fun A : U →ₗ[ZMod q] Y => height A = r).card:ℝ) *
      (q:ℝ)^((l-r)*(b-l+(l-r))) ≤ 2 * (q:ℝ)^(l*b) := by exact_mod_cast hh
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  apply le_of_mul_le_mul_right _ (show 0 < (q:ℝ)^((l-r)*(b-l+(l-r))) by positivity)
  refine he.trans_eq ?_
  rw [mul_assoc,← Real.rpow_natCast (q:ℝ) ((l-r)*(b-l+(l-r))),
    ← Real.rpow_add hp,← Real.rpow_natCast (q:ℝ) (l*b)]
  congr 2
  push_cast [Nat.cast_sub hr,Nat.cast_sub hb]
  ring

theorem moment_cap :
    (∑ A : U →ₗ[ZMod q] Y, |valAt b A| ^ ((7:ℝ)/4)) ≤ normCap l := by
  have hp : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have h (A : U →ₗ[ZMod q] Y) : |valAt b A| ^ ((7:ℝ)/4) =
      ∑ r ∈ range (l+1), if height A = r then |weight q b r| ^ ((7:ℝ)/4) else 0 := by
    rw [sum_eq_single (height A)]
    · simp [valAt]
    · intro i _ hi; simp [Ne.symm hi]
    exact fun ht => False.elim (ht (mem_range.mpr (Nat.lt_succ_of_le (size_le hu A))))
  simp_rw [h]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => (2:ℝ)) fun r hr => ?_).trans_eq
    (by simp [normCap])
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hr' : r ≤ l := Nat.le_of_lt_succ (mem_range.mp hr)
  refine (mul_le_mul (cells hq hu hy hs hr')
    (Real.rpow_le_rpow (abs_nonneg _) (bounds hq (by omega : r ≤ b)).2 (by norm_num))
    (by positivity) (by positivity)).trans ?_
  rw [mul_assoc,← Real.rpow_mul (by positivity),← Real.rpow_add (by linarith : 0 < (q:ℝ))]
  exact mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos hp.le (decay hs))

theorem square_cap :
    ∑ A : U →ₗ[ZMod q] Y, valAt b A * valAt b A ≤ normCap l := by
  refine le_trans (sum_le_sum ?_) (moment_cap hq hu hy hs)
  intro A _
  have ht : |valAt b A| ≤ 1 := by
    have ha := size_le hu A
    refine (bounds hq (show height A ≤ b by omega)).2.trans ?_
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · exact_mod_cast (show 1 ≤ q by omega)
    unfold rate
    have h : (height A:ℝ) ≤ b := by exact_mod_cast (show height A ≤ b by omega)
    nlinarith
  rw [← pow_two,← sq_abs,← Real.rpow_natCast |valAt b A| 2] 
  have hpos : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have h' : 0 < gain q b (height A) := by unfold gain; positivity
  exact Real.rpow_le_rpow_of_exponent_ge
    (h'.trans_le (bounds hq (show height A ≤ b by have := size_le hu A; omega)).1) ht (by norm_num)

end CondensedCrown.Shell
