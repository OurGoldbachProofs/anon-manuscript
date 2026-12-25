import CondensedDeep.IdentityFlags
import CondensedDeep.IdentityRead

set_option maxHeartbeats 2000000
noncomputable section
open Module Finset CondensedAnalytic.OperatorIdeals.C3
open CondensedDeep CondensedDeep.Grass CondensedDeep.Descent CondensedDeep.Newton
open scoped Classical
namespace CondensedDeepExt.C3Flag

/-- Signed coefficients for every rank test, certified by transfers between dimensions. -/
def Transfers (q r : ℕ) (c d : ℕ → ℕ → ℝ) : Prop :=
  ∀ l ≤ r, ∀ t ≤ l, c l t - (if l = r ∧ t = r then 1 else 0) =
    (∑ k ∈ range l, d l k * flag q l k t) -
      ∑ j ∈ Ioc l r, d j l * (flag q (2*r) (2*l-t) j / flag q (2*r) l j)

lemma triangle (r : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ l ∈ range (r+1), ∑ k ∈ range l, f l k) =
      ∑ k ∈ range (r+1), ∑ l ∈ Ioc k r, f l k := by
  have row (l : ℕ) (hl : l ∈ range (r+1)) :
      (∑ k ∈ range l, f l k) = ∑ k ∈ range (r+1), if k < l then f l k else 0 := by
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_range,mem_filter] at *
    omega
  rw [sum_congr rfl row, sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_filter]
  congr 1
  ext l
  simp only [mem_filter,mem_range,mem_Ioc]
  omega

variable {q r l k : ℕ} [Fact q.Prime] {V ι : Type} [AddCommGroup V]
    [Module (ZMod q) V] [Fintype V]

/-- The normalized lower test in the incidence relation, including the case of value zero. -/
theorem transfer (A : ι → ι → Module.End (ZMod q) V) (hq : 3 ≤ q)
    (hd : finrank (ZMod q) V = 2*r) (hl : l ≤ r) (hk : k < l) :
    mean (test A) l (flag q l k) = mean (test A) k
      (fun t => flag q (2*r) (2*k-t) l / flag q (2*r) k l) := by
  have hu : l ≤ 2*r := by omega
  have hp : 2 ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  have hz := (flag_positive hp hk.le hu).ne'
  funext i j
  apply mul_right_cancel₀ hz
  rw [mean,mean,mul_assoc,mul_assoc,sum_mul,sum_mul]
  simp_rw [fun t => flag_chain hq hk.le hu t,fun a : ℝ => div_mul_cancel₀ a hz]
  rw [← div_eq_inv_mul,← div_eq_inv_mul,div_eq_div_iff (spaces_pos hq hd hu).ne'
    (spaces_pos hq hd (hk.le.trans hu)).ne',mul_comm, mul_comm _ (Fintype.card (Spaces q V l):ℝ)]
  refine (incidence_equation hq hd (hk.le.trans hu) l (A i j)).trans ?_
  congr 1
  apply sum_congr rfl
  intro W _
  change flag q (2*r) (k+(k-test A k W i j)) l = _
  rw [show k+(k-test A k W i j) = 2*k-test A k W i j by have := test_le A k W i j; omega]

variable {c d : ℕ → ℕ → ℝ} (A : ι → ι → Module.End (ZMod q) V)

lemma weighted_mean (l : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (i j : ι) :
    mean (test A) l (fun t => ∑ k ∈ s, w k * f k t) i j =
      ∑ k ∈ s, w k * mean (test A) l (f k) i j := by
  unfold mean
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [← mul_sum,mul_left_comm]

lemma balance (hq : 3 ≤ q) (hd : finrank (ZMod q) V = 2*r)
    (h : Transfers q r c d) (hl : l ≤ r) (i j : ι) :
    mean (test A) l (c l) i j -
      (if l = r then mean (test A) r (fun t => if t = r then 1 else 0) i j else 0) =
    (∑ k ∈ range l, d l k * mean (test A) l (flag q l k) i j) -
      ∑ m ∈ Ioc l r, d m l * mean (test A) m (flag q m l) i j := by
  let f (m t : ℕ) := flag q (2*r) (2*l-t) m / flag q (2*r) l m
  have hu (m : ℕ) (hm : m ∈ Ioc l r) :
      d m l * mean (test A) m (flag q m l) i j =
        d m l * mean (test A) l (f m) i j := by
    rw [transfer A hq hd (mem_Ioc.mp hm).2 (mem_Ioc.mp hm).1]
  have he : (if l = r then mean (test A) r (fun t => if t = r then 1 else 0) i j else 0) =
      mean (test A) l (fun t => if l = r ∧ t = r then 1 else 0) i j := by
    by_cases h' : l = r
    · simp [h']
    simp [h',mean]
  rw [he,sum_congr rfl hu,← weighted_mean,← weighted_mean]
  unfold mean
  rw [← mul_sub,← mul_sub,← sum_sub_distrib,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun U _ => h l hl _ (test_le A l U i j)

/-- Every oriented edge between layers contributes with opposite signs at its two ends. -/
theorem combine (hq : 3 ≤ q) (hd : finrank (ZMod q) V = 2*r) (h : Transfers q r c d) :
    (fun i j => ∑ l ∈ range (r+1), mean (test A) l (c l) i j) =
      (fun i j => ((invariantSpaces r (A i j)).card:ℝ) / Fintype.card (Spaces q V r)) := by
  rw [← mean_collision A r]
  funext i j
  have hs := sum_congr (s₁ := range (r+1)) rfl
    (fun l hl => balance A hq hd h (Nat.le_of_lt_succ (mem_range.mp hl)) i j)
  rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq', ite_eq_left (mem_range.mpr (Nat.lt_succ_self r)),
    triangle r (fun m k => d m k * mean (test A) m (flag q m k) i j), sub_self] at hs
  exact sub_eq_zero.mp hs

end CondensedDeepExt.C3Flag
