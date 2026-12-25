import CondensedDeepExt.C3TailDyadic

noncomputable section
open Module Finset
open CondensedAnalytic.OperatorIdeals CondensedAnalytic.OperatorIdeals.C3
open CondensedDeep CondensedDeep.Grass
namespace CondensedDeepExt.C3Tail

/-- Length of the dyadic decomposition, chosen to work also for the
simultaneous sparse mask lemma. -/
def depth (q d : ℕ) := (Nat.log 2 q + 1)*(2*d)+103

lemma depth_lt (q d : ℕ) : (q^d)^2 * 3^64 < 2 ^ depth q d := by
  rw [depth,pow_add,pow_mul]
  refine (Nat.mul_le_mul_right _ (show (q ^ d)^2 ≤ (2 ^ (Nat.log 2 q + 1)) ^ (2*d)
    from ?_)).trans_lt (Nat.mul_lt_mul_of_pos_left (by decide) (by positivity))
  rw [mul_comm 2 d,pow_mul]
  exact Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le d) _


def digits (q : ℕ) : ℝ := Nat.log 2 q + 1

lemma digits_ge (q : ℕ) : 1 ≤ digits q := by
  unfold digits
  exact le_add_of_nonneg_left (by positivity)

lemma depth_estimate (q d : ℕ) :
    ((depth q d:ℝ)+1) ≤ (2*(d:ℝ)+104) * digits q := by
  unfold depth digits
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 q)]

def reserve (d M : ℕ) (K : ℝ) := 32*(M:ℝ)^2 * ((2*(d:ℝ)+104)^3) * K

lemma reserve_bound {q r w d H M : ℕ} {K : ℝ}
    (hq : 0 < q) (hd : d = r^2+w) (hH : q^(r^2) ≤ H) (hK : 0 ≤ K) :
    32*((↑(M * q^d):ℝ))^2 * ((depth q d:ℝ)+1)^3 * K / H ≤
      reserve d M K * (q:ℝ)^(d+w) * digits q ^ 3 := by
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have h : (q:ℝ)^(r^2) ≤ H := by exact_mod_cast hH
  have he : 0 < (q:ℝ)^(r^2) := by positivity
  have hD := zero_lt_one.trans_le (digits_ge q)
  have hh := depth_estimate q d
  rw [Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ 32*((M:ℝ)*q^d)^2 * ((2*(d:ℝ)+104) * digits q)^3 * K / (q:ℝ)^(r^2) := by gcongr
    _ = _ := by
      rw [div_eq_iff he.ne',hd]
      simp only [pow_add,reserve]
      ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → ι → ℕ}
  {q r w M H : ℕ} {K A : ℝ}

theorem identity_cost (hK : 0 ≤ K) (h : Feedback.supply (1/3) K)
    (hM : 0 < M) (hq : 0 < q) (hn : Fintype.card ι = q^(r^2+w))
    (hH : q^(r^2) ≤ H) (he : ∀ i, C i i = H)
    (hc : ∀ i j, C i j ≤ H) (hs : ∀ j b, ((univ.erase j).filter
      (fun i => b ≤ C i j)).card * b^3 ≤ M * Fintype.card ι)
    (hH' : H ≤ 2*q^(r^2))
    (ha : HalfCost (fun i j => (C i j:ℝ)/H) A) :
    HalfCost (eye (ι := ι)) (2*(A+reserve (r^2+w) M K * (q:ℝ)^(r^2+w+w)*digits q ^ 3)) := by
  have hL : Fintype.card ι ^ 2 * 3^64 < 2 ^ depth q (r^2+w) := by rw [hn]; exact depth_lt _ _
  have hle : q^(r^2) ≤ Fintype.card ι := by rw [hn]; exact Nat.pow_le_pow_right hq (by omega)
  have hh (i j) : C i j < 2 ^ depth q (r^2+w) := by
    apply ((hc i j).trans hH').trans_lt
    refine lt_of_le_of_lt ?_ hL
    rw [mul_comm 2]
    exact Nat.mul_le_mul (hle.trans (Nat.le_self_pow (by decide) _)) (by decide)
  have ht := correction_cost hK h hM hL hs hh H
  rw [hn] at ht
  have hb := Descent.append_cost ha
    (ht.mono (reserve_bound (r := r) (w := w) hq rfl hH hK)).neg
  have hp : (H:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ((pow_pos hq _).trans_le hH).ne'
  rw [show eye (ι := ι) = (fun i j => (C i j:ℝ)/H + -correction C H i j) by
        funext i j
        by_cases e : i = j
        · subst j; simp [eye,correction,he,hp]
        · simp [eye,correction,e]]
  exact hb

end CondensedDeepExt.C3Tail
