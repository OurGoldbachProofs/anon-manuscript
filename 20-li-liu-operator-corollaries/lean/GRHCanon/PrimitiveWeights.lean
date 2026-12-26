module

public import GRHCanon.PrimitiveMoments

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.RootSieve
noncomputable section
open Finset Real

variable {S T : Finset ℕ} {p a : ℕ}

def cost (S : Finset ℕ) : ℝ := ∑ i ∈ S, log i

def meanCost (S : Finset ℕ) : ℝ := ∑ i ∈ S, log i / i

def cap (z : ℝ) (T : Finset ℕ) : ℝ := max (z - cost T) 0

theorem cap_nonneg (z : ℝ) (T : Finset ℕ) : 0 ≤ cap z T := le_max_right _ _

theorem cost_eq (hs : ∀ i ∈ S, Nat.Prime i) :
    cost S = log ((∏ i ∈ S, i : ℕ) : ℝ) := by
  rw [Nat.cast_prod, log_prod (fun i hi => Nat.cast_ne_zero.mpr (hs i hi).ne_zero)]
  rfl

theorem cap_prefix (z : ℝ) (n : ℕ) :
    (∑ i ∈ Icc 1 n, (z - log i)) ≤ n * (z - log n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    rcases Nat.eq_zero_or_pos n with hn|hn
    · subst n; simp
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+1)/n)
    rw [log_div (by positivity) hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at h
    push_cast
    linarith

/-- Squarefree products identify the support without multiplicities. -/
theorem cap_sum (hs : ∀ i ∈ S, Nat.Prime i) (z : ℝ) :
    (∑ T ∈ S.powerset, cap z T) ≤ exp z := by
  let d : Finset ℕ → ℕ := fun T => ∏ i ∈ T, i
  let n := ⌊exp z⌋₊
  let V := S.powerset.filter (fun T => d T ≤ n)
  have hp (T : Finset ℕ) (ht : T ∈ S.powerset) (i : ℕ) (hi : i ∈ T) :=
    hs i (mem_powerset.mp ht hi)
  have hd (T : Finset ℕ) (ht : T ∈ S.powerset) : 0 < d T :=
    prod_pos fun i hi => (hp T ht i hi).pos
  have hs' : V.image d ⊆ Icc 1 n := by
    intro i hi
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨hd T (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
  have hinj : Set.InjOn d V := by
    intro T ht U hu he
    exact (Nat.primeFactors_prod (hp T (mem_filter.mp ht).1)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hp U (mem_filter.mp hu).1)))
  calc
    _ = ∑ T ∈ V, cap z T := by
      symm
      refine sum_subset (filter_subset _ _) fun T ht h => ?_
      have hl : exp z < d T := (Nat.floor_lt (exp_pos z).le).mp
        (lt_of_not_ge fun h' => h (mem_filter.mpr ⟨ht,h'⟩))
      rw [cap,cost_eq (hp T ht),max_eq_right]
      exact sub_nonpos.mpr ((lt_log_iff_exp_lt (Nat.cast_pos.mpr (hd T ht))).mpr hl).le
    _ = ∑ i ∈ V.image d, (z - log i) := by
      rw [sum_image hinj]
      refine sum_congr rfl fun T ht => ?_
      obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
      rw [cap, cost_eq (hp T h₁), max_eq_left]
      exact sub_nonneg.mpr ((log_le_iff_le_exp (Nat.cast_pos.mpr (hd T h₁))).mpr
        ((Nat.cast_le.mpr h₂).trans (Nat.floor_le (exp_pos z).le)))
    _ ≤ ∑ i ∈ Icc 1 n, (z - log i) := by
      refine sum_le_sum_of_subset_of_nonneg hs' fun i hi _ => sub_nonneg.mpr ?_
      obtain ⟨hi,hin⟩ := mem_Icc.mp hi
      exact (log_le_iff_le_exp (Nat.cast_pos.mpr hi)).mpr
        ((Nat.cast_le.mpr hin).trans (Nat.floor_le (exp_pos z).le))
    _ ≤ n * (z - log n + 1) := cap_prefix z n
    _ ≤ exp z := by
      by_cases h : n = 0
      · rw [h, Nat.cast_zero, zero_mul]; exact (exp_pos z).le
      have hn : (0:ℝ) < n := by positivity
      have hl := log_le_sub_one_of_pos (by positivity : 0 < exp z / n)
      rw [log_div (exp_pos z).ne' hn.ne', log_exp, le_sub_iff_add_le, le_div_iff₀ hn] at hl
      rwa [mul_comm]

theorem factor_dvd (hs : ∀ i ∈ S, Nat.Prime i) (n : ℕ) :
    (∏ i ∈ S, i ^ (n / i)) ∣ n.factorial := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h := hs a (mem_insert_self _ _)
    rw [prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ _ (ih fun i hi => hs i (mem_insert_of_mem hi))
    · exact Nat.coprime_prod_right_iff.mpr fun i hi =>
        ((Nat.coprime_primes h (hs i (mem_insert_of_mem hi))).mpr
          (by rintro rfl; exact ha hi)).pow _ _
    · rw [h.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne',
        Nat.factorization_factorial h (by omega : Nat.log a n < Nat.log a n + 2)]
      simpa only [pow_one] using
        (single_le_sum (f := fun i => n / a ^ i) (fun _ _ => Nat.zero_le _)
          (show 1 ∈ Ico 1 (Nat.log a n + 2) from mem_Ico.mpr ⟨le_rfl,by omega⟩))

theorem meanCost_le (hs : ∀ i ∈ S, Nat.Prime i) (n : ℕ) :
    n * meanCost S ≤ n * log n + cost S := by
  have hp (i : ℕ) (hi : i ∈ S) : (0:ℝ) < i := Nat.cast_pos.mpr (hs i hi).pos
  have h : (∏ i ∈ S, (i:ℝ) ^ (n / i)) ≤ (n:ℝ) ^ n := by
    exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos n) (factor_dvd hs n)).trans
      (Nat.factorial_le_pow n)
  have hh := log_le_log (prod_pos (fun i hi => pow_pos (hp i hi) _)) h
  rw [log_prod (fun i hi => (pow_pos (hp i hi) _).ne'), log_pow] at hh
  refine le_trans ?_ (add_le_add_left hh _)
  rw [meanCost, cost, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [log_pow]
  have hi' := hp i hi
  have ht : (n:ℝ) < ((n / i : ℕ) : ℝ)*i+i := by exact_mod_cast Nat.lt_div_mul_add (hs i hi).pos
  have hk := mul_le_mul_of_nonneg_right ht.le (log_natCast_nonneg i)
  rw [← mul_div_assoc, div_le_iff₀ hi']
  linarith

theorem divisor_count (hp : p.Prime) (u : ℝ) (hu' : log p ≤ u) :
    ((p-1).primeFactors.card:ℝ) ≤ 2*u := by
  let S := (p-1).primeFactors
  have hs : ∀ i ∈ S, Nat.Prime i := fun _ hi => Nat.prime_of_mem_primeFactors hi
  have h : cost S ≤ u := by
    rw [cost_eq hs]
    refine (log_le_log (Nat.cast_pos.mpr (prod_pos fun i hi => (hs i hi).pos))
      (Nat.cast_le.mpr (show (∏ i ∈ S, i) ≤ p from ?_))).trans hu'
    exact (Nat.le_of_dvd (by have := hp.two_le; omega) (Nat.prod_primeFactors_dvd (p-1))).trans
      (Nat.sub_le _ _)
  have hc : (∑ _ ∈ S, (1/2:ℝ)) ≤ cost S := by
    refine sum_le_sum fun i hi => ?_
    have hi' : (2:ℝ) ≤ i := by exact_mod_cast (hs i hi).two_le
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) hi', log_two_gt_d9]
  rw [sum_const, nsmul_eq_mul] at hc
  linarith

def first (S : Finset ℕ) (z : ℝ) : ℝ := ∑ T ∈ S.powerset, cap z T * variance T

def second (S : Finset ℕ) (z : ℝ) : ℝ := ∑ T ∈ S.powerset, cap z T ^ 2 * variance T

theorem var_pos (hs : ∀ i ∈ S, Nat.Prime i) {T : Finset ℕ} (ht : T ∈ S.powerset) :
    0 < variance T := by
  refine prod_pos fun i hi => one_div_pos.mpr (sub_pos.mpr ?_)
  exact_mod_cast (hs i (mem_powerset.mp ht hi)).one_lt

def diff (z : ℝ) (a : ℕ) (T : Finset ℕ) : ℝ := cap z T - cap z (insert a T)

theorem diff_bounds (ha : a ∉ S) (z : ℝ) {T : Finset ℕ} (hT : T ∈ S.powerset) :
    0 ≤ diff z a T ∧ diff z a T ≤ cap z T ∧ diff z a T ≤ log a := by
  have h : a ∉ T := fun h => ha (mem_powerset.mp hT h)
  have he : cost (insert a T) = log a + cost T := sum_insert h
  have hh := log_natCast_nonneg a
  rw [diff, cap, cap, he]
  rcases le_total (z - cost T) 0 with h|h
  · rw [max_eq_right h, max_eq_right (by linarith : z-(log a + cost T) ≤ 0)]
    simp [hh]
  · rw [max_eq_left h]
    exact ⟨sub_nonneg.mpr (max_le (by linarith) h),
      sub_le_self _ (le_max_right _ _), by linarith [le_max_left (z-(log a + cost T)) 0]⟩

end
end GRHCanon.RootSieve
