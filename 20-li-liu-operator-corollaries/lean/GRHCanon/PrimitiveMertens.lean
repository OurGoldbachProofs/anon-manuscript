module

public import GRHCanon.PrimitiveWeights

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.RootSieve
noncomputable section
open Finset Real

variable {i n : ℕ} {S : Finset ℕ} {x y : ℝ}

def density (i : ℕ) := log i / ((i:ℝ)-1)

def primes (x : ℝ) := Nat.primesLE ⌊exp x⌋₊

theorem mem_primes : i ∈ primes x ↔ Nat.Prime i ∧ log i ≤ x := by
  rw [primes, Nat.mem_primesLE]
  constructor
  · rintro ⟨h,hi⟩
    exact ⟨hi,(log_le_iff_le_exp (Nat.cast_pos.mpr hi.pos)).mpr
      ((Nat.cast_le.mpr h).trans (Nat.floor_le (exp_pos _).le))⟩
  · rintro ⟨hi,h⟩
    exact ⟨Nat.le_floor ((log_le_iff_le_exp (Nat.cast_pos.mpr hi.pos)).mp h), hi⟩

theorem primes_mono (h : x ≤ y) : primes x ⊆ primes y :=
  fun _ hi => mem_primes.mpr ⟨(mem_primes.mp hi).1,(mem_primes.mp hi).2.trans h⟩

theorem density_nonneg (hi : i.Prime) : 0 ≤ density i :=
  div_nonneg (log_natCast_nonneg i) (sub_nonneg.mpr (by exact_mod_cast hi.one_le))

theorem correction (hs : ∀ i ∈ S, Nat.Prime i) :
    (∑ i ∈ S, density i) ≤ meanCost S + 2 := by
  let f (i : ℕ) := (log i + 1) / ((i:ℝ)-1)
  have hpoint (i : ℕ) (hi : 2 ≤ i) :
      0 ≤ density i - log i / i ∧ density i - log i / i ≤ f i - f (i+1) := by
    have h : (2:ℝ) ≤ i := by exact_mod_cast hi
    have h₀ : (0:ℝ) < i := by linarith
    have h₁ : (0:ℝ) < i-1 := by linarith
    have hlog := log_le_sub_one_of_pos (by positivity : 0 < ((i:ℝ)+1)/i)
    rw [log_div (by positivity) h₀.ne', le_sub_iff_add_le, le_div_iff₀ h₀] at hlog
    have hlog' : (log ((i:ℝ)+1) - log i) * ((i:ℝ)-1) ≤ 1 := by
      have hsub : log ((i:ℝ)+1) - log i ≤ 1 / (i:ℝ) := by
        rw [le_div_iff₀ h₀]; linarith
      refine (mul_le_mul_of_nonneg_right hsub h₁.le).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ h₀]
      nlinarith
    unfold density f
    push_cast
    rw [add_sub_cancel_right]
    constructor
    · exact sub_nonneg.mpr (div_le_div_of_nonneg_left (log_natCast_nonneg _) h₁
        (by linarith))
    · field_simp
      linarith
  let N := S.sup id + 2
  have hN : 2 ≤ N := Nat.le_add_left _ _
  have hsub : S ⊆ Icc 2 N := fun i hi =>
    mem_Icc.mpr ⟨(hs i hi).two_le,(le_sup (f := id) hi).trans (Nat.le_add_right _ _)⟩
  rw [← sub_le_iff_le_add', meanCost, ← sum_sub_distrib]
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi _ => (hpoint i (mem_Icc.mp hi).1).1)).trans ?_
  refine (sum_le_sum (fun i hi => (hpoint i (mem_Icc.mp hi).1).2)).trans ?_
  have hh := sum_Icc_sub hN f
  have hm : 0 ≤ f (N+1) := div_nonneg (by linarith [log_natCast_nonneg (N+1)])
    (sub_nonneg.mpr (by exact_mod_cast Nat.le_add_left 1 N))
  have h2 : f 2 ≤ 2 := by
    norm_num [f]
    linarith [log_two_lt_d9]
  rw [sum_sub_distrib] at hh ⊢
  linarith

theorem density_lower_nat (hn : 0 < n) :
    log n - 1 ≤ ∑ i ∈ n.primesLE, density i := by
  have he : n.factorial.primeFactors = n.primesLE := by
    ext i
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩, fun h =>
      ⟨h.2,h.2.dvd_factorial.mpr h.1,Nat.factorial_ne_zero _⟩⟩
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp
  calc
    _ ≤ log n.factorial := by
      have h := cap_prefix (log n) n
      have hp : n.factorial = ∏ i ∈ Icc 1 n, i := by
        rw [← prod_Ico_id_eq_factorial, ← Ico_succ_right_eq_Icc]
        rfl
      rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h
      rw [hp, Nat.cast_prod, log_prod (fun i hi => Nat.cast_ne_zero.mpr
        (Nat.ne_of_gt (mem_Icc.mp hi).1))]
      linarith
    _ ≤ _ := by
      rw [log_nat_eq_sum_factorization, Finsupp.sum,Nat.support_factorization,he,mul_sum]
      refine sum_le_sum fun i hi => ?_
      have h := (Nat.mem_primesLE.mp hi).2
      have hle := (Nat.cast_le (α := ℝ) |>.mpr
        (Nat.factorization_factorial_le_div_pred h n)).trans Nat.cast_div_le
      rw [Nat.cast_sub h.one_le, Nat.cast_one] at hle
      exact (mul_le_mul_of_nonneg_right hle (log_natCast_nonneg _)).trans_eq
        (by unfold density; ring)

theorem density_bounds (hx : 0 ≤ x) :
    x - 2 ≤ (∑ i ∈ primes x, density i) ∧ (∑ i ∈ primes x, density i) ≤ x + 4 := by
  let n := ⌊exp x⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff _).mpr (one_le_exp hx)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by linarith
  constructor
  · refine le_trans ?_ (density_lower_nat hn)
    have hl : exp x ≤ 2*n := by
      have : exp x < n + (1:ℝ) := Nat.lt_floor_add_one _
      linarith
    have hh := log_le_log (exp_pos x) hl
    rw [log_exp, log_mul (by norm_num) h₀.ne'] at hh
    linarith [log_two_lt_d9]
  · have hs : ∀ i ∈ primes x, Nat.Prime i := fun _ hi => (mem_primes.mp hi).1
    have hc : cost (primes x) ≤ log 4 * n := by
      rw [show cost (primes x) = Chebyshev.theta n from
        (Chebyshev.theta_eq_sum_primesLE_log n).symm]
      exact Chebyshev.theta_le_log4_mul_x h₀.le
    have h4 : log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      push_cast
      linarith [log_two_lt_d9]
    have hlog : log n ≤ x := (log_le_iff_le_exp h₀).mpr (Nat.floor_le (exp_pos _).le)
    refine (correction hs).trans ?_
    apply (mul_le_mul_iff_right₀ h₀).mp
    linarith only [hc, meanCost_le hs n, mul_le_mul_of_nonneg_right h4 h₀.le,
      mul_le_mul_of_nonneg_left hlog h₀.le]

def hinge (S : Finset ℕ) (x : ℝ) := ∑ i ∈ S, density i * max (x - log i) 0

theorem hinge_mono (hs : ∀ i ∈ S, Nat.Prime i) {T : Finset ℕ} (hT : T ⊆ S) (x : ℝ) :
    hinge T x ≤ hinge S x :=
  sum_le_sum_of_subset_of_nonneg hT (fun i hi _ =>
    mul_nonneg (density_nonneg (hs i hi)) (le_max_right _ _))

theorem hinge_reduce (hs : ∀ i ∈ S, Nat.Prime i) (x : ℝ) :
    hinge (S ∩ primes x) x = hinge S x := by
  refine sum_subset inter_subset_left fun i hi hn => ?_
  have h : x < log i := lt_of_not_ge fun h =>
    hn (mem_inter.mpr ⟨hi,mem_primes.mpr ⟨hs i hi,h⟩⟩)
  rw [max_eq_right (sub_nonpos.mpr h.le), mul_zero]

theorem hinge_bounds (hx : 0 ≤ x) :
    x^2/2 - 3*x ≤ hinge (primes x) x ∧ hinge (primes x) x ≤ x^2/2 + 5*x := by
  suffices ∀ k : ℕ, ∀ y : ℝ, 0 ≤ y → y ≤ k →
      y^2/2 - 3*y ≤ hinge (primes y) y ∧ hinge (primes y) y ≤ y^2/2 + 5*y from
    this ⌈x⌉₊ x hx (Nat.le_ceil _)
  intro k
  induction k with
  | zero =>
    intro y hy hy'
    obtain rfl : y = 0 := le_antisymm (by simpa using hy') hy
    simp [hinge, log_natCast_nonneg]
  | succ k ih =>
    intro y hy hy'
    have hs : ∀ i ∈ primes y, Nat.Prime i := fun _ hi => (mem_primes.mp hi).1
    by_cases h : y ≤ 1
    · constructor
      · refine le_trans (b := 0) (by nlinarith)
          (sum_nonneg fun i hi => mul_nonneg (density_nonneg (hs i hi)) (le_max_right _ _))
      · calc
          _ ≤ ∑ i ∈ primes y, density i * y := by
            exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (max_le (sub_le_self _ (log_natCast_nonneg i)) hy) (density_nonneg (hs i hi))
          _ ≤ _ := by
            rw [← sum_mul]
            nlinarith only [hy, h, mul_le_mul_of_nonneg_right (density_bounds hy).2 hy]
    have hy₁ : 0 ≤ y-1 := by linarith
    push_cast at hy'
    obtain ⟨ih₁,ih₂⟩ := ih (y-1) hy₁ (by linarith)
    have hsub := primes_mono (show y-1 ≤ y by linarith)
    constructor
    · have he : hinge (primes (y-1)) y = hinge (primes (y-1)) (y-1) +
          (∑ i ∈ primes (y-1), density i) := by
        rw [hinge,hinge,← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hl := (mem_primes.mp hi).2
        rw [max_eq_left (by linarith : 0 ≤ y - log i), max_eq_left (sub_nonneg.mpr hl)]
        ring
      have hh := hinge_mono hs hsub y
      rw [he] at hh
      linarith [(density_bounds hy₁).1]
    · have he : hinge (primes y) y ≤ hinge (primes y) (y-1) +
          (∑ i ∈ primes y, density i) := by
        rw [hinge,hinge,← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        rw [← mul_add_one]
        exact mul_le_mul_of_nonneg_left
          (max_le (by linarith [le_max_left (y-1-log i) 0])
            (by linarith [le_max_right (y-1-log i) 0])) (density_nonneg (hs i hi))
      rw [← hinge_reduce hs (y-1), inter_eq_right.mpr hsub] at he
      linarith [(density_bounds hy).2]

theorem hinge_upper (hs : ∀ i ∈ S, Nat.Prime i) (hx : 0 ≤ x) :
    hinge S x ≤ x^2/2 + 5*x := by
  rw [← hinge_reduce hs x]
  exact (hinge_mono (fun _ hi => (mem_primes.mp hi).1) inter_subset_right _).trans
    (hinge_bounds hx).2

theorem hinge_lower (hs : ∀ i ∈ S, Nat.Prime i) (hx : 0 ≤ x) (h : primes x ⊆ S) :
    x^2/2 - 3*x ≤ hinge S x := (hinge_bounds hx).1.trans (hinge_mono hs h _)

theorem density_total (hs : ∀ i ∈ S, Nat.Prime i) (hx : 1 ≤ x)
    (hc : 1000 * (S.card:ℝ) ≤ exp x) :
    (∑ i ∈ S ∪ primes x, density i) ≤ x + 4 + x/500 := by
  have hx₀ : 0 ≤ x := by linarith
  have h₀ : 0 < exp x := exp_pos x
  let U := S ∪ primes x
  have hdiff : U \ primes x ⊆ S := by
    intro i hi
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    exact (mem_union.mp hm).resolve_right hn
  have hsum : (∑ i ∈ U \ primes x, density i) ≤ x/500 := by
    apply (mul_le_mul_iff_right₀ h₀).mp
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ U \ primes x, 2*x := by
        refine sum_le_sum fun i hi => ?_
        have hi' := hs i (hdiff hi)
        have hl : exp x < i := (lt_log_iff_exp_lt (Nat.cast_pos.mpr hi'.pos)).mp
          (lt_of_not_ge fun h => (mem_sdiff.mp hi).2 (mem_primes.mpr ⟨hi',h⟩))
        have hp : (2:ℝ) ≤ i := by exact_mod_cast hi'.two_le
        have hpos : (0:ℝ) < i := by linarith
        have hh := log_le_sub_one_of_pos (by positivity : 0 < i / exp x)
        rw [log_div hpos.ne' h₀.ne',log_exp,le_sub_iff_add_le,le_div_iff₀ h₀] at hh
        rw [density, ← mul_div_assoc, div_le_iff₀ (by linarith : (0:ℝ) < i-1)]
        linarith only [hh, mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr hx),
          mul_le_mul_of_nonneg_left hp hx₀]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hcard : ((U \ primes x).card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card hdiff)
        linarith only [mul_le_mul_of_nonneg_right hc hx₀,mul_le_mul_of_nonneg_right hcard hx₀]
  rw [← sum_sdiff (show primes x ⊆ U from subset_union_right)]
  linarith [(density_bounds hx₀).2]

end
end GRHCanon.RootSieve
