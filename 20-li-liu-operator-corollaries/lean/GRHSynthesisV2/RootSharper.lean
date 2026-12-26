module

/- Adapted from GRHCanon.PrimitiveMertens and PrimitiveEnvelope (Apache-2.0).
   Charge the hinge increment once, retaining the shared endpoint. -/
public import GRHSynthesisV2.RootAvoid

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.RootSieve
noncomputable section
open Real Finset GRHCanon.RootSieve
open scoped Classical
variable {S : Finset ℕ} {x y z : ℝ}

theorem hinge_step (hs : ∀ i ∈ S, Nat.Prime i) (hx : 0 ≤ x) {d : ℝ} (hd : 0 ≤ d) :
    hinge S (x+d) ≤ hinge S x + (x+d+4)*d := by
  let U := S ∩ primes (x+d)
  have hu : ∀ i ∈ U, Nat.Prime i := fun i hi => hs i (mem_inter.mp hi).1
  have hl : ∑ i ∈ U, density i ≤ x+d+4 :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun _ hi _ => density_nonneg (mem_primes.mp hi).1)).trans
        (density_bounds (add_nonneg hx hd)).2
  rw [← hinge_reduce hs (x+d)]
  refine le_trans ?_ (add_le_add (hinge_mono hs (show U ⊆ S from inter_subset_left) x)
    (mul_le_mul_of_nonneg_right hl hd))
  change hinge U (x+d) ≤ hinge U x + _
  rw [hinge,hinge,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (max_le (by linarith [le_max_left (x-log i) 0])
    (by linarith [le_max_right (x-log i) 0])) (density_nonneg (hu i hi))

theorem hinge_increment (hs : ∀ i ∈ S, Nat.Prime i) (hx : 0 ≤ x) :
    hinge S (3/2*x) - hinge S x ≤ 5/8*x^2 + 5/2*x := by
  have h : ∀ k : ℕ, ∀ d : ℝ, 0 ≤ d → d ≤ k →
      hinge S (x+d) ≤ hinge S x + x*d + d^2/2 + 5*d := by
    intro k
    induction k with
    | zero =>
      intro d hd hdk
      have : d = 0 := le_antisymm (by simpa using hdk) hd
      simp [this]
    | succ k ih =>
      intro d hd hdk
      push_cast at hdk
      rcases le_total d 1 with h|h
      · linarith only [hinge_step hs hx hd,hd,mul_le_mul_of_nonneg_left h hd]
      have hi := ih (d-1) (by linarith) (by linarith)
      have hj := hinge_step hs (show 0 ≤ x + (d-1) by linarith) zero_le_one
      rw [show x + (d-1) + 1 = x+d by ring] at hj
      linarith only [hi,hj]
  rw [show 3/2*x = x+x/2 by ring]
  linarith only [h _ (x/2) (by linarith) (Nat.le_ceil _)]

theorem joint_loss (hs : ∀ i ∈ S, Nat.Prime i) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ y)
    (hc : 1000 * (S.card:ℝ) ≤ exp y) :
    hinge S x + 18/13 * (∑ i ∈ S, min x (log i) ^ 2 / i) ≤
      (37/40*y+93/13)*x + 5/13*x^2 := by
  let U := S ∪ primes y
  have hu : ∀ i ∈ U, Nat.Prime i := fun i hi =>
    (mem_union.mp hi).elim (hs i) fun h => (mem_primes.mp h).1
  have h := sum_le_sum (s := U) (fun i hi => local_loss (hu i hi) hx)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum] at h
  refine (add_le_add (hinge_mono hu (show S ⊆ U from subset_union_left) x)
    (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (show S ⊆ U from subset_union_left)
      (fun i _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg i))).trans h) (by norm_num))).trans ?_
  have h₁ := hinge_increment hu hx
  have h₂ := hinge_lower hu hx ((primes_mono hxy).trans subset_union_right)
  have h₃ : (∑ i ∈ U, density i) * (2/3*x) ≤ (y+4+y/500) * (2/3*x) :=
    mul_le_mul_of_nonneg_right (density_total hs hy hc) (by positivity)
  unfold hinge at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃,hx,mul_nonneg (show 0 ≤ y by linarith) hx]

theorem hinge_charge (hs : ∀ i ∈ S, Nat.Prime i) (z : ℝ) :
    z * first S z - second S z ≤ ∑ T ∈ S.powerset, hinge S (cap z T) * variance T := by
  have he (T : Finset ℕ) (ht : T ∈ S.powerset) :
      z * (cap z T * variance T) - cap z T ^ 2 * variance T =
      ∑ i ∈ S, (if i ∈ T then log i else 0) * cap z T * variance T := by
    rw [← sum_mul, ← sum_mul, ← sum_filter,
      show S.filter (· ∈ T) = T by
        ext i
        exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_powerset.mp ht h,h⟩⟩]
    change _ = cost T * _ * _
    unfold cap
    rcases le_total 0 (z-cost T) with h|h
    · rw [max_eq_left h]; ring
    · rw [max_eq_right h]; ring
  rw [first,second,mul_sum,← sum_sub_distrib,sum_congr rfl he,sum_comm]
  refine (sum_le_sum fun i hi => coordinate_cost hs hi z).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun _ _ => (sum_mul _ _ _).symm.le

theorem joint_drop (hs : ∀ i ∈ S, Nat.Prime i) (hz : 0 ≤ z) (hzy : z ≤ y) (hy : 1 ≤ y)
    (hc : 1000 * (S.card:ℝ) ≤ exp y) :
    (z - (37/40*y+93/13)) * first S z + 18/13 * dropCost S z ≤ 18/13 * second S z := by
  have hh (i : ℕ) (hi : i ∈ S) :
      (∑ T ∈ (S.erase i).powerset, diff z i T ^ 2 * variance T) * (1 / i : ℝ) ≤
      ∑ T ∈ S.powerset, min (cap z T) (log i) ^ 2 / i * variance T := by
    have hu : (S.erase i).powerset ⊆ S.powerset := powerset_mono.mpr (erase_subset i S)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu fun T ht _ =>
      mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (var_pos hs ht).le)
    rw [sum_mul]
    refine sum_le_sum fun T ht => ?_
    obtain ⟨hd,h₁,h₂⟩ := diff_bounds (notMem_erase i S) z ht
    rw [mul_right_comm, ← div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hd (le_min h₁ h₂) _) (Nat.cast_nonneg _)) (var_pos hs (hu ht)).le
  have hl := sum_le_sum hh
  rw [sum_comm (s := S)] at hl
  have h : z * first S z - second S z + 18/13 * dropCost S z ≤
      (37/40*y+93/13)*first S z + 5/13*second S z := by
    refine (add_le_add (hinge_charge hs z) (mul_le_mul_of_nonneg_left hl (by norm_num))).trans ?_
    rw [first,second,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun T ht => ?_
    have hh := joint_loss hs (cap_nonneg z T) ((cap_le hz T).trans hzy) hy hc
    rw [← sum_mul]
    linarith only [mul_le_mul_of_nonneg_right hh (var_pos hs ht).le]
  linarith only [h]

/-- A level certifies positivity of the main term and an upper bound
on the relative error coefficient. -/
def Level (S : Finset ℕ) (D : ℝ) : Prop :=
  ∃ z : ℝ, 1 ≤ first S z ∧ first S z / 2 + dropCost S z ≤ second S z ∧
    2 * (S.card + 1:ℝ) * exp z ^ 2 ≤ D * first S z

theorem level_six (hs : ∀ i ∈ S, Nat.Prime i) :
    Level S (10000 * (S.card + 1:ℝ)^3) := by
  obtain ⟨z,hf,hmargin,he⟩ := choose_level hs
  refine ⟨z,hf,hmargin,?_⟩
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(S.card + 1:ℝ) by positivity)]

theorem exp_numeric : 1000 ≤ exp 7 ∧ exp 29 ≤ 6*10^12 ∧ exp 15 ≤ 10^8 := by
  have hl : 27/10 ≤ exp 1 := by linarith [exp_one_gt_d9]
  rw [show (7:ℝ) = (7:ℕ)*(1:ℝ) by norm_num,exp_nat_mul,
    show (29:ℝ) = (29:ℕ)*(1:ℝ) by norm_num,exp_nat_mul,
    show (15:ℝ) = (15:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
  exact ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 7),
    (pow_le_pow_left₀ (exp_pos _).le euler_bounds.2 29).trans (by norm_num),
    (pow_le_pow_left₀ (exp_pos _).le euler_bounds.2 15).trans (by norm_num)⟩

theorem level_sharper (hs : ∀ i ∈ S, Nat.Prime i) :
    Level S (10^12 * (S.card + 1:ℝ)^(57/20:ℝ)) := by
  let k := (S.card:ℝ)+1
  have hk : 1 ≤ k := by unfold k; simp
  have hk₀ : 0 < k := by linarith
  have hl := log_nonneg hk
  rcases le_total (log k) 100 with h|h
  · obtain ⟨z,hf,hm,he⟩ := level_six hs
    refine ⟨z,hf,hm,he.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hf))⟩
    change 10000 * k^3 ≤ 10^12 * k^(57/20:ℝ)
    have hx : k^3 = exp (3/20 * log k) * k^(57/20:ℝ) := by
      rw [Real.rpow_def_of_pos hk₀, ← exp_add,show 3/20 * log k + log k * (57/20) =
        (3:ℕ)*log k by push_cast; ring, exp_nat_mul,exp_log hk₀]
    rw [hx,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hh : exp (3/20*log k) ≤ 10^8 :=
      (exp_le_exp.mpr (by linarith : 3/20*log k ≤ 15)).trans exp_numeric.2.2
    linarith only [hh]
  let y := 7 + log k
  let z := 29/2 + 37/40 * log k
  have hzy : z ≤ y := by unfold z y; linarith only [h]
  have hy : 1 ≤ y := by unfold y; linarith
  have hz : 14 ≤ z := by unfold z; linarith
  have h₀ : 0 ≤ z := by linarith
  have hf := hz.trans (first_lower hs h₀)
  have hc : 1000 * (S.card:ℝ) ≤ exp y := by
    rw [show y = 7 + log k from rfl,exp_add,exp_log hk₀]
    exact mul_le_mul exp_numeric.1 (by unfold k; linarith) (by positivity) (exp_pos _).le
  refine ⟨z,by linarith,?_,?_⟩
  · have hh := joint_drop hs h₀ hzy hy hc
    have hd : z - (37/40*y+93/13) ≥ 9/13 := by unfold z y; linarith
    linarith only [hh,mul_le_mul_of_nonneg_right hd (show 0 ≤ first S z by linarith)]
  have he : k * exp z ^ 2 = exp 29 * k^(57/20:ℝ) := by
    rw [Real.rpow_def_of_pos hk₀,← exp_nat_mul, Nat.cast_ofNat, ← exp_add]
    conv => lhs; lhs; rw [← exp_log hk₀]
    rw [← exp_add]
    congr 1
    unfold z
    ring
  change 2 * k * exp z ^ 2 ≤ 10^12 * k^(57/20:ℝ) * first S z
  rw [mul_assoc,he]
  have hk' : 0 ≤ k^(57/20:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_right exp_numeric.2.1 hk',
    mul_le_mul_of_nonneg_left hf hk',hk']

theorem level_mean (hs : ∀ i ∈ S, Nat.Prime i) :
    Level S (16 * (S.card + 1:ℝ) * exp (2 * meanCost S)) := by
  let z := 1 + meanCost S
  have h : 0 ≤ meanCost S :=
    sum_nonneg fun i _ => div_nonneg (log_natCast_nonneg _) (by positivity)
  have hz : 1 ≤ z := le_add_of_nonneg_right h
  have hf := hz.trans (first_lower hs (zero_le_one.trans hz))
  refine ⟨z,hf,?_,?_⟩
  · have he := paired_drop hs z
    rw [show z - meanCost S = 1 by unfold z; ring] at he
    linarith only [he,hf]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hf)
  rw [show z = 1 + meanCost S from rfl, exp_add,mul_pow,← exp_nat_mul (meanCost S),
    Nat.cast_ofNat, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have hc := pow_le_pow_left₀ (exp_pos _).le euler_bounds.2 2
  linarith only [mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ S.card + 1 by positivity),
    Nat.cast_nonneg (α := ℝ) S.card]

end
end GRHSynthesisV2.RootSieve
