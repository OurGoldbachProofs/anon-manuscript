module

/- The comparison of energies adapts GRHCanon.PrimitiveSieve (Apache-2.0). -/
public import GRHSynthesisV2.RootLevel

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.RootSieve
noncomputable section
open Real Finset GRHCanon.RootSieve
open scoped Classical

variable {S : Finset ℕ}

/-- Choose the level after measuring the missing primes. The extra square
of the logarithm in the error is paid by the first moment. -/
theorem choose_level (hs : ∀ i ∈ S, Nat.Prime i) :
    ∃ z : ℝ, 1 ≤ first S z ∧ first S z / 2 + dropCost S z ≤ second S z ∧
      exp z ^ 2 ≤ 5000 * (S.card + 1:ℝ)^2 * first S z := by
  let k := (S.card : ℝ) + 1
  let y := 2 + log k
  let x := 1 + log k + log y
  let T := primes x \ S
  let z := max y (meanCost S + 1/2)
  obtain ⟨hy,hxy,he,hmean⟩ := prepare_level hs
  change 2 ≤ y at hy
  change y/2 ≤ x at hxy
  change exp x = exp 1 * k * y at he
  change meanCost S + meanCost T ≤ x + 2 at hmean
  have hk : 1 ≤ k := by unfold k; simp
  have hk₀ : 0 < k := by linarith
  have hyz : y ≤ z := le_max_left _ _
  have hz : 0 ≤ z := by linarith
  have hf : 1 ≤ first S z := le_trans (by linarith) (first_lower hs hz)
  have h₀ : 0 ≤ first S z := zero_le_one.trans hf
  refine ⟨z,hf,?_,?_⟩
  · refine le_trans ?_ (paired_drop hs z)
    apply add_le_add _ le_rfl
    have hu : meanCost S + 1/2 ≤ z := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right hu h₀]
  rcases le_total (meanCost S + 1/2) y with h|h
  · have he' : exp z = exp 1 ^ 2 * k := by
      rw [show z = 2 + log k from max_eq_left h,exp_add,exp_log hk₀,
        show (2:ℝ) = (2:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    rw [he',mul_pow,← pow_mul]
    refine mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (exp_pos _).le euler_bounds.2 (2*2)).trans
        (by norm_num : (11/4:ℝ)^(2*2) ≤ 5000)) (sq_nonneg k) |>.trans ?_
    exact le_mul_of_one_le_right (by positivity) hf
  have ht : ∀ i ∈ T, Nat.Prime i := fun i hi => (mem_primes.mp (mem_sdiff.mp hi).1).1
  have hfull : y^2/4 ≤ exp (2 * meanCost T) * first S z := by
    have hu : ∀ i ∈ S ∪ T, Nat.Prime i := fun i hi => (mem_union.mp hi).elim (hs i) (ht i)
    have hall : primes x ⊆ S ∪ T := by
      unfold T
      rw [union_sdiff_self_eq_union]
      exact subset_union_right
    exact (full_first hu (by linarith) hyz ((primes_mono hxy).trans hall)).trans
      (lift_first hs ht disjoint_sdiff_self_right hz)
  have hsum : 2*z + 2*meanCost T ≤ 7 + 2*log k + 2*log y := by
    rw [show z = _ from max_eq_right h]
    unfold x at hmean
    linarith only [hmean]
  have he' : exp 7 ≤ 1250 := by
    rw [show (7:ℝ) = (7:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le euler_bounds.2 7).trans (by norm_num)
  apply (mul_le_mul_iff_left₀ (exp_pos (2 * meanCost T))).mp
  rw [← exp_nat_mul, Nat.cast_ofNat, ← exp_add]
  refine (exp_le_exp.mpr hsum).trans ?_
  rw [exp_add, exp_add, show (2:ℝ) = (2:ℕ) by norm_num, exp_nat_mul, exp_nat_mul,
    exp_log hk₀, exp_log (by linarith : 0 < y)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' (sq_nonneg _))
    (sq_nonneg _)).trans ?_
  change 1250 * k^2 * y^2 ≤ 5000 * k^2 * first S z * exp (2 * meanCost T)
  linarith only [mul_le_mul_of_nonneg_left hfull (sq_nonneg k)]

variable {p : ℕ} {A : Finset ℕ} {w : ℕ → ℝ} {M E : ℝ}
  {θ : ℕ → DirichletCharacter ℂ p}

theorem avoid_at {z D : ℝ} (hθ : Orders θ S)
    (hA : ∀ n ∈ A, IsUnit (n : ZMod p)) (hw : Accurate p A S w M E)
    (hw' : ∀ n ∈ A, 0 ≤ w n) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hf : 1 ≤ first S z) (hmargin : first S z / 2 + dropCost S z ≤ second S z)
    (he : 2 * (S.card + 1:ℝ) * exp z ^ 2 ≤ D * first S z)
    (herr : D * E < M) :
    ∃ n ∈ A, ∀ a ∈ S, θ a n ≠ 1 := by
  by_contra! h
  have hs : ∀ i ∈ S, Nat.Prime i := fun i hi => (hθ i hi).1
  have h₀ : (∑ n ∈ A, w n * poly θ S (cap z) n ^ 2) ≤
      ∑ a ∈ S, ∑ n ∈ A, w n * bad θ a n * poly θ S (cap z) n ^ 2 := by
    rw [sum_comm]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨a,ha,he⟩ := h n hn
    have hn' (i : ℕ) (_hi : i ∈ S) :
        0 ≤ w n * bad θ i n * poly θ S (cap z) n ^ 2 := by
      have hpos : 0 ≤ bad θ i n := by unfold bad; split <;> norm_num
      exact mul_nonneg (mul_nonneg (hw' n hn) hpos) (sq_nonneg _)
    simpa only [bad,ite_eq_left he,mul_one] using single_le_sum hn' ha
  have h₁ := h₀.trans (sum_le_sum fun a ha => bad_energy hθ ha hA hw hE z)
  rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at h₁
  have h₂ := abs_le.mp (energy hθ hA hw (cap z) (fun T _ => cap_nonneg _ _)) |>.1
  have h₃ : (∑ T ∈ S.powerset, cap z T)^2 * E ≤ exp z ^ 2 * E := by
    have hnn : 0 ≤ ∑ T ∈ S.powerset, cap z T := sum_nonneg fun T _ => cap_nonneg _ _
    have := cap_sum hs z
    gcongr
  have h₄ := mul_le_mul_of_nonneg_right hmargin hM
  unfold second dropCost at h₄
  have h₅ := mul_lt_mul_of_pos_left herr (zero_lt_one.trans_le hf)
  have h₆ := mul_le_mul_of_nonneg_right he hE
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem avoid (hθ : Orders θ S)
    (hA : ∀ n ∈ A, IsUnit (n : ZMod p)) (hw : Accurate p A S w M E)
    (hw' : ∀ n ∈ A, 0 ≤ w n) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (herr : 10000 * (S.card + 1:ℝ)^3 * E < M) :
    ∃ n ∈ A, ∀ a ∈ S, θ a n ≠ 1 := by
  have hs : ∀ i ∈ S, Nat.Prime i := fun i hi => (hθ i hi).1
  obtain ⟨z,hf,hmargin,he⟩ := choose_level hs
  refine avoid_at hθ hA hw hw' hM hE hf hmargin ?_ herr
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(S.card + 1:ℝ) by positivity)]

end
end GRHSynthesisV2.RootSieve
