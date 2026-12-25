import CondensedAnalytic.LiquidTheory.MixedNorms

/-! Insertion and restriction on arbitrary finite coordinate sets in
the genuine infinite lp spaces. -/
noncomputable section
open Module Finset Filter
open scoped ENNReal Topology
namespace CondensedAnalytic.LiquidTheory.Mixed
variable {p q : ℝ≥0∞} {n m : ℕ}
variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

def put (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Fin n ↪ ℕ) (x : Fin n → ℝ) : LSeq p :=
  ∑ i, x i • lp.single p (e i) (1 : ℝ)

lemma put_in (e : Fin n ↪ ℕ) (x : Fin n → ℝ) (i : Fin n) : put p e x (e i) = x i := by
  rw [put,lp.coeFn_sum,Finset.sum_apply,sum_eq_single i]
  · rw [lp.coeFn_smul,Pi.smul_apply,lp.single_apply_self,smul_eq_mul,mul_one]
  · intro j _ hji
    rw [lp.coeFn_smul,Pi.smul_apply,lp.single_apply_ne _ _ _ (fun h => hji.symm (e.injective h)),smul_zero]
  exact fun h => False.elim (h (mem_univ _))

lemma put_out (e : Fin n ↪ ℕ) (x : Fin n → ℝ) {j : ℕ} (hj : j ∉ Set.range e) :
    put p e x j = 0 := by
  rw [put,lp.coeFn_sum,Finset.sum_apply]
  exact sum_eq_zero fun i _ => by
    rw [lp.coeFn_smul,Pi.smul_apply,lp.single_apply_ne _ _ _ (fun h => hj ⟨i,h.symm⟩),smul_zero]

theorem put_norm (hp : 0 < p.toReal) (e : Fin n ↪ ℕ) (x : Fin n → ℝ) :
    ‖put p e x‖ = (∑ i, ‖x i‖ ^ p.toReal) ^ rho p := by
  have he : ∑' j, ‖put p e x j‖ ^ p.toReal = ∑ i, ‖x i‖ ^ p.toReal := by
    have hs (j : ℕ) (hj : j ∉ Set.range e) : ‖put p e x j‖ ^ p.toReal = 0 := by
      rw [put_out e x hj,norm_zero, Real.zero_rpow hp.ne']
    apply HasSum.tsum_eq
    apply (e.injective.hasSum_iff hs).mp
    simpa only [Function.comp_def,put_in] using
      (hasSum_fintype fun i => ‖x i‖ ^ p.toReal)
  rw [lp.norm_eq_tsum_rpow hp,he,one_div,rho]

theorem put_sup (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Fin n ↪ ℕ)
    {x : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i, ‖x i‖ ≤ M) :
    ‖put p e x‖ ≤ (n:ℝ) ^ rho p * M := by
  by_cases hp : p = ∞
  · subst p
    simp only [rho, ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul]
    apply lp.norm_le_of_forall_le hM
    intro j
    by_cases he : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := he
      rw [put_in]
      exact hx i
    rw [put_out e x he,norm_zero]
    exact hM
  rw [put_norm (real_pos hp)]
  exact sup_change (real_pos hp) hM (fun _ => norm_nonneg _) hx

def pushLinear (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Fin n ↪ ℕ) :
    Euclid n →ₗ[ℝ] LSeq p where
  toFun z := put p e z
  map_add' x y := by simp [put, add_smul, sum_add_distrib]
  map_smul' c x := by simp [put, smul_sum, mul_smul]

def push (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Fin n ↪ ℕ) :
    Euclid n →L[ℝ] LSeq p := (pushLinear p e).toContinuousLinearMap

theorem push_bound (hp : p ≤ 2) (e : Fin n ↪ ℕ) :
    ‖push p e‖ ≤ (n:ℝ) ^ (rho p - 2⁻¹) := by
  have hne : p ≠ ∞ := ne_of_lt (hp.trans_lt (by simp))
  have hl : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by simp) hp
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖put p e x‖ ≤ _
  rw [put_norm (real_pos hne)]
  exact norm_change (real_pos hne) hl (norm_nonneg x) (fun _ => norm_nonneg _)
    (by simp only [Real.rpow_two, EuclideanSpace.norm_sq_eq]; exact le_rfl)

def readLinear (q : ℝ≥0∞) [Fact (1 ≤ q)] (e : Fin n ↪ ℕ) : LSeq q →ₗ[ℝ] Euclid n where
  toFun x := WithLp.toLp 2 fun i => x (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_bound (hq : 2 ≤ q) (e : Fin n ↪ ℕ) (x : LSeq q) :
    ‖readLinear q e x‖ ≤ (n:ℝ) ^ (2⁻¹ - rho q) * ‖x‖ := by
  have he (h : q ≠ ∞) : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono h hq
  have hs := sample_bound (by norm_num : (0:ℝ) < 2) he e x
  rw [← Real.rpow_rpow_inv (norm_nonneg (readLinear q e x)) (by norm_num : (2 : ℝ) ≠ 0),
    Real.rpow_two,EuclideanSpace.norm_sq_eq]
  simp only [Real.rpow_two] at hs
  exact hs

def pull (hq : 2 ≤ q) (e : Fin n ↪ ℕ) : LSeq q →L[ℝ] Euclid n :=
  (readLinear q e).mkContinuous _ (read_bound hq e)

theorem pull_bound (hq : 2 ≤ q) (e : Fin n ↪ ℕ) :
    ‖pull hq e‖ ≤ (n:ℝ) ^ (2⁻¹ - rho q) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end CondensedAnalytic.LiquidTheory.Mixed
