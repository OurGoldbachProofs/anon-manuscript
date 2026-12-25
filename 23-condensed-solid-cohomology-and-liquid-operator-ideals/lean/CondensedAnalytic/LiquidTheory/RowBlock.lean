import CondensedAnalytic.LiquidTheory.HadamardBlocks

/-! Exact reconstruction of a rectangular row block and termwise cost
in the mixed nuclear ideal. -/
noncomputable section
open Module Finset Filter
open scoped ENNReal Topology
namespace CondensedAnalytic.LiquidTheory.Mixed
variable {p q : ℝ≥0∞} {n m : ℕ}
open Approx

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {W : Signs n} {A : Matrix (Fin m) (Fin n) ℝ} {M : ℝ}

def applySign (A : Matrix (Fin m) (Fin n) ℝ) (W : Signs n) (l : Fin n) (i : Fin m) :=
  ∑ j, A i j * W j l

def emit (q : ℝ≥0∞) [Fact (1 ≤ q)] (f : Fin m ↪ ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) (W : Signs n) (l : Fin n) : LSeq q :=
  put q f (applySign A W l)

theorem emit_bound (q : ℝ≥0∞) [Fact (1 ≤ q)] (f : Fin m ↪ ℕ)
    (hw : W.IsHadamard) (hM : 0 ≤ M) (hA : ∀ i, ∑ j, |A i j| ≤ M) (l : Fin n) :
    ‖emit q f A W l‖ ≤ (m : ℝ) ^ rho q * M := by
  apply put_sup q f hM
  intro i
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => ?_).trans (hA i))
  rw [norm_mul,sign_norm hw,mul_one,Real.norm_eq_abs]

theorem atom_cost (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (e : Fin n ↪ ℕ) (f : Fin m ↪ ℕ)
    (hw : W.IsHadamard) (hM : 0 ≤ M) (hA : ∀ i, ∑ j, |A i j| ≤ M) (l : Fin n) :
    ‖probe p e W l‖ * ‖emit q f A W l‖ ≤
      (n:ℝ) ^ (-rho p) * ((m:ℝ) ^ rho q * M) :=
  mul_le_mul (probe_norm p e hw l) (emit_bound q f hw hM hA l) (norm_nonneg _) (by positivity)

def panel (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (e : Fin n ↪ ℕ) (f : Fin m ↪ ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (W : Signs n) :
    LSeq p →L[ℝ] LSeq q :=
  ∑ l, (probe p e W l).smulRight (emit q f A W l)

theorem panel_in (q : ℝ≥0∞) [Fact (1 ≤ q)] (e : Fin n ↪ ℕ) (f : Fin m ↪ ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) (hw : W.IsHadamard) (x : LSeq p) (i : Fin m) :
    panel p q e f A W x (f i) = ∑ j, A i j * x (e j) := by
  simp only [panel, _root_.sum_apply,ContinuousLinearMap.smulRight_apply,lp.coeFn_sum,
    Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,emit,put_in,smul_eq_mul,applySign]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← recover e hw j x,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem panel_out (q : ℝ≥0∞) [Fact (1 ≤ q)] (e : Fin n ↪ ℕ) (f : Fin m ↪ ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) (W : Signs n) (x : LSeq p) {i : ℕ} (hi : i ∉ Set.range f) :
    panel p q e f A W x i = 0 := by
  simp only [panel,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,lp.coeFn_sum,
    Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,emit,put_out f _ hi,smul_zero,sum_const_zero]

theorem panel_cost (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (e : Fin n ↪ ℕ) (f : Fin m ↪ ℕ) (hw : W.IsHadamard) (hM : 0 ≤ M)
    (hA : ∀ i, ∑ j, |A i j| ≤ M) {r : ℝ} (hr : 0 < r) :
    HasSum (fun i => size (padded (probe p e W)) (padded (emit q f A W)) i ^ r)
      (∑ i, (‖probe p e W i‖ * ‖emit q f A W i‖) ^ r) ∧
    ∑ i, (‖probe p e W i‖ * ‖emit q f A W i‖) ^ r ≤
      n * ((n:ℝ) ^ (-rho p) * ((m:ℝ) ^ rho q * M)) ^ r := by
  constructor
  · have he (i : ℕ) (hi : i ∉ Set.range (Fin.val : Fin n → ℕ)) :
        size (padded (probe p e W)) (padded (emit q f A W)) i ^ r = 0 := by
      have hl : n ≤ i := le_of_not_gt fun e => hi ⟨⟨i,e⟩,rfl⟩
      simp [size,padded_zero _ hl,Real.zero_rpow hr.ne']
    apply (Fin.val_injective.hasSum_iff he).mp
    simpa only [Function.comp_def,size,padded_val] using
      (hasSum_fintype fun i => (‖probe p e W i‖ * ‖emit q f A W i‖) ^ r)
  simpa only [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun i _ =>
      Real.rpow_le_rpow (by positivity) (atom_cost p q e f hw hM hA i) hr.le)

end CondensedAnalytic.LiquidTheory.Mixed
