import CondensedApex.HalfInputs
import CondensedDeep.LowerConflict

/-! The two half-nuclear prices in the weighted Hadamard construction
are attained on the original sequence spaces. -/

noncomputable section
namespace CondensedApex.Half
open CondensedAnalytic.LiquidTheory.Price
open CondensedAnalytic.LiquidTheory.Rigidity CondensedAnalytic.LiquidTheory.Mixed
open CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.Spectrum
open CondensedAnalytic.LiquidTheory.ProductIdeal CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.OperatorIdeals.Lower
open CondensedDeep Finset
open scoped ENNReal

variable {n : ℕ} {H : Rows n n} {x y : Vec n}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def weighted (e : Fin n ↪ ℕ) (x : Vec n) (φ : Fin n → E →L[ℝ] ℝ) : E →L[ℝ] Target :=
  ∑ i, (φ i).smulRight (lp.single 1 (e i) ((x i)^2))

def leftMap (e : Fin n ↪ ℕ) (x : Vec n) := weighted e x (fun i => coord ∞ (e i))
def rowForm (e : Fin n ↪ ℕ) (H : Rows n n) (i : Fin n) : Target →L[ℝ] ℝ :=
  ∑ j, H j i • coord 1 (e j)
def rightMap (e : Fin n ↪ ℕ) (H : Rows n n) (y : Vec n) := weighted e y (rowForm e H)

lemma weighted_eval (e : Fin n ↪ ℕ) (φ : Fin n → E →L[ℝ] ℝ) (u : E) (i : Fin n) :
    weighted e x φ u (e i) = φ i u * (x i)^2 := by
  simp only [weighted,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,lp.coeFn_sum,
    Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single i]
  · rw [lp.single_apply_self]
  · intro j _ h
    rw [lp.single_apply_ne _ _ _ (fun he => h.symm (e.injective he)),mul_zero]
  simp

lemma row_eval (e : Fin n ↪ ℕ) (i : Fin n) (u : Target) :
    rowForm e H i u = ∑ j, H j i * u (e j) := by
  rw [rowForm,_root_.sum_apply]
  rfl

lemma priced (e : Fin n ↪ ℕ) (hx : ∀ i, 0 ≤ x i)
    (φ : Fin n → E →L[ℝ] ℝ) (hφ : ∀ i, ‖φ i‖ ≤ 1) :
    bounded (weighted e x φ) ((∑ i, x i)^2) := by
  let u (i : Fin n) : Target := lp.single 1 (e i) ((x i)^2)
  let p (j : ℕ) := size (padded φ) (padded u) j ^ ((1:ℝ)/2)
  have hs : HasSum p (∑ i : Fin n, p i) := by
    rw [Fin.sum_univ_eq_sum_range]
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    have he := Nat.le_of_not_gt (mem_range.not.mp hi)
    simp [p,size,padded_zero _ he,Real.zero_rpow]
  have hg (i : Fin n) : p i ≤ x i := by
    simp only [p,size,padded_val,← Real.sqrt_eq_rpow]
    dsimp only [u]
    rw [Real.sqrt_le_iff,lp.norm_single zero_lt_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact ⟨hx i,mul_le_of_le_one_left (sq_nonneg _) (hφ i)⟩
  refine ⟨_,_,pad_sum φ u,hs.summable,?_⟩
  change (∑' j, p j) ^ (((1:ℝ)/2)⁻¹) ≤ _
  rw [show ((1:ℝ)/2)⁻¹ = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,hs.tsum_eq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.rpow_nonneg (size_nn ..) _)
    (sum_le_sum fun i _ => hg i) 2

theorem left_exact (e : Fin n ↪ ℕ) (hx : ∀ i, 0 ≤ x i) :
    nu (leftMap e x) (1/2) = (∑ i, x i)^2 := by
  have h : bounded (leftMap e x) ((∑ i, x i)^2) := priced e hx _ fun i =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
      (lp.norm_apply_le_norm ENNReal.top_ne_zero z (e i)).trans_eq (one_mul _).symm
  obtain ⟨hne,_,hu⟩ := bounded_inf h
  refine le_antisymm hu (le_csInf hne ?_)
  rintro _ ⟨φ,z,hφ,hs,rfl⟩
  let w (k : ℕ) := size φ z k ^ ((1:ℝ)/2)
  have he (i j : Fin n) : HasSum (fun k => φ k (axis (e j))*z k (e i))
      (x i^2 * basis i j) := by
    have ht : entry e e (j,i) (leftMap e x) = x i^2 * basis i j := by
      change leftMap e x (axis (e j)) (e i) = _
      rw [leftMap,weighted_eval,mul_comm]
      congr 1
      change lp.single (E := fun _ : ℕ => ℝ) ∞ (e j) 1 (e i) = _
      by_cases hij : i = j
      · subst j; simp [basis]
      rw [lp.single_apply_ne _ _ _ (fun h => hij (e.injective h))]
      simp [basis,hij]
    rw [← ht]
    exact hφ.mapL (entry e e (j,i))
  have hh := input_price hx (w := w) (fun _ => Real.rpow_nonneg (size_nn ..) _) hs
    (X := fun k j => φ k (axis (e j))) (Y := fun k i => z k (e i)) he (fun k => by
      rw [show w k = Real.sqrt (size φ z k) from (Real.sqrt_eq_rpow _).symm,
        Real.sq_sqrt (size_nn ..)]
      exact mul_le_mul (sign_sum e (φ k)) (out_sum e (z k)) (by positivity) (norm_nonneg _))
  change _ ≤ (∑' k, w k)^(((1:ℝ)/2)⁻¹)
  rw [show ((1:ℝ)/2)⁻¹ = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact pow_le_pow_left₀ (sum_nonneg fun i _ => hx i) hh 2

theorem right_exact (e : Fin n ↪ ℕ) (hn : 0 < n) (hy : ∀ i, 0 ≤ y i)
    (hnorm : ∀ i j, |H i j| ≤ 1)
    (hr : ∀ i j, ∑ b, H i b * H j b = (n:ℝ) * basis i j)
    (hc : ∀ i j, ∑ b, H b i * H b j = (n:ℝ) * basis i j) :
    nu (rightMap e H y) (1/2) = (∑ i, y i)^2 := by
  have h : bounded (rightMap e H y) ((∑ i, y i)^2) := by
    apply priced e hy
    intro i
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [row_eval,Real.norm_eq_abs,one_mul]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (out_sum e u))
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hnorm j i)
  obtain ⟨hne,_,hu⟩ := bounded_inf h
  refine le_antisymm hu (le_csInf hne ?_)
  rintro _ ⟨φ,z,hφ,hs,rfl⟩
  let w (k : ℕ) := size φ z k ^ ((1:ℝ)/2)
  let u (j : Fin n) : Target := lp.single 1 (e j) (1:ℝ)
  have he (i j : Fin n) : HasSum (fun k => φ k (u j)*z k (e i)) (y i^2 * H j i) := by
    have ht : rightMap e H y (u j) (e i) = y i^2 * H j i := by
      rw [rightMap,weighted_eval,mul_comm,row_eval,sum_eq_single j]
      · dsimp only [u]
        rw [lp.single_apply_self,mul_one]
      · intro l _ h
        dsimp only [u]
        rw [lp.single_apply_ne _ _ _ (fun hl => h (e.injective hl)),mul_zero]
      simp
    rw [← ht]
    exact hφ.mapL ((coord 1 (e i)).comp (ContinuousLinearMap.apply ℝ Target (u j)))
  have hh := hadamard_price hn hr hc hy (w := w)
    (fun _ => Real.rpow_nonneg (size_nn ..) _) hs (X := fun k j => φ k (u j))
    (Y := fun k i => z k (e i)) he (a := fun k => ‖φ k‖) (fun _ => norm_nonneg _)
    (fun k j => by
      simpa only [Real.norm_eq_abs,u,lp.norm_single zero_lt_one,norm_one,mul_one] using
        (φ k).le_opNorm (u j)) (fun k => by
      rw [show w k = Real.sqrt (size φ z k) from (Real.sqrt_eq_rpow _).symm,
        Real.sq_sqrt (size_nn ..)]
      exact mul_le_mul_of_nonneg_left (out_sum e (z k)) (norm_nonneg _))
  change _ ≤ (∑' k, w k)^(((1:ℝ)/2)⁻¹)
  rw [show ((1:ℝ)/2)⁻¹ = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact pow_le_pow_left₀ (sum_nonneg fun i _ => hy i) hh 2

end CondensedApex.Half
