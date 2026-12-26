import CondensedApex.HalfOperators
import CondensedApex.LowerTable

/-! Transfer a finite upper certificate to the quotient of the three
operator quasi-norms, including both infima in the denominator. -/

noncomputable section
namespace CondensedApex.Half
open CondensedAnalytic.LiquidTheory.Price
open CondensedAnalytic.LiquidTheory.Rigidity CondensedAnalytic.LiquidTheory.Mixed
open CondensedAnalytic.LiquidTheory.Approx CondensedAnalytic.LiquidTheory.Spectrum
open CondensedAnalytic.LiquidTheory.ProductIdeal CondensedAnalytic.OperatorIdeals.C1
open CondensedAnalytic.OperatorIdeals.Lower
open CondensedDeep Finset
open scoped ENNReal

variable {n m : ℕ} {H : Rows n n} {x y : Vec n}

def form (e : Fin n ↪ ℕ) (u : Vec n) : Source →L[ℝ] ℝ := ∑ i, u i • coord ∞ (e i)
def col (e : Fin n ↪ ℕ) (v : Vec n) : Target := ∑ i, lp.single 1 (e i) (v i)

lemma form_eval (e : Fin n ↪ ℕ) (u : Vec n) (z : Source) :
    form e u z = ∑ i, u i * z (e i) := by rw [form,_root_.sum_apply]; rfl

lemma form_bound (e : Fin n ↪ ℕ) (u : Vec n) : ‖form e u‖ ≤ ∑ i, |u i| := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.opNorm_le_bound _
    zero_le_one fun z =>
    (lp.norm_apply_le_norm ENNReal.top_ne_zero z (e i)).trans_eq (one_mul _).symm)

lemma col_bound (e : Fin n ↪ ℕ) (v : Vec n) : ‖col e v‖ ≤ ∑ i, |v i| := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [lp.norm_single zero_lt_one,Real.norm_eq_abs]

lemma col_eval (e : Fin n ↪ ℕ) (v : Vec n) (i : Fin n) : col e v (e i) = v i := by
  rw [col,lp.coeFn_sum,Finset.sum_apply,sum_eq_single i]
  · exact lp.single_apply_self ..
  · exact fun j _ h => lp.single_apply_ne _ _ _ (fun he => h.symm (e.injective he))
  simp

lemma op_eq (e : Fin n ↪ ℕ) (U V : Fin m → Vec n)
    (he : ∀ i j, ∑ k, U k i * V k j = x i ^ 2 * y j ^ 2 * H i j) :
    ∑ k, (form e (U k)).smulRight (col e (V k)) =
      (rightMap e H y).comp (leftMap e x) := by
  apply ContinuousLinearMap.ext
  intro z
  ext s
  simp only [_root_.sum_apply,ContinuousLinearMap.smulRight_apply,lp.coeFn_sum,
    Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  by_cases hs : s ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hs
    simp only [col_eval,form_eval,rightMap,weighted_eval,row_eval,leftMap]
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    change _ = H i j * (z (e i) * x i ^ 2) * y j ^ 2
    calc
      _ = (∑ k, U k i * V k j) * z (e i) := by
        rw [sum_mul]
        exact sum_congr rfl fun k _ => by ring
      _ = _ := by rw [he]; ring
  have hne (i : Fin n) : s ≠ e i := fun h => hs ⟨i,h.symm⟩
  simp only [col,lp.coeFn_sum,Finset.sum_apply,lp.single_apply_ne _ _ _ (hne _),
    sum_const_zero,mul_zero,rightMap,weighted,_root_.sum_apply,
    ContinuousLinearMap.smulRight_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]

theorem product_price (e : Fin n ↪ ℕ) (U V : Fin m → Vec n)
    (he : ∀ i j, ∑ k, U k i * V k j = x i ^ 2 * y j ^ 2 * H i j) :
    nu ((rightMap e H y).comp (leftMap e x)) (1/3) ≤
      (∑ k, root ((∑ i, |U k i|)*(∑ j, |V k j|)))^3 := by
  let φ := fun k => form e (U k)
  let z := fun k => col e (V k)
  let p (j : ℕ) := root (size (padded φ) (padded z) j)
  have hs : HasSum p (∑ i : Fin m, p i) := by
    rw [Fin.sum_univ_eq_sum_range]
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    have h := Nat.le_of_not_gt (mem_range.not.mp hi)
    simp [p,size,padded_zero _ h]
  have ht := pad_sum φ z
  change HasSum _ (∑ k, (form e (U k)).smulRight (col e (V k))) at ht
  rw [op_eq e U V he] at ht
  have hm : magnitude (1/3) (size (padded φ) (padded z)) ∈
      prices ((rightMap e H y).comp (leftMap e x)) (1/3) := ⟨_,_,ht,hs.summable,rfl⟩
  refine (csInf_le ⟨0,prices_nn _ _⟩ hm).trans ?_
  change (∑' i, p i) ^ (((1:ℝ)/3)⁻¹) ≤ _
  rw [show ((1:ℝ)/3)⁻¹ = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,hs.tsum_eq]
  refine (Odd.strictMono_pow (by decide : Odd 3)).monotone (sum_le_sum fun i _ => ?_)
  simp only [p,size,padded_val]
  exact root_mono (by positivity) (mul_le_mul (form_bound _ _) (col_bound _ _)
    (norm_nonneg _) (by positivity))

def quotient (e : Fin n ↪ ℕ) (H : Rows n n) (x y : Vec n) :=
  nu ((rightMap e H y).comp (leftMap e x)) (1/3) /
    (nu (leftMap e x) (1/2) * nu (rightMap e H y) (1/2))

structure Signs (H : Rows n n) : Prop where
  size_pos : 0 < n
  norm : ∀ i j, |H i j| ≤ 1
  row : ∀ i j, ∑ b, H i b * H j b = (n:ℝ) * basis i j
  column : ∀ i j, ∑ b, H b i * H b j = (n:ℝ) * basis i j

theorem ratio (e : Fin n ↪ ℕ) (hh : Signs H)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (U V : Fin m → Vec n) (he : ∀ i j, ∑ k, U k i * V k j = x i ^ 2 * y j ^ 2 * H i j)
    {b : ℝ} (hp : (∑ k, root ((∑ i, |U k i|)*(∑ j, |V k j|)))^3 <
      b * ((∑ i, x i) * (∑ i, y i))^2) :
    quotient e H x y < b := by
  have hpos : 0 < ((∑ i, x i) * (∑ i, y i))^2 := by
    by_contra! h
    rw [le_antisymm h (sq_nonneg _),mul_zero] at hp
    exact hp.not_ge (pow_nonneg (sum_nonneg fun _ _ => root_nn (by positivity)) _)
  rw [quotient,left_exact e hx,right_exact e hh.size_pos hy hh.norm hh.row hh.column,
    ← mul_pow,div_lt_iff₀ hpos]
  exact (product_price e U V he).trans_lt hp

end CondensedApex.Half
