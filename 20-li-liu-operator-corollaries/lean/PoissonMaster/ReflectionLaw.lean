import PoissonMaster.WickIntegral
import PoissonMaster.MasterTheorem

/-! Finite bins of normalized white noise. Each high bin is the image
of a low bin under x ↦ 1+δ−x, with one common random sign.
An occupation vector includes the high bin after folding. -/
namespace PoissonMaster.Reflection
open Gaussian MeasureTheory Finset Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {ι κ : Type*}

def reflected (w : ℝ) (Z : κ → ℝ) (i : κ) := w * Z i

theorem reflection_square (w : ℝ) (hw : w^2 = 1) (Z : κ → ℝ) (i : κ) :
    reflected w Z i ^ 2 = Z i ^ 2 ∧ Z i * reflected w Z i = w * Z i ^ 2 := by
  unfold reflected
  rw [mul_pow,hw,one_mul]
  constructor <;> ring

variable [Fintype κ]

def baseCost (x : κ → ℝ) (a : κ → ℕ) := ∑ k, x k * a k

structure Bins (ι κ : Type*) [Fintype κ] where
  δ : ℝ
  pos : 0 < δ
  x : κ → ℝ
  nonneg : ∀ k, 0 ≤ x k
  half : ∀ k, x k ≤ 1/2
  a : ι → κ → ℕ
  mark : ι → Option κ
  distinct : Function.Injective fun i => (a i, mark i)
  marked : ∀ i k, mark i = some k → a i k = 1
  cost : ι → ℝ
  low : ∀ i, mark i = none → cost i = baseCost x (a i)
  high : ∀ i k, mark i = some k → cost i = baseCost x (a i) + 1+δ-2*x k
  fits : ∀ i, cost i ≤ 1

namespace Bins
variable (B : Bins ι κ)

theorem one_mark (i : ι) (k : κ) (h : B.mark i = some k) :
    B.x k ≤ baseCost B.x (B.a i) := by
  have e : B.x k = B.x k * (B.a i k:ℝ) := by rw [B.marked i k h]; simp
  exact e.trans_le (single_le_sum (f := fun j => B.x j * (B.a i j:ℝ))
    (fun j _ => mul_nonneg (B.nonneg j) (Nat.cast_nonneg _)) (mem_univ _))

theorem high_unique {i j : ι} {k l : κ} (e : B.a i = B.a j)
    (hi : B.mark i = some k) (hj : B.mark j = some l) : i = j := by
  by_cases eq : k = l
  · exact B.distinct (Prod.ext e (by simp [hi,hj,eq]))
  have le : B.x k + B.x l ≤ baseCost B.x (B.a i) := by
    have aux := sum_le_sum_of_subset_of_nonneg (f := fun t => B.x t * (B.a i t:ℝ))
      (subset_univ ({k,l} : Finset κ)) (fun t _ _ => mul_nonneg (B.nonneg t) (Nat.cast_nonneg _))
    rw [sum_pair eq,B.marked i k hi,show B.a i l = 1 by rw [e,B.marked j l hj]] at aux
    simpa [baseCost] using aux
  have a := B.fits i
  have b := B.fits j
  rw [B.high i k hi] at a
  rw [B.high j l hj,← e] at b
  linarith only [a,b,le,B.pos]

def multiplier (w : ℝ) (i : ι) := if B.mark i = none then 1 else w

theorem marked_value (i : ι) (k : κ) (h : B.mark i = some k) (w : ℝ) (Z : κ → ℝ) :
    B.multiplier w i * wick (B.a i) Z =
      reflected w Z k * ∏ j ∈ univ.erase k, He (B.a i j) (Z j) := by
  unfold wick
  rw [← mul_prod_erase _ _ (mem_univ k), B.marked i k h, He_one]
  simp [multiplier,h,reflected,mul_assoc]

def row (w : ℝ) (i : ι) (Z : κ → ℝ) :=
  B.multiplier w i / Real.sqrt (multiFact (B.a i)) * wick (B.a i) Z

def product (w : ℝ) (i j : ι) :=
  ∫ Z, B.row w i Z * B.row w j Z ∂law κ

theorem product_formula (w : ℝ) (i j : ι) :
    B.product w i j = if B.a i = B.a j then B.multiplier w i * B.multiplier w j else 0 := by
  unfold product row
  simp only [mul_mul_mul_comm (_ / _) _ (_ / _) _, integral_const_mul, wick_pairing]
  split
  next e =>
    rw [e,div_mul_div_comm,Real.mul_self_sqrt (multiFact_pos _).le,
      div_mul_cancel₀ _ (multiFact_pos _).ne']
  exact mul_zero _

def gram : Matrix ι ι ℝ := Matrix.of fun i j =>
  (B.product 1 i j - B.product (-1) i j)/2

theorem folded {i j : ι} (e : B.a i = B.a j) (ne : i ≠ j) :
    (B.mark i = none ∧ B.mark j ≠ none) ∨ (B.mark i ≠ none ∧ B.mark j = none) := by
  cases hi : B.mark i <;> cases hj : B.mark j <;> simp
  · exact ne (B.distinct (Prod.ext e (hi.trans hj.symm)))
  · exact ne (B.high_unique e hi hj)

theorem covariance (i j : ι) :
    (B.product 1 i j + B.product (-1) i j)/2 = if i = j then 1 else 0 := by
  rw [product_formula,product_formula]
  by_cases e : i = j
  · subst j
    simp only [multiplier,↓reduceIte]
    split <;> norm_num
  by_cases h : B.a i = B.a j
  · rcases B.folded h e with ⟨a,b⟩|⟨a,b⟩ <;> norm_num [multiplier,a,b,h,e]
  simp [h,e]

theorem gram_entry (i j : ι) :
    B.gram i j = if B.a i = B.a j ∧ i ≠ j then 1 else 0 := by
  simp only [gram,of_apply,product_formula]
  by_cases e : i = j
  · subst j
    simp only [multiplier,↓reduceIte]
    split <;> norm_num
  by_cases h : B.a i = B.a j
  · rcases B.folded h e with ⟨a,b⟩|⟨a,b⟩ <;> norm_num [multiplier,a,b,h,e]
  simp [h]

theorem zero_zone (i j : ι) (hc : B.cost i + B.cost j ≤ 1) : B.gram i j = 0 := by
  rw [gram_entry]
  apply ite_eq_right
  rintro ⟨e,ne⟩
  rcases B.folded e ne with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨k,hk⟩ := Option.ne_none_iff_exists.mp b
    rw [B.low _ a,B.high j k hk.symm,e] at hc
    linarith only [hc,B.one_mark j k hk.symm,B.pos]
  obtain ⟨k,hk⟩ := Option.ne_none_iff_exists.mp a
  rw [B.low _ b,B.high i k hk.symm,← e] at hc
  linarith only [hc,B.one_mark i k hk.symm,B.pos]

theorem partner_unique {i j l : ι} (h : B.gram i j ≠ 0) (h' : B.gram i l ≠ 0) : j = l := by
  rw [gram_entry] at h h'
  obtain ⟨e,ne⟩ := of_not_not (fun n => h (ite_eq_right n))
  obtain ⟨e',ne'⟩ := of_not_not (fun n => h' (ite_eq_right n))
  have eq := e.symm.trans e'
  rcases B.folded e ne with ⟨a,b⟩|⟨a,b⟩ <;> rcases B.folded e' ne' with ⟨c,d⟩|⟨c,d⟩
  · obtain ⟨k,hk⟩ := Option.ne_none_iff_exists.mp b
    obtain ⟨m,hm⟩ := Option.ne_none_iff_exists.mp d
    exact B.high_unique eq hk.symm hm.symm
  · exact (c a).elim
  · exact (a c).elim
  exact B.distinct (Prod.ext eq (b.trans d.symm))

variable [Fintype ι]

theorem contracted : Contractive B.gram := by
  intro v
  have sym (i j : ι) : B.gram i j = B.gram j i := by
    rw [gram_entry,gram_entry]
    split_ifs <;> grind
  have single (v : ι → ℝ) (i : ι) :
      ∀ j, B.gram i j ≠ 0 → (∑ k, B.gram i k * v k) = v j := by
    intro j hj
    rw [sum_eq_single j]
    · rw [gram_entry] at hj ⊢
      split_ifs at hj ⊢ <;> simp_all
    · intro k _ hk
      have e : B.gram i k = 0 := by_contra (fun h => hk (B.partner_unique h hj))
      rw [e,zero_mul]
    simp
  have col (i : ι) : (B.gram.mulVec v i)^2 = ∑ j, B.gram i j * v j ^ 2 := by
    change (∑ j, B.gram i j * v j)^2 = _
    by_cases h : ∃ j, B.gram i j ≠ 0
    · obtain ⟨j,hj⟩ := h
      rw [single v i j hj,single (fun k => v k ^ 2) i j hj]
    push Not at h
    simp [h]
  simp_rw [col]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp_rw [fun i => sym i j]
  by_cases h : ∃ i, B.gram j i ≠ 0
  · obtain ⟨i,hi⟩ := h
    have e := single (fun _ => 1) j i hi
    simp only [mul_one] at e
    rw [← sum_mul,e,one_mul]
  push Not at h
  simpa [h] using sq_nonneg (v j)

def energy (v : ι → ℝ) (w : ℝ) :=
  ∫ Z, (∑ i, v i * B.row w i Z) ^ 2 ∂law κ

theorem expand_energy (v : ι → ℝ) (w : ℝ) :
    B.energy v w = ∑ i, ∑ j, v i * (B.product w i j * v j) := by
  have h (i j : ι) : Integrable (fun Z => v i * B.row w i Z * (v j * B.row w j Z)) (law κ) := by
    unfold row
    simp only [← mul_assoc]
    have ht := (wick_integrable (B.a i) (B.a j)).const_mul
      (v i * (B.multiplier w i / Real.sqrt (multiFact (B.a i))) *
        (v j * (B.multiplier w j / Real.sqrt (multiFact (B.a j)))))
    exact ht.congr (Filter.Eventually.of_forall fun _ => by ring)
  unfold energy
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h j i)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => h j i]
  refine sum_congr rfl fun j _ => ?_
  unfold product
  rw [← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by ring

theorem fair_energy (v : ι → ℝ) :
    (B.energy v 1 + B.energy v (-1))/2 = ∑ i, v i ^ 2 ∧
    (B.energy v 1 - B.energy v (-1))/2 = ∑ i, v i * B.gram.mulVec v i := by
  simp only [expand_energy,← sum_add_distrib,← sum_sub_distrib,sum_div,
    Matrix.mulVec,dotProduct,mul_sum]
  constructor
  · refine sum_congr rfl fun i _ => ?_
    trans ∑ j, v i * ((if i = j then 1 else 0) * v j)
    · refine sum_congr rfl fun j _ => ?_
      rw [← B.covariance]
      ring
    simp [sq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [gram,of_apply]
  ring

end Bins
end
end PoissonMaster.Reflection
