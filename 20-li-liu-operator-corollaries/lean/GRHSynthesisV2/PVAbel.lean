module

/- Summation by parts uses the finite-prime framework of GRHCanon.PrimeAbel (Apache-2.0). -/
public import GRHSynthesisV2.PVTwist

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.MV
noncomputable section
set_option maxHeartbeats 1000000
open GRHPillars GRHPillars.Ar GRHApplications Finset Real GRHCanon.MV
open scoped Classical
variable {q M N Y : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

open GRHPillars.Sharp

def seg (Y M : ℕ) (f : ℕ → ℂ) := ∑ p ∈ (Ioc Y M).filter Nat.Prime, f p

theorem join (f : ℕ → ℂ) (h : Y ≤ M) (h' : M ≤ N) :
    seg Y N f = seg Y M f + seg M N f := by
  have hd : Disjoint (Ioc Y M) (Ioc M N) := by
    rw [disjoint_left]; simp only [mem_Ioc]; omega
  have he : Ioc Y N = Ioc Y M ∪ Ioc M N := by
    ext a; simp only [mem_Ioc,mem_union]; omega
  rw [seg,he,filter_union,sum_union (hd.mono (filter_subset _ _) (filter_subset _ _))]
  rfl

def wt (n : ℕ) : ℝ := ((n:ℝ)*log n)⁻¹

theorem abel_weight (f : ℕ → ℂ) (hY : 1 < (Y:ℝ)) (h : Y ≤ M) {B : ℝ}
    (hf : ∀ n, Y ≤ n → n ≤ M → ‖seg Y n f‖ ≤ B) :
    ‖seg Y M (fun n => f n * wt n)‖ ≤ B * wt Y := by
  let g (n : ℕ) := f n * wt n
  have hi (n : ℕ) (hy : Y ≤ n) (hm : n ≤ M) :
      ‖seg Y n g - seg Y n f * wt n‖ ≤ B * (wt Y - wt n) := by
    induction n,hy using Nat.le_induction with
    | base => simp [seg]
    | succ n hn ih =>
      have hu : (n:ℝ) ≤ ↑(n+1:ℕ) := by exact_mod_cast Nat.le_succ n
      have hn' : 1 < (n:ℝ) := hY.trans_le (Nat.cast_le.mpr hn)
      have ht : wt (n+1) ≤ wt n := by
        unfold wt
        have hp := log_pos hn'
        gcongr
      have he : seg n (n+1) g = seg n (n+1) f * wt (n+1) := by
        rw [seg,seg,sum_mul]
        refine sum_congr rfl fun p hp => ?_
        have := mem_Ioc.mp (mem_filter.mp hp).1
        rw [show p = n+1 by omega]
      rw [join g hn (Nat.le_succ n),join f hn (Nat.le_succ n), he,
        show seg Y n g + seg n (n+1) f * wt (n+1) -
          (seg Y n f + seg n (n+1) f)*wt (n+1) = (seg Y n g - seg Y n f * wt n) +
            seg Y n f * ((wt n - wt (n+1) : ℝ) : ℂ) by push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr ht)]
      exact (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_right
        (hf n hn (by omega)) (sub_nonneg.mpr ht))).trans_eq (by ring)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (hi M h le_rfl) le_rfl).trans ?_)
  have hm : 0 ≤ wt M := inv_nonneg.mpr (mul_nonneg (by positivity) (log_natCast_nonneg _))
  rw [norm_mul,Complex.norm_of_nonneg hm]
  linarith only [mul_le_mul_of_nonneg_right (hf M h le_rfl) hm]

def divisor (near : Bool) (y : ℝ) := if near then √y else √(√y)

theorem block (hg : PrimitiveGRH) (hχ : χ.IsPrimitive) (near : Bool)
    (hx : 100 ≤ (Y:ℝ)) (hL : 40 ≤ L Y) (hy : Y ≤ q) (ha : Y ≤ M) (hb : M ≤ 2*Y)
    (α : ℝ) (hα : near → 2*|α| *Y ≤ 1) :
    ‖seg Y M (fun p => χ p * phase (p*α) / p)‖ ≤
      5500 * L q^2 / divisor near Y := by
  have h0 : 0 < (Y:ℝ) := by linarith
  have hp : 0 < log Y := log_pos (by linarith)
  have hq : L Y ≤ L q := log_le_log (by positivity) (by gcongr : (3:ℝ)*Y ≤ 3*q)
  have hr : L Y ≤ 55/53 * log Y := by
    unfold L at *
    rw [log_mul (by norm_num) h0.ne'] at hL ⊢
    linarith only [log_three_lt_d9,hL]
  let f (p : ℕ) := χ p * weight p * phase (p*α)
  have hd : 0 < divisor near Y := by unfold divisor; split <;> positivity
  have he : seg Y M (fun p => χ p * phase (p*α) / p) =
      seg Y M (fun p => f p * wt p) := by
    refine sum_congr rfl fun p h => ?_
    have hpr := (mem_filter.mp h).2
    have hz : (log p:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (log_pos (by exact_mod_cast hpr.one_lt)).ne'
    have hn := hpr.pos
    simp only [f,weight,wt]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
    rw [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]
    field_simp
  rw [he]
  have h1 : 0 < L q := by linarith
  have h2 : 0 < L Y := by linarith
  refine (abel_weight f (by linarith) ha (B := 5300*L Y^2*L q*√Y*√(scale near Y))
    (fun _ h h' => prime_twist hg hχ near hx hL hy h (h'.trans hb) α hα)).trans ?_
  have hs : √(Y:ℝ) * √(scale near Y) * divisor near Y = Y := by
    unfold scale divisor
    split <;> simp [mul_assoc, Real.mul_self_sqrt]
  rw [wt, le_div_iff₀ hd, mul_right_comm,
    mul_assoc (5300*L Y^2*L q), mul_assoc (5300*L Y^2*L q), hs]
  field_simp
  linarith only [mul_le_mul hr hq h2.le (by positivity)]

def cost (near : Bool) : ℝ := if near then 20000 else 36000

theorem contract (near : Bool) (hx : 100 ≤ (Y:ℝ)) :
    5500 / divisor near Y + cost near / divisor near (↑(2*Y:ℕ)) ≤ cost near / divisor near Y := by
  have hp : 0 < (Y:ℝ) := by linarith
  cases near
  · have h : 19/16 * √(√(Y:ℝ)) ≤ √(√(2*(Y:ℝ))) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      linarith
    simp only [divisor, cost, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
    field_simp; linarith only [h,sqrt_nonneg (√(Y:ℝ))]
  · have h : 7/5 * √(Y:ℝ) ≤ √(2*(Y:ℝ)) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith
    simp only [divisor, cost, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
    field_simp; linarith only [h,sqrt_nonneg (Y:ℝ)]

theorem tail {Y : ℕ} (hg : PrimitiveGRH) (hχ : χ.IsPrimitive) (near : Bool) (hn : N ≤ q)
    (hx : 100 ≤ (Y:ℝ)) (hL : 40 ≤ L Y) (ha : Y ≤ N)
    (α : ℝ) (hα : near → 2*|α| *N ≤ 1) :
    ‖seg Y N (fun p => χ p * phase (p*α) / p)‖ ≤
      L q^2 * (cost near / divisor near Y) := by
  have hα' : near → 2*|α| *Y ≤ 1 := fun h =>
    le_trans (by gcongr) (hα h)
  rcases le_total N (2*Y) with hb|hb
  · refine (block hg hχ near hx hL (ha.trans hn) ha hb α hα').trans ?_
    rw [mul_comm 5500, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by unfold cost; split <;> norm_num)
      (by unfold divisor; split <;> positivity)) (sq_nonneg _)
  have hy : Y ≤ 2*Y := by omega
  have hx' : 100 ≤ (↑(2*Y:ℕ):ℝ) := hx.trans (Nat.cast_le.mpr hy)
  have hL' : 40 ≤ L (↑(2*Y:ℕ)) :=
    hL.trans (log_le_log (by linarith) (by gcongr : (3:ℝ)*Y ≤ 3*↑(2*Y:ℕ)))
  have hi := tail hg hχ near hn hx' hL' hb α hα
  have he := block hg hχ near hx hL (ha.trans hn) hy le_rfl α hα'
  rw [join _ hy hb]
  refine (norm_add_le _ _).trans ((add_le_add he hi).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (contract near hx) (sq_nonneg (L q)))
termination_by N-Y
decreasing_by
  have : 0 < Y := Nat.cast_pos.mp (by linarith : (0:ℝ) < Y)
  omega

end
end GRHSynthesisV2.MV
