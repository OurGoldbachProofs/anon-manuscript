import CondensedFrontier.LowerFrame
import CondensedFrontier.LowerQuad

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

open Finset

variable {x y : I → Vec} {c f : ℝ}

lemma cover_one {z : Vec} (hz : ∑ i, z i = 1) (k : I) :
    |1-z k| ≤ ∑ i, |z i| - |z k| := by
  have hp := sum_erase_add univ z (mem_univ k)
  have hq := sum_erase_add univ (fun i => |z i|) (mem_univ k)
  rw [hz] at hp
  rw [← eq_sub_of_add_eq hp,← eq_sub_of_add_eq hq]
  exact abs_sum_le_sum_abs _ _

def entrysum (x y : I → Vec) (j : I) := ∑ i, |x i 0| * |y i j|

lemma entry_lb (h : frame x y) (j : I) : 1 ≤ entrysum x y j := by
  have ht := (h 0 j).trans (zeroH j)
  exact ht.symm.le.trans (sum_le_sum fun i _ =>
    (le_abs_self _).trans_eq (abs_mul ..))

lemma row_total (x y : I → Vec) :
    ∑ k, row (x k) (y k) = ∑ j, entrysum x y j := by
  simp only [row,lengthV,Finset.mul_sum,entrysum]
  exact sum_comm

lemma excess (h : frame x y) (hr : ∑ i, row (x i) (y i) = 4+2*c)
    (hp : ∑ i, tip (x i) (y i) = 1+2*f) : 0 ≤ f ∧ f ≤ c := by
  have h₀ := entry_lb h 0
  change (∑ i, |x i 0| * |y i 0|) = 1+2*f at hp
  change entrysum x y 0 = 1+2*f at hp
  rw [row_total,Fin.sum_univ_four] at hr
  constructor
  · linarith only [h₀,hp]
  · linarith only [hr,hp,entry_lb h 1,entry_lb h 2,entry_lb h 3]

lemma cell_cover (h : frame x y) (k j : I) :
    |1-x k 0*y k j| ≤ entrysum x y j - |x k 0| * |y k j| := by
  have ht := cover_one (z := fun i => x i 0*y i j) ((h 0 j).trans (zeroH j)) k
  simpa only [abs_mul,entrysum] using ht

lemma cap (h : frame x y) (hp : ∑ i, tip (x i) (y i) = 1+2*f) (k : I) :
    tip (x k) (y k) ≤ 1+f := by
  have ht := cell_cover h k 0
  change entrysum x y 0 = 1+2*f at hp
  have ha := abs_add_le (x k 0*y k 0-1) (1:ℝ)
  rw [sub_add_cancel,abs_sub_comm,abs_mul,abs_one] at ha
  unfold tip
  linarith only [ha,ht,hp]

lemma row_cover (h : frame x y) (hr : ∑ i, row (x i) (y i) = 4+2*c) (k : I) :
    (∑ j, |1-x k 0*y k j|) ≤ 4+2*c - row (x k) (y k) := by
  have ht := sum_le_sum (s := univ) (fun j _ => cell_cover h k j)
  rw [sum_sub_distrib,← row_total,hr,← Finset.mul_sum] at ht
  exact ht

lemma row_cap (h : frame x y) (hr : ∑ i, row (x i) (y i) = 4+2*c) (k : I) :
    row (x k) (y k) ≤ 4+c := by
  have ht (j : I) : |x k 0| * |y k j| ≤ |1-x k 0*y k j|+1 := by
    have ha := abs_add_le (x k 0*y k j-1) (1:ℝ)
    rw [sub_add_cancel,abs_sub_comm,abs_mul,abs_one] at ha
    exact ha
  have ha := sum_le_sum (s := univ) (fun j _ => ht j)
  rw [sum_add_distrib,← Finset.mul_sum] at ha
  have hn : ∑ _ : I, (1:ℝ) = 4 := by norm_num [Fin.sum_univ_four]
  rw [hn] at ha
  change row (x k) (y k) ≤ _ at ha
  linarith only [ha,row_cover h hr k]

def test (i : I) (a : Vec) := ∑ j, H i j * a j

lemma test_bound (i : I) (a : Vec) : |test i a| ≤ lengthV a := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,absH,one_mul]

lemma orthogonal (h : frame x y) (hr : ∑ i, row (x i) (y i) = 4+2*c)
    (k i : I) (hi : i ≠ 0) : |x k 0| * |test i (y k)| ≤ 4+2*c - row (x k) (y k) := by
  have aux : x k 0 * test i (y k) = ∑ j, H i j * (x k 0*y k j - 1) := by
    unfold test
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib,orthH hi,sub_zero,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [← abs_mul,aux]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => ?_).trans (row_cover h hr k))
  rw [abs_mul,absH,one_mul,abs_sub_comm]

lemma dual (h : frame x y) (hr : ∑ i, row (x i) (y i) = 4+2*c) (k : I) :
    (4-row (x k) (y k))*row (x k) (y k) ≤
      (lengthV (x k)*lengthV (y k)-row (x k) (y k))*(4+2*c-row (x k) (y k)) := by
  let v := row (x k) (y k)
  have ht : ∑ i, x k i * test i (y k) = 4 := by
    rw [← trace_four h k]
    refine sum_congr rfl fun i _ => ?_
    unfold test
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have ha : x k 0 * test 0 (y k) ≤ v := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (test_bound ..) (abs_nonneg _)
  have hv : 0 ≤ v := row_nn ..
  have hb (i : I) (hi : i ≠ 0) :
      x k i * test i (y k) * v ≤ |x k i| * lengthV (y k) * (4+2*c-v) := by
    have hh := mul_le_mul_of_nonneg_left (orthogonal h hr k i hi)
      (mul_nonneg (abs_nonneg (x k i)) (length_nn (y k)))
    refine (mul_le_mul_of_nonneg_right (le_abs_self _) hv).trans ?_
    rw [abs_mul]
    unfold v row at *
    linarith only [hh]
  have hs := sum_le_sum (s := univ) (fun j : Fin 3 => fun _ => hb j.succ j.succ_ne_zero)
  simp only [← Finset.sum_mul] at hs
  rw [Fin.sum_univ_succ] at ht
  have hw : lengthV (x k)*lengthV (y k)-v = (∑ j : Fin 3, |x k j.succ|) * lengthV (y k) := by
    unfold v row lengthV
    rw [Fin.sum_univ_succ (f := fun i => |x k i|)]
    ring
  change (4-v)*v ≤ (lengthV (x k)*lengthV (y k)-v)*(4+2*c-v)
  rw [hw]
  refine (mul_le_mul_of_nonneg_right ?_ hv).trans hs
  linarith only [ha,ht]

lemma bounded_axis (h : frame x y) (hr : ∑ i, row (x i) (y i) = 4+2*c)
    (hc : 0 ≤ c) (k : I) :
    divides ((lengthV (x k)*lengthV (y k)-4)/2) (row (x k) (y k)) c := by
  refine fork (by linarith only [trace_bound (trace_four h k)]) hc
    (by linarith only [row_cap h hr k,hc]) ?_
  rw [show (4:ℝ)+2*((lengthV (x k)*lengthV (y k)-4)/2)
    = lengthV (x k)*lengthV (y k) by ring]
  exact dual h hr k

end CondensedFrontier.Lower
