import AffineShiftedStrip.CartierDeletion.Results

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

namespace AffineShiftedStrip.CartierDeletion.CartierWindow
open Finset
noncomputable section

/-- The factored grid functional on a monomial. -/
def axis (n : ℕ) : ZMod 3 := 0^n + 1^n + (-1)^n

theorem monomial (es : List ℕ) (size : es.length = 6) (total : es.sum = 12) :
    (es.map axis).prod = if ∀ e ∈ es, e = 2 then 1 else 0 := by
  split
  next h =>
    have aux (l : List ℕ) (p : ∀ e ∈ l, e = 2) : (l.map axis).prod = (-1)^l.length := by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.forall_mem_cons] at p
        rw [List.map_cons, List.prod_cons, p.1, ih p.2, List.length_cons,
          show axis 2 = -1 by decide, pow_succ']
    rw [aux es h, size]
    decide
  next h =>
    have bad : ¬∀ e ∈ es, 2 ≤ e := fun p => h (survivor es size total p)
    push Not at bad
    obtain ⟨e,he,lt⟩ := bad
    apply List.prod_eq_zero (List.mem_map.mpr ⟨e,he,?_⟩)
    interval_cases e <;> decide

def grid (p : List (ZMod 3 × List ℕ)) :=
  (p.map fun v => v.1 * (v.2.map axis).prod).sum

def diagonal (p : List (ZMod 3 × List ℕ)) :=
  (p.map fun v => if ∀ e ∈ v.2, e = 2 then v.1 else 0).sum

theorem extraction (p : List (ZMod 3 × List ℕ))
    (hom : ∀ v ∈ p, v.2.length = 6 ∧ v.2.sum = 12) : grid p = diagonal p := by
  unfold grid diagonal
  congr 1
  apply List.map_congr_left
  intro v hv
  rw [monomial _ (hom v hv).1 (hom v hv).2]
  split <;> simp

theorem coefficient (p : List (ZMod 3 × List ℕ))
    (hom : ∀ v ∈ p, v.2.length = 6 ∧ v.2.sum = 12)
    (eval : grid p = ((count 0 0 81 + count 0 1 81 + count 0 2 81 +
      count 1 0 81 + count 1 1 81 + count 1 2 81 +
      count 2 0 81 + count 2 1 81 + count 2 2 81 : ℕ) : ZMod 3)) :
    diagonal p = 1 := by
  rw [← extraction p hom, eval, residue_sum.1]
  decide

/-- Work with the whole telescoping family. The six losses only need
to be paid once, irrespective of the depth being tested. -/
theorem telescope (v ε : ℝ) (M : ℕ) (hM : 0 < M) (hv : 0 ≤ v)
    (large : 6 ≤ ε*M) (l : ℕ → ℝ) (start : 0 ≤ l 0)
    (chain : Monotone l)
    (cost : ∀ j < M, ∃ J d e : ℝ, l j = J+d ∧
      2*v+J ≤ e+12*(l (j+1)-l j)+2*d ∧ e ≤ 3*J) :
    (1-ε)*v ≤ l M := by
  have step (j : ℕ) (hj : j ∈ range M) : v ≤ l M + 6*(l (j+1)-l j) := by
    obtain ⟨J,d,e,eq,h,he⟩ := cost j (mem_range.mp hj)
    have := log_volume _ _ _ _ _ h he
    linarith only [this,eq,chain (le_of_lt (mem_range.mp hj))]
  have bound := sum_le_sum step
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum, sum_range_sub] at bound
  by_cases h : v ≤ l M
  · have he : 0 ≤ ε := by by_contra! neg; nlinarith [show (0:ℝ) < M by positivity]
    nlinarith only [h,mul_nonneg he hv]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M by positivity)
  linarith only [bound, mul_le_mul_of_nonneg_right large hv,start,not_le.mp h]

variable {ι : Type*}

/-- Finite weighted form of the local volume step. The tail input is for
the enlarged log Jacobian family. No tail for v is assumed. -/
theorem volume (I : Finset ι) (w v : ι → ℝ) (ε C : ℝ) (M : ℕ) (l : ι → ℕ → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hv : ∀ i ∈ I, 0 ≤ v i)
    (hM : 0 < M) (large : 6 ≤ ε*M) (small : ε ≤ 1)
    (start : ∀ i ∈ I, 0 ≤ l i 0) (chain : ∀ i ∈ I, Monotone (l i))
    (cost : ∀ i ∈ I, ∀ j < M, ∃ J d e : ℝ, l i j = J+d ∧
      2*v i+J ≤ e+12*(l i (j+1)-l i j)+2*d ∧ e ≤ 3*J)
    (tail : ∀ a : ℝ, (∑ i ∈ I with a ≤ l i M, w i) ≤ C * (3:ℝ)^(-a)) (k : ℝ) :
    (∑ i ∈ I with k ≤ v i, w i) ≤ C * (3:ℝ)^(-((1-ε)*k)) := by
  refine le_trans ?_ (tail ((1-ε)*k))
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hi,hk⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,(mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr small)).trans
      (telescope _ _ M hM (hv i hi) large (l i) (start i hi) (chain i hi) (cost i hi))⟩
  · exact fun i hi _ => hw i (mem_filter.mp hi).1

/-- Smith lengths are capped before summation. The loss is polynomial
times 3^(6 ε t), with no fixed exponential cost per digit. -/
theorem mean_kernel (I : Finset ι) (w : ι → ℝ) (es : ι → List ℕ) (t : ℕ) (ε C : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (he : 0 ≤ ε) (hc : 0 ≤ C)
    (size : ∀ i ∈ I, (es i).length = 6)
    (vol : ∀ k : ℕ, (∑ i ∈ I with k ≤ (es i).sum, w i) ≤ C*(3:ℝ)^(-((1-ε)*k))) :
    (∑ i ∈ I, w i * (3:ℝ)^((es i).map (min t)).sum) ≤
      ((6*t+1:ℕ):ℝ) * (C*(3:ℝ)^(ε*(6*t:ℕ))) := by
  let N := 6*t
  calc
    _ ≤ ∑ i ∈ I, ∑ k ∈ range (N+1), if k ≤ (es i).sum then w i*(3:ℝ)^k else 0 := by
      refine sum_le_sum fun i hi => ?_
      have h := le_min_iff.mp (capped_length (es i) t (size i hi))
      have hm : ((es i).map (min t)).sum ∈ range (N+1) := mem_range.mpr (Nat.lt_succ_of_le h.1)
      refine le_trans ?_ (single_le_sum (f:=fun k => if k ≤ (es i).sum then w i*(3:ℝ)^k else 0)
        (fun k _ => by have := hw i hi; split <;> positivity) hm)
      rw [ite_eq_left h.2]
    _ ≤ ∑ _k ∈ range (N+1), C*(3:ℝ)^(ε*N) := by
      rw [sum_comm]
      refine sum_le_sum fun k hk => ?_
      rw [← sum_filter, ← sum_mul, ← Real.rpow_natCast]
      refine (mul_le_mul_of_nonneg_right (vol k) (by positivity : (0:ℝ) ≤ 3^(k:ℝ))).trans ?_
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ)<3)]
      apply mul_le_mul_of_nonneg_left _ hc
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hk' : (k:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
      linarith only [mul_le_mul_of_nonneg_left hk' he]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end
end AffineShiftedStrip.CartierDeletion.CartierWindow
