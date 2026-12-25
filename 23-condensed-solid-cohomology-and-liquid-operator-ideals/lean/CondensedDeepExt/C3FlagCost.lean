import CondensedDeepExt.C3Flag
import CondensedDeepExt.C3Layer

set_option maxHeartbeats 2000000
noncomputable section
open Module Finset CondensedAnalytic.OperatorIdeals.C3
open CondensedDeep CondensedDeep.Grass CondensedDeep.Descent CondensedDeep.Newton
open scoped Classical
namespace CondensedDeepExt.C3Flag

variable {q r l : ℕ} [Fact q.Prime] {V ι : Type} [AddCommGroup V]
    [Module (ZMod q) V] [Fintype V] [Fintype ι] {C B : ℝ} {c d : ℕ → ℕ → ℝ}

theorem combine_cost (hq : 3 ≤ q) (hd : finrank (ZMod q) V = 2*r)
    (A : ι → ι → Module.End (ZMod q) V) (hc : Transfers q r c d)
    (hB : 0 ≤ B) (h : ∀ l ≤ r, HalfCost (mean (test A) l (c l)) B) :
    HalfCost (fun i j => ((invariantSpaces r (A i j)).card:ℝ) / Fintype.card (Spaces q V r))
      (((r:ℝ)+1)^2 * B) := by
  rw [← combine A hq hd hc]
  simpa only [Nat.cast_add, Nat.cast_one] using
    range_cost (r+1) (fun l => mean (test A) l (c l)) hB (fun _ hl => h _ (Nat.le_of_lt_succ hl))

omit [Fintype ι] in
lemma rank_sum (A : ι → ι → Module.End (ZMod q) V) (l : ℕ) (f : ℕ → ℝ) :
    mean (test A) l f = fun i j => ∑ t ∈ range (l+1),
      f t * mean (test A) l (fun z => if z = t then 1 else 0) i j := by
  funext i j
  rw [← weighted_mean A l (range (l+1)) f (fun t z => if z = t then 1 else 0) i j]
  unfold mean
  congr 1
  refine sum_congr rfl fun U _ => ?_
  have hz := test_le A l U i j
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_range,ite_eq_left (Nat.lt_succ_of_le hz)]

theorem rank_cost (A : ι → ι → Module.End (ZMod q) V) (hl : l ≤ r)
    (f g : ℕ → ℝ) (hB : 0 ≤ B)
    (h : ∀ t ≤ l, HalfCost (mean (test A) l (fun z => if z = t then 1 else 0)) (g t))
    (hf : ∀ t ≤ l, g t * |f t| ≤ B) :
    HalfCost (mean (test A) l f) (((r:ℝ)+1)^2 * B) := by
  rw [rank_sum A l f]
  let M (t : ℕ) (i j : ι) := f t * mean (test A) l (fun z => if z = t then 1 else 0) i j
  have hm (t : ℕ) (ht : t < l+1) : HalfCost (M t) B := by
    have ht' := Nat.le_of_lt_succ ht
    exact ((h t ht').scale (f t)).mono ((mul_comm _ _).trans_le (hf t ht'))
  refine (range_cost (l+1) M hB hm).mono ?_
  rw [Nat.cast_add,Nat.cast_one]
  gcongr

theorem leading {a w : ℝ} (hC : 0 ≤ C) (hs : Feedback.supply a C) (hq : 11 ≤ q)
    (hd : finrank (ZMod q) V = 2*r) (A : ι → Module.End (ZMod q) V)
    (hc : Transfers q r c d) (hB : 0 ≤ B)
    (hb : ∀ l ≤ r, ∀ t ≤ l,
      (q:ℝ)^(2*(l:ℝ)*(2*r-l)-a*t*(2*r-2*l+t)+1) * |c l t| ≤ B * (q:ℝ)^(w+1)) :
    HalfCost (fun i j => ((invariantSpaces r (A i-A j)).card:ℝ) / Fintype.card (Spaces q V r))
      (((r:ℝ)+1)^2 * (Feedback.lead r C * Fintype.card ι * (B * (q:ℝ)^(w+1)))) := by
  have hp := Feedback.lead_nn hC r
  have hprice := Feedback.price_nn hC r
  refine combine_cost (by omega) hd (fun i j => A i-A j) hc (by positivity) ?_
  intro l hl
  rw [show Feedback.lead r C * Fintype.card ι * (B * (q:ℝ)^(w+1)) =
    ((r:ℝ)+1)^2 * (2 * Feedback.price r C * Fintype.card ι * (B * (q:ℝ)^(w+1))) by
      unfold Feedback.lead; ring]
  refine rank_cost _ hl _ _ (by positivity) (fun t ht => C3Layer.layer hC hs hq hl ht hd A) ?_
  intro t ht
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb l hl t ht) (by positivity)

end CondensedDeepExt.C3Flag
