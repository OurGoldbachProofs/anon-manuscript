import CondensedDeepExt.PriceBound

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I : Type} {u x : I → ℝ} {s : Finset I}

def gain (b : Bool) : ℝ := if b then 15/64 else 5/16
def active (b : Bool) : ℝ := if b then 1-35/64 else 1
def ballot (b : Bool) (e : Finset I) : ℝ :=
  if e.card < 3 then 1 else if 4 < e.card then -1 else if b then 0 else if e.card = 3 then 1 else -1

lemma gain_bounds (b : Bool) : 0 < gain b ∧ gain b ≤ 5/16 := by cases b <;> norm_num [gain]

lemma activity (b : Bool) (hs : s.card = 7) :
    (∑ e ∈ s.powerset, |ballot b e|) = s.powerset.card*active b := by
  cases b
  · have ht (e : Finset I) (_ : e ∈ s.powerset) : |ballot false e| = 1 := by
      unfold ballot
      simp only [Bool.false_eq_true,↓reduceIte]
      split_ifs <;> norm_num
    simp only [sum_congr rfl ht,sum_const,nsmul_eq_mul,active,Bool.false_eq_true,↓reduceIte]
  have ht (e : Finset I) (_ : e ∈ s.powerset) :
      |ballot true e| = 1-(if e.card = 3 then (1:ℝ) else 0)-(if e.card = 4 then (1:ℝ) else 0) := by
    simp only [ballot,↓reduceIte]
    split_ifs <;> first | norm_num1; done | omega
  rw [sum_congr rfl ht,sum_sub_distrib,sum_sub_distrib,← sum_filter,← sum_filter,
    ← powersetCard_eq_filter,← powersetCard_eq_filter,sum_const,sum_const,sum_const,
    card_powersetCard,card_powersetCard,card_powerset,hs]
  norm_num [active,show Nat.choose 7 3 = 35 from by decide,show Nat.choose 7 4 = 35 from by decide]

variable [DecidableEq I]

lemma gain_mean (b : Bool) (hs : s.card = 7) {i : I} (hi : i ∈ s) :
    (∑ e ∈ s.powerset, ballot b e * spin e i) = s.powerset.card*gain b := by
  let t := s.erase i
  have ht : i ∉ t := notMem_erase _ _
  have he : s = insert i t := (insert_erase hi).symm
  have hc : t.card = 6 := by unfold t; rw [card_erase_of_mem hi,hs]
  rw [card_powerset,hs,he,sum_powerset_insert ht,← sum_add_distrib]
  have heq (e : Finset I) (h : e ∈ t.powerset) :
      ballot b e * spin e i + ballot b (insert i e) * spin (insert i e) i =
        (if e.card = 2 then (if b then (1:ℝ) else 0) else 0)+
        (if e.card = 3 then (if b then (0:ℝ) else 2) else 0)+
        (if e.card = 4 then (if b then (1:ℝ) else 0) else 0) := by
    have hn := notMem_of_mem_powerset_of_notMem h ht
    simp only [ballot,spin,hn,↓reduceIte,card_insert_of_notMem hn,mem_insert_self]
    have hle := card_le_card (mem_powerset.mp h)
    rw [hc] at hle
    generalize e.card = n at *
    interval_cases n <;> cases b <;> norm_num
  rw [sum_congr rfl heq,sum_add_distrib,sum_add_distrib,← sum_filter (p := fun e : Finset I => e.card = 2),
    ← sum_filter (p := fun e : Finset I => e.card = 3),
    ← sum_filter (p := fun e : Finset I => e.card = 4),
    ← powersetCard_eq_filter,← powersetCard_eq_filter,← powersetCard_eq_filter]
  cases b <;> norm_num [sum_const,card_powersetCard,hc,gain,show Nat.choose 6 2 = 15 from by decide,
    show Nat.choose 6 3 = 20 from by decide,show Nat.choose 6 4 = 15 from by decide]

def Ready (u : I → ℝ) (s : Finset I) (b : Bool) (x : I → ℝ) :=
  ∃ d : Finset I → ℝ,
    (∑ e ∈ s.powerset, |d e|) ≤ s.powerset.card*active b ∧
    (∑ e ∈ s.powerset, ∑ i ∈ s, |x i-d e*(spin e i*u i)|) ≤
      s.powerset.card*((1-gain b)*mass u s)

lemma ready_vertex (b : Bool) (hs : s.card = 7) (hx : ∀ i ∈ s, |x i| = u i) :
    Ready u s b x := by
  let A := s.filter (fun i => x i < 0)
  have ha : A ⊆ s := filter_subset ..
  have hperm (e : Finset I) (he : e ∈ s.powerset) : symmDiff e A ∈ s.powerset :=
    mem_powerset.mpr (symmDiff_subset_union.trans (union_subset (mem_powerset.mp he) ha))
  let d (e : Finset I) := ballot b (symmDiff e A)
  have replace (f : Finset I → ℝ) :
      (∑ e ∈ s.powerset, f (symmDiff e A)) = ∑ e ∈ s.powerset, f e :=
    sum_bij' (fun e _ => symmDiff e A) (fun e _ => symmDiff e A) hperm hperm
      (fun e _ => symmDiff_symmDiff_cancel_right ..)
      (fun e _ => symmDiff_symmDiff_cancel_right ..) (fun _ _ => rfl)
  refine ⟨d,((replace (fun e => |ballot b e|)).trans (activity b hs)).le,?_⟩
  rw [sum_comm,mass,mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have he : x i = spin A i*u i := by
    rw [← hx i hi]
    by_cases hn : x i < 0
    · simp [spin,A,hi,hn,abs_of_neg hn]
    simp [spin,A,hi,hn,abs_of_nonneg (not_lt.mp hn)]
  have hw (e : Finset I) (_ : e ∈ s.powerset) :
      |x i-d e*(spin e i*u i)| = u i - ballot b (symmDiff e A) * spin (symmDiff e A) i * u i := by
    rw [spin_flip,← mul_assoc,he]
    have h₀ : d e = ballot b (symmDiff e A) := rfl
    rw [← h₀,← mul_assoc]
    have hval : d e = 0 ∨ |d e| = 1 := by
      unfold d ballot
      split_ifs <;> norm_num
    rcases hval with hh|hh
    · rw [hh]
      simp [abs_mul,spin_abs,abs_of_nonneg (show 0 ≤ u i by rw [← hx i hi]; exact abs_nonneg _)]
    rw [← he,rounding_cost (hx i hi).le (show |d e*spin e i|=1 by rw [abs_mul,spin_abs,hh,mul_one]),he]
    ring
  rw [sum_congr rfl hw,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,
    replace (fun e => ballot b e * spin e i),gain_mean b hs hi]
  exact le_of_eq (by ring)

end CondensedFrontier.Price
