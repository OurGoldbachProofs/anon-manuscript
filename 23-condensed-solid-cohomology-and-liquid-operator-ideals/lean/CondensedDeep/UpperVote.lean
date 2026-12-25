import CondensedAnalytic.OperatorIdeals.C1

/-! A common sign direction for fifteen rows. The sharp vertex calculation
extends to every box by interpolation of the column decisions. -/
noncomputable section

namespace CondensedDeep
open CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {P Q a L : ℝ}
variable {I J : Type} [DecidableEq I] {u x : I → ℝ} {s : Finset I}

def gainRate : ℝ := 429/2048

def spin (e : Finset I) (i : I) : ℝ := if i ∈ e then -1 else 1

def vote (e : Finset I) : ℝ := if 7 < e.card then -1 else 1

lemma spin_abs (e : Finset I) (i : I) : |spin e i| = 1 := by
  unfold spin
  split <;> norm_num

omit [DecidableEq I] in
lemma vote_abs (e : Finset I) : |vote e| = 1 := by
  unfold vote
  split <;> norm_num

lemma vote_mean (hs : s.card = 15) {i : I} (hi : i ∈ s) :
    (∑ e ∈ s.powerset, vote e * spin e i) = s.powerset.card * gainRate := by
  let t := s.erase i
  have ht : i ∉ t := notMem_erase _ _ 
  have he : s = insert i t := (insert_erase hi).symm
  have hc : t.card = 14 := by unfold t; rw [card_erase_of_mem hi,hs]
  rw [card_powerset,hs,he,sum_powerset_insert ht,← sum_add_distrib]
  have hk (e : Finset I) (he' : e ∈ t.powerset) :
      vote e * spin e i + vote (insert i e) * spin (insert i e) i =
        if e.card = 7 then (2:ℝ) else 0 := by
    have hn := notMem_of_mem_powerset_of_notMem he' ht
    simp only [vote,spin,hn,↓reduceIte,card_insert_of_notMem hn,mem_insert_self]
    split_ifs <;> first | norm_num1; done | omega
  rw [sum_congr rfl hk,← sum_filter,← powersetCard_eq_filter,sum_const,card_powersetCard,hc]
  have hz : Nat.choose 14 7 = 3432 := by decide +kernel
  rw [hz]
  norm_num [gainRate]

lemma spin_flip (A B : Finset I) (i : I) :
    spin (symmDiff A B) i = spin A i * spin B i := by
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [spin,mem_symmDiff,ha,hb]

lemma voted_vertex (hs : s.card = 15)
    (hx : ∀ i ∈ s, |x i| = u i) :
    ∃ d : Finset I → ℝ, (∀ e, |d e| ≤ 1) ∧
      (∑ e ∈ s.powerset, ∑ i ∈ s, |x i-d e*(spin e i * u i)|) ≤
        s.powerset.card*((1-gainRate)*mass u s) := by
  let A := s.filter (fun i => x i < 0)
  have ha : A ⊆ s := filter_subset .. 
  have ha' (e : Finset I) (he : e ∈ s.powerset) : symmDiff e A ∈ s.powerset :=
    mem_powerset.mpr (symmDiff_subset_union.trans (union_subset (mem_powerset.mp he) ha))
  let d := fun e => vote (symmDiff e A)
  refine ⟨d,fun _ => (vote_abs _).le,?_⟩
  rw [sum_comm,mass,mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : x i = spin A i*u i := by
    rw [← hx i hi]
    by_cases hn : x i < 0
    · simp [spin,A,hi,hn,abs_of_neg hn]
    simp [spin,A,hi,hn,abs_of_nonneg (not_lt.mp hn)]
  have hm : (∑ e ∈ s.powerset, d e * spin e i * spin A i) =
      (∑ e ∈ s.powerset, vote e * spin e i) := by
    refine sum_bij' (fun e _ => symmDiff e A) (fun e _ => symmDiff e A) ha' ha'
      (fun _ _ => symmDiff_symmDiff_cancel_right ..)
      (fun _ _ => symmDiff_symmDiff_cancel_right ..) ?_
    intro e _
    rw [spin_flip,mul_assoc]
  have he (e : Finset I) (_ : e ∈ s.powerset) :
      |x i - d e*(spin e i*u i)| = u i-d e*spin e i*spin A i*u i := by
    rw [← mul_assoc,rounding_cost (hx i hi).le
      (show |d e * spin e i| = 1 by rw [abs_mul,spin_abs,mul_one]; exact vote_abs _),hi',← mul_assoc]
  rw [sum_congr rfl he,sum_sub_distrib,← sum_mul,hm,vote_mean hs hi,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

def Voted (u : I → ℝ) (s : Finset I) (x : I → ℝ) :=
    ∃ d : Finset I → ℝ, (∀ e, |d e| ≤ 1) ∧
      (∑ e ∈ s.powerset, ∑ i ∈ s, |x i-d e*(spin e i * u i)|) ≤
        s.powerset.card*((1-gainRate)*mass u s)

lemma blend_abs {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a*x+b*y| ≤ a*|x|+b*|y| := by
  simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)

lemma Voted.mix {y z : I → ℝ} {a b : ℝ} (hx : Voted u s x) (hy : Voted u s y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (he : ∀ i, z i = a*x i+b*y i) :
    Voted u s z := by
  obtain ⟨d,hd,hd'⟩ := hx
  obtain ⟨f,hf,hf'⟩ := hy
  refine ⟨fun e => a*d e+b*f e,fun e => (blend_abs ha hb).trans ?_,?_⟩
  · linarith only [hab,mul_le_mul_of_nonneg_left (hd e) ha,mul_le_mul_of_nonneg_left (hf e) hb]
  refine le_trans ?_ (show a*(∑ e ∈ s.powerset, ∑ i ∈ s, |x i-d e*(spin e i * u i)|)+
      b*(∑ e ∈ s.powerset, ∑ i ∈ s, |y i-f e*(spin e i * u i)|) ≤ _ from
    (add_le_add (mul_le_mul_of_nonneg_left hd' ha) (mul_le_mul_of_nonneg_left hf' hb)).trans_eq
      (by rw [← add_mul,hab,one_mul]))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [he,show a*x i+b*y i-(a*d e+b*f e)*(spin e i*u i) =
    a*(x i-d e*(spin e i*u i))+b*(y i-f e*(spin e i*u i)) by ring]
  exact blend_abs ha hb

lemma vote_box (hs : s.card = 15) (hu : ∀ i, 0 ≤ u i)
    (hx : ∀ i ∈ s, |x i| ≤ u i) (r : Finset I)
    (he : ∀ i ∈ s, i ∉ r → |x i| = u i) : Voted u s x := by
  induction r using Finset.induction_on generalizing x with
  | empty => exact voted_vertex hs (fun i hi => he i hi (notMem_empty _))
  | @insert i r hi ih =>
    by_cases h : i ∈ s ∧ 0 < u i
    · let z (w : ℝ) (j : I) := if j = i then w else x j
      have hz (w : ℝ) (hw : |w| = u i) : Voted u s (z w) := by
        apply ih
        · intro j hj
          by_cases hj' : j = i
          · simpa [z,hj'] using hw.le
          simpa [z,hj'] using hx j hj
        · intro j hj hj'
          by_cases hj'' : j = i
          · simpa [z,hj''] using hw
          simpa [z,hj''] using he j hj (by simp [hj',hj''])
      let a := (u i+x i)/(2*u i)
      let b := (u i-x i)/(2*u i)
      have hp := h.2
      have hk := abs_le.mp (hx i h.1)
      have ha : 0 ≤ a := div_nonneg (by linarith only [hk]) (by positivity)
      have hb : 0 ≤ b := div_nonneg (by linarith only [hk]) (by positivity)
      have hab : a+b = 1 := by unfold a b; field_simp; ring
      refine (hz _ (abs_of_nonneg (hu i))).mix
        (hz _ ((abs_neg _).trans (abs_of_nonneg (hu i)))) ha hb hab ?_
      intro j
      by_cases hj : j = i
      · simp only [z,hj,↓reduceIte]
        unfold a b
        field_simp
        ring
      simp [z,hj,← add_mul,hab]
    apply ih hx
    intro j hj hj'
    by_cases heq : j = i
    · subst j
      have hu' := not_lt.mp (fun hn => h ⟨hj,hn⟩)
      exact le_antisymm (hx i hj) (hu'.trans (abs_nonneg _))
    exact he j hj (by simp [heq,hj'])

lemma joint_vote (hs : s.card = 15) (hu : ∀ i, 0 ≤ u i) (t : Finset J)
    (C : I → J → ℝ) (hC : ∀ i ∈ s, ∀ j ∈ t, |C i j| ≤ u i)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ (e : I → ℝ) (d : J → ℝ), (∀ i, |e i| = 1) ∧ (∀ j ∈ t, |d j| ≤ 1) ∧
      (∑ j ∈ t, w j * ∑ i ∈ s, |C i j-d j*(e i*u i)|) ≤
        (1-gainRate)*mass u s * ∑ j ∈ t, w j := by
  have hj (j) (hj : j ∈ t) : Voted u s (fun i => C i j) :=
    vote_box hs hu (fun i hi => hC i hi j hj) s (fun _ h h' => (h' h).elim)
  unfold Voted at hj
  choose! d hd hb using hj
  have hk := sum_le_sum (s := t) fun j h => mul_le_mul_of_nonneg_left (hb j h) (hw j)
  simp only [mul_sum] at hk
  rw [sum_comm,← sum_mul,mul_comm (∑ j ∈ t, w j),mul_assoc,← nsmul_eq_mul,← sum_const] at hk
  obtain ⟨e,_,he⟩ := exists_le_of_sum_le (powerset_nonempty s) hk
  exact ⟨spin e,fun j => d j e,spin_abs e,fun j h => hd j h e,by simpa only [mul_sum] using he⟩

end CondensedDeep
