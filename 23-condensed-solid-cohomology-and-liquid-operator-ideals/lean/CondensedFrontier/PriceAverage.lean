import CondensedFrontier.PricePrimitive

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

open Filter Topology

lemma rise_except {f g : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (s : Finset ℝ)
    (hf : Continuous f) (hd : ∀ x ∈ Set.Ioo a b, x ∉ s → HasDerivAt f (g x) x)
    (hn : ∀ x ∈ Set.Ioo a b, 0 ≤ g x) : f a ≤ f b := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf.continuousOn _ _
      (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    · rw [interior_Icc]
      exact fun x hx => (hd x hx (notMem_empty _)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hd x hx (notMem_empty _)).deriv]
      exact hn x hx
  | @insert p s _ ih =>
    by_cases hp : p ∈ Set.Ioo a b
    · have hl : Set.Ioo a p ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo le_rfl hp.2.le
      have hr : Set.Ioo p b ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hp.1.le le_rfl
      exact (ih hp.1.le
        (fun x hx hxs => hd x (hl hx) (by simp [hx.2.ne,hxs]))
        (fun x hx => hn x (hl hx))).trans (ih hp.2.le
        (fun x hx hxs => hd x (hr hx) (by simp [hx.1.ne',hxs]))
        (fun x hx => hn x (hr hx)))
    apply ih h _ hn
    intro x hx hxs
    have he : x ≠ p := fun e => hp (e ▸ hx)
    exact hd x hx (by simp [he,hxs])

variable {I : Type} {u : I → ℝ} {s : Finset I} {L r : ℝ}

def spanFee (u : I → ℝ) (s : Finset I) (L r : ℝ) :=
  ∑ i ∈ s, fee u s L i * (9*min (rad u s L i) r ^ 4)

lemma spanFee_deriv (hn : r ∉ s.image (rad u s L)) :
    HasDerivAt (spanFee u s L) (36*r^3*cost u s L (large u s L r)) r := by
  have hd (i : I) (hi : i ∈ s) :
      HasDerivAt (fun z : ℝ => fee u s L i * (9*min (rad u s L i) z ^ 4))
        (if r < rad u s L i then 36*r^3*fee u s L i else 0) r := by
    have he : rad u s L i ≠ r := fun e => hn (mem_image.mpr ⟨i,hi,e⟩)
    rcases he.lt_or_gt with h|h
    · rw [ite_eq_right h.not_gt]
      apply (hasDerivAt_const r (fee u s L i * (9*rad u s L i ^ 4))).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with x hx
      simp [min_eq_left hx.le]
    rw [ite_eq_left h]
    have hw := (((hasDerivAt_id' r).pow 4).const_mul 9).const_mul (fee u s L i)
    convert hw.congr_of_eventuallyEq (f₁ := fun z : ℝ =>
      fee u s L i * (9*min (rad u s L i) z ^ 4)) (by
        filter_upwards [gt_mem_nhds h] with x hx
        simp [min_eq_right hx.le]) using 1
    ring
  convert HasDerivAt.sum hd using 1
  · ext z
    simp [spanFee]
  rw [← sum_filter,← sum_fee,mul_sum]
  rfl

variable [DecidableEq I]

lemma Axis.span_eq (h : Axis u s L) (r : ℝ) :
    spanFee u s L r = 9*r^4-6*r^6+36*r^3*gap u s L r - 3*reserve u s L r := by
  have hp (i : I) (hi : i ∈ large u s L r) :
      fee u s L i * (9*min (rad u s L i) r ^ 4) = 9*r^4 * fee u s L i := by
    rw [min_eq_right (mem_filter.mp hi).2.le,mul_comm]
  have hs (i : I) (hi : i ∈ small u s L r) :
      fee u s L i * (9*min (rad u s L i) r ^ 4) =
        3*(2*wid u s i*rad u s L i^3) := by
    rw [min_eq_left (mem_filter.mp hi).2]
    linarith only [congrArg (fun z => z*rad u s L i^3) (h.link (mem_filter.mp hi).1)]
  rw [spanFee,← sum_filter_add_sum_filter_not s (fun i => r < rad u s L i)]
  simp only [not_lt]
  unfold large at hp
  unfold small at hs
  rw [sum_congr rfl hp,sum_congr rfl hs,← mul_sum,← mul_sum,sum_fee,h.load_sum (filter_subset ..),
    h.reserve_eq,h.gap_eq]
  unfold large small
  ring

lemma Axis.mean_cut (h : Axis u s L) {A B C : ℝ} (hr : 0 ≤ r)
    (hb : ∀ t, 0 < t → t < r → C*t*cost u s L (large u s L t) ≤ A*t + B*gap u s L t) :
    C*spanFee u s L r ≤ 9*A*r^4 + B*reserve u s L r := by
  let f := fun t => 9*A*t^4+B*reserve u s L t-C*spanFee u s L t
  let g := fun t => 36*t^2*(A*t+B*gap u s L t-C*t*cost u s L (large u s L t))
  have hf : Continuous f := by
    have hw : Continuous (reserve u s L) := continuous_iff_continuousAt.mpr
      fun t => (reserve_deriv u s L t).continuousAt
    unfold f spanFee
    fun_prop
  have hd (t : ℝ) (_ : t ∈ Set.Ioo 0 r) (hn : t ∉ s.image (rad u s L)) : HasDerivAt f (g t) t := by
    have he := (((((hasDerivAt_id' t).pow 4).const_mul (9*A)).add
      ((reserve_deriv u s L t).const_mul B))).sub ((spanFee_deriv hn).const_mul C)
    convert he using 1
    unfold g
    ring
  have hstep := rise_except hr _ hf hd (fun t ht =>
    mul_nonneg (by positivity) (sub_nonneg.mpr (hb t ht.1 ht.2)))
  have he : spanFee u s L 0 = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [min_eq_right (h.rad_pos hi).le]
  unfold f at hstep
  rw [reserve_zero u s L (fun i hi => h.rad_pos hi),he] at hstep
  linarith only [hstep]

end CondensedFrontier.Price
