import CondensedDeepExt.PriceStep

noncomputable section

namespace CondensedDeepExt.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {P Q U V L R : ℝ}

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s r : Finset I} {d : ℝ}

lemma width_certificate (hu : ∀ i, 0 ≤ u i) (hp : 0 < P) (hu' : 0 < U)
    (hl : 0 < L) (hs : total u s = P) (hm : mass u s = U) (hb : Bad u s L 0)
    (hlo : 1-39/1000000 ≤ ratio P U L)
    (hh : L^3*U ≤ 27/16*P^2) (ht : U ≤ 94/10000*P^2)
    (hd : 1-d ≤ ratio P U L)
    (n : ℕ) (hn : (n:ℝ)*(U/P^2) ≤ 141/1000) :
    ∃ r ⊆ s, (s \ r).card ≤ n ∧
      (total u r < 73/100*P ∨
      ((s \ r).card = n ∧
        ∃ b M, 0 ≤ b ∧ Bad u r L b ∧ (∀ i ∈ r, root (u i) ≤ M) ∧
        slack u r L P b M ≤ 50*d ∧
        curve (n*(U/P^2)) + slack u r L P b M ≤ 1-total u r/P + 50*d)) := by
  induction n with
  | zero =>
    obtain ⟨M,hM⟩ := (s.finite_toSet.image (fun i => root (u i))).bddAbove
    have ha : slack u s L P 0 M ≤ 50*d := by
      rw [slack,hs,hm]
      rw [ratio] at hd
      field_simp at hd ⊢
      linarith only [hd]
    refine ⟨s,Subset.rfl,by simp,.inr ⟨by simp,0,M,le_rfl,hb,fun i hi => hM ⟨i,hi,rfl⟩,ha,?_⟩⟩
    simpa [curve,hs,div_self hp.ne'] using ha
  | succ n ih =>
    have hw := div_pos hu' (sq_pos_of_pos hp)
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    obtain ⟨r,hr,hc,h⟩ := ih (by linarith only [hn,hw])
    rcases lt_or_ge (total u r) (73/100*P) with hs'|hs'
    · exact ⟨r,hr,Nat.le.step hc,.inl hs'⟩
    obtain ⟨he,b,M,hb',hr',hm',hd',ha⟩ := h.resolve_left hs'.not_gt
    obtain ⟨j,hj,hj'⟩ := next_row hu hp hu' hl hs hm hb hlo hh ht hr hs'
    obtain ⟨i,hi,hmax⟩ := exists_max_image r u ⟨j,hj⟩
    have hx := hj'.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hmax j hj)) hp.le)
    have hv : total u r ≤ P := hs ▸ (show total u r ≤ total u s from
      sum_le_sum_of_subset_of_nonneg hr fun _ _ _ => Real.sqrt_nonneg _)
    have hz := stock_step hu hp hu' hl hv hb' hm' hh hi hx
    have hk := residual_bad u (notMem_erase i r) (L := L) (b := b) (by
      rw [insert_erase hi]; exact hr')
    rw [insert_erase hi] at hk
    have hcount : (s \ r.erase i).card = n+1 := by
      rw [card_sdiff_of_subset hr] at he
      rw [card_sdiff_of_subset ((erase_subset i r).trans hr),card_erase_of_mem hi]
      have ha' := card_le_card hr
      have hb'' := card_pos.mpr (show r.Nonempty from ⟨i,hi⟩)
      omega
    refine ⟨r.erase i,(erase_subset i r).trans hr,hcount.le,.inr ⟨hcount,_,_,hk.1.le,hk.2,
      fun j hj => root_mono (hu j) (hmax j (mem_of_mem_erase hj)),hz.1.trans hd',?_⟩⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    have hn' := advance hw.le (by positivity) hn hz.1 hd' ha
      (x := Real.sqrt (u i)/P) (by rw [sub_sub_cancel]; exact hz.2)
    have ht' : total u r = Real.sqrt (u i)+total u (r.erase i) := (add_sum_erase _ _ hi).symm
    rw [ht',add_div] at hn'
    linarith only [hn']

omit [DecidableEq I] in
lemma width_mass (hu : ∀ i, 0 ≤ u i) (s : Finset I) :
    (total u s)^2 ≤ s.card*mass u s := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => Real.sqrt (u i))
  simpa only [total,mass,Real.sq_sqrt (hu _)] using h

lemma buy_rows (hu : ∀ i, 0 ≤ u i) (hp : 0 < P) (hu' : 0 < U)
    (hl : 0 < L) (hs : total u s = P) (hm : mass u s = U) (hb : Bad u s L 0)
    (hlo : 1-39/1000000 ≤ ratio P U L)
    (hh : L^3*U ≤ 27/16*P^2) (ht : U ≤ 94/10000*P^2)
    (hd : 1-d ≤ ratio P U L)
    (n : ℕ) (hn : (n:ℝ)*(U/P^2) ≤ 141/1000)
    {m : ℝ} (hm' : 0 < m) (hm'' : m ≤ 19/10)
    (hcurve : n*(U/P^2)*m + 50*d ≤ curve (n*(U/P^2))) :
    ∃ p ⊆ s, p.card = n ∧ n*m^2*U^2 ≤ P^2*mass u p := by
  obtain ⟨r,hr,hc,ha⟩ := width_certificate hu hp hu' hl hs hm hb hlo hh ht hd n hn
  have hcount : n ≤ s.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ hu'
    have hw := width_mass hu s
    rw [hs,hm] at hw
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hp)] at hn
    linarith only [hw,hn,sq_pos_of_pos hp]
  obtain ⟨p,hp',hp'',hcard⟩ := exists_subsuperset_card_eq (sdiff_subset : s \ r ⊆ s) hc hcount
  have hbound : n*(U/P^2)*m ≤ 1-total u r/P := by
    rcases ha with ha|⟨_,b,M,hb',hr',hm₀,_,ha⟩
    · have hk := mul_le_mul hn hm'' hm'.le (by norm_num)
      linarith only [hk,(div_lt_iff₀ hp).mpr ha]
    have hslack : 0 ≤ slack u r L P b M := by
      unfold slack
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (by norm_num)
      apply sub_nonneg.mpr
      rcases r.eq_empty_or_nonempty with rfl|hrn
      · simp only [mass,total,sum_empty,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
          zero_add]
        positivity
      exact (bad_bound hu hl r hrn (fun i hi => positive_of_bad hu hl hb i (hr hi)) hb' hm₀ hr').le
    linarith only [hcurve,ha,hslack]
  have hw : n*U*m ≤ P*total u p := by
    have hw' : total u (s \ r) + total u r = P :=
      (show total u (s \ r) + total u r = total u s from sum_sdiff hr).trans hs
    have hs' : total u (s \ r) ≤ total u p :=
      sum_le_sum_of_subset_of_nonneg hp' fun _ _ _ => Real.sqrt_nonneg _
    field_simp at hbound
    linarith only [hbound,mul_le_mul_of_nonneg_left hs' hp.le,congrArg (fun x => P*x) hw']
  refine ⟨p,hp'',hcard,?_⟩
  rcases (Nat.cast_nonneg (α := ℝ) n).eq_or_lt with hz|hz
  · rw [← hz,zero_mul,zero_mul]
    exact mul_nonneg (sq_nonneg _) (mass_nn hu _)
  have hm₁ := width_mass hu p
  rw [hcard] at hm₁
  apply le_of_mul_le_mul_left _ hz
  linarith only [pow_le_pow_left₀ (by positivity) hw 2,mul_le_mul_of_nonneg_left hm₁ (sq_nonneg P)]

end CondensedDeepExt.Price
