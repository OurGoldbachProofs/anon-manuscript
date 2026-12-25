import CondensedDeep.UpperMass

/-! Detection of a large surviving atom in every sufficiently long subfamily. -/
noncomputable section

namespace CondensedDeep
open CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {P Q a L : ℝ}
variable {I : Type} [DecidableEq I] {u : I → ℝ} {s r : Finset I}
variable {U V T M b : ℝ}

lemma residual_bad (u : I → ℝ) {i : I} (hi : i ∉ s)
    (hh : Bad u (insert i s) L b) :
    0 < b + root (u i) - L*(credit u (insert i s)-credit u s) ∧
    Bad u s L (b + root (u i) - L*(credit u (insert i s)-credit u s)) := by
  constructor
  · have hv := hh {i} (by simp) (by simp)
    rw [sdiff_singleton_eq_erase,erase_insert hi,pay,sum_singleton] at hv
    exact sub_pos.mpr hv
  intro t ht hne
  have hd : insert i s \ insert i t = s \ t := by
    ext j
    by_cases hj : j = i
    · subst j; simp [hi]
    simp [hj]
  have hit : i ∉ t := fun h => hi (ht h)
  have hv := hh (insert i t) (insert_subset_insert i ht) (insert_nonempty ..)
  rw [hd,show pay u (insert i t) = root (u i) + pay u t from sum_insert hit] at hv
  linarith only [hv]

lemma suffix_dual (hu : ∀ i, 0 ≤ u i) (hp : 0 < P) (hl : 0 < L)
    (ht : T ≤ P) (ht' : 13/1000*P ≤ T)
    (hs : ∀ i ∈ s, Real.sqrt (u i) ≤ 150/10000*P)
    (hr : T ≤ total u r) (hr' : ∀ i ∈ r, L^3*Real.sqrt (u i) ≤ 27/16*(2*T-20/100*P))
    (hsupp : r ⊆ s ∨ ∀ i ∈ s, L^3*Real.sqrt (u i) ≤ 27/16*(2*T-20/100*P))
    (hb : 0 ≤ b) (hm : ∀ i ∈ s, root (u i) ≤ M) (hh : Bad u s L b) :
    L^3 * mass u s + premium P T (total u s) ≤ 27/16*(total u s)^2 + 3*L^3*b*M^2 := by
  induction s using Finset.induction_on_max_value (fun i => root (u i)) generalizing M b with
  | empty =>
    have ht0 : 0 ≤ T := (show 0 ≤ 13/1000*P by positivity).trans ht'
    simp only [mass,total,sum_empty,premium,min_eq_left ht0,mul_zero,zero_add,
      max_eq_right (show 0-(T-13/1000*P) ≤ 0 by linarith only [ht'])]
    positivity
  | insert i s hi hmax ih =>
    obtain ⟨hb',hn⟩ := residual_bad u hi hh
    have hq := total_nn u s
    have htlen : total u (insert i s) = Real.sqrt (u i)+total u s := sum_insert hi
    have carry (h : L^3*Real.sqrt (u i) > 27/16*(2*T-20/100*P)) : r ⊆ s := by
      obtain hs'|hs' := hsupp
      · intro j hj
        exact (mem_insert.mp (hs' hj)).resolve_left (by
          rintro rfl
          exact h.not_ge (hr' j hj))
      exact False.elim (h.not_ge (hs' _ (mem_insert_self ..)))
    have hw : 4*L^3*u i + premium P T (total u (insert i s)) - premium P T (total u s) ≤
        3*L^4*(credit u (insert i s)-credit u s)*(root (u i))^2 +
        27/16*((total u (insert i s))^2-(total u s)^2) := by
      rcases le_or_gt (L^3*Real.sqrt (u i)) (27/16*(2*T-20/100*P)) with h|h
      · unfold credit
        rw [htlen]
        exact premium_step hp ht hq (hu i) hl (hs _ (mem_insert_self ..)) h
      have hk := hr.trans (show total u r ≤ total u s from
        sum_le_sum_of_subset_of_nonneg (carry h) (fun _ _ _ => Real.sqrt_nonneg _))
      have hk' : T ≤ total u (insert i s) := htlen.symm ▸
        hk.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      unfold premium credit
      rw [min_eq_right hk,min_eq_right hk',add_sub_cancel_right]
      exact slice hl.le (hu i) hq htlen
    have hk := ih (fun j hj => hs j (mem_insert_of_mem hj)) ?_ hb'.le hmax hn
    · have hm' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (root_nn (hu i))
        (hm i (mem_insert_self ..)) 2) (show 0 ≤ 3*L^3*b by positivity)
      rw [show mass u (insert i s) = u i + mass u s from sum_insert hi]
      linarith only [hw,hk,hm',congrArg (fun x => L^3*x) (root_cube (hu i))]
    rcases le_or_gt (L^3*Real.sqrt (u i)) (27/16*(2*T-20/100*P)) with h|h
    · right
      intro j hj
      have hx := pow_le_pow_left₀ (root_nn (hu j)) (hmax j hj) 3
      rw [root_cube (hu j),root_cube (hu i)] at hx
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) (pow_nonneg hl.le _)).trans h
    exact .inl (carry h)

lemma Profile.large (h : Profile u s L P U) (hr : r ⊆ s)
    (ht : 13/1000*P ≤ total u r) :
    ∃ i ∈ r, (2*total u r-20/100*P)*U ≤ P^2*Real.sqrt (u i) := by
  have hp := h.positive
  have hu := h.active
  have ht' : total u r ≤ P := h.length ▸
    (show total u r ≤ total u s from sum_le_sum_of_subset_of_nonneg hr
      fun _ _ _ => Real.sqrt_nonneg _)
  have hs (i) (hi : i ∈ s) : Real.sqrt (u i) ≤ 150/10000*P := by
    apply le_of_mul_le_mul_right _ hp
    have hx := h.atom hi
    have hd := h.small
    linarith only [hx,hd,show 0 < P^2 by positivity]
  by_contra! hf
  have he (i) (hi : i ∈ r) :
      L^3*Real.sqrt (u i) ≤ 27/16*(2*total u r-20/100*P) := by
    apply le_of_mul_le_mul_right _ hu
    linarith only [hf i hi,mul_le_mul_of_nonneg_right h.upper (Real.sqrt_nonneg (u i))]
  obtain ⟨M,hM⟩ := (s.finite_toSet.image (fun i => root (u i))).bddAbove
  have hk := suffix_dual h.nonneg hp h.pos ht' ht hs le_rfl he (.inl hr)
    (le_refl (0:ℝ)) (fun i hi => hM ⟨i,hi,rfl⟩) h.bad
  rw [h.length,h.weight,premium,min_eq_right ht',max_eq_left (by linarith only [hp])] at hk
  have hlo := h.lower
  unfold discount at hlo
  linarith only [hk,hlo,sq_pos_of_pos hp]

end CondensedDeep
