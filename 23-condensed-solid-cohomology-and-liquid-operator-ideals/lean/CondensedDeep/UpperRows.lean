import CondensedDeep.UpperBudget

/-! Extract a prefix of prescribed cardinality by the variable multiplier bound. -/
noncomputable section

namespace CondensedDeep
open CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {P Q a L : ℝ}
variable {I : Type} [DecidableEq I] {u : I → ℝ} {s r : Finset I}
variable {U M b : ℝ}

lemma Profile.prefix (h : Profile u s L P U) (hr : r ⊆ s) (n : ℕ)
    (hlen : 7/10*P^2 + 2001/1000*n*U ≤ total u r*P)
    (hb : 0 ≤ b) (hm : ∀ i ∈ r, root (u i) ≤ M) (hh : Bad u r L b) :
    ∃ p ⊆ r, p.card = n ∧
      P^2*(L^3*mass u r-27/16*(total u r)^2-3*L^3*b*M^2) +
      27/16/50*(n*U*P*(2*total u r-P/80)-2001/1000*(n:ℝ)^2*U^2-P^3*total u p) ≤ 0 := by
  induction n generalizing r M b with
  | zero =>
    have hp := h.positive
    have hn : r.Nonempty := nonempty_of_ne_empty (by
      intro hz
      rw [hz,total,sum_empty] at hlen
      push_cast at hlen
      linarith only [hlen,sq_pos_of_pos hp])
    have hx := bad_bound h.nonneg h.pos r hn
      (fun i hi => positive_of_bad h.nonneg h.pos h.bad i (hr hi)) hb hm hh
    refine ⟨∅,empty_subset _,rfl,?_⟩
    simp only [total, sum_empty, Nat.cast_zero,zero_mul,zero_pow,mul_zero,
      sub_zero,add_zero,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by
      unfold total at hx
      linarith only [hx])
  | succ n ih =>
    have hp := h.positive
    have hu := h.active
    have hl := h.pos
    push_cast at hlen
    have ht : 7/10*P ≤ total u r := by
      apply le_of_mul_le_mul_right _ hp
      linarith only [hlen,hu,show 0 ≤ (n:ℝ)*U by positivity]
    obtain ⟨j,hj,hj'⟩ := h.large hr (by linarith only [ht,hp])
    obtain ⟨i,hi,hmax⟩ := exists_max_image r u ⟨j,hj⟩
    have hm' := h.atom (hr hi)
    have hlow : 6/5*U ≤ Real.sqrt (u i)*P := by
      apply le_of_mul_le_mul_right _ hp
      linarith only [hj',mul_le_mul_of_nonneg_right ht hu.le,
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmax _ hj)) (sq_nonneg P)]
    have he : Real.sqrt (u i)+total u (r.erase i) = total u r := add_sum_erase _ _ hi
    have hhigh : total u r ≤ P := h.length ▸
      (show total u r ≤ total u s from sum_le_sum_of_subset_of_nonneg hr
        fun _ _ _ => Real.sqrt_nonneg _)
    have hprice := local_price hp hu hl (h.nonneg i) (total_nn u _) he.symm hhigh h.upper hlow
    have hn := residual_bad u (notMem_erase i r) (by
      rw [insert_erase hi]
      exact hh : Bad u (insert i (r.erase i)) L b)
    rw [insert_erase hi] at hn
    have hmax' (k) (hk : k ∈ r.erase i) : root (u k) ≤ root (u i) :=
      root_mono (h.nonneg k) (hmax k (mem_of_mem_erase hk))
    obtain ⟨p,hp',hc,hb'⟩ := ih ((erase_subset i r).trans hr)
      (by linarith only [hlen,hm',congrArg (fun t => t*P) he]) hn.1.le hmax' hn.2
    have ht' : i ∉ p := fun hi => notMem_erase i r (hp' hi)
    refine ⟨insert i p,insert_subset hi (hp'.trans (erase_subset i r)),by simp [ht',hc],?_⟩
    rw [show total u (insert i p) = Real.sqrt (u i)+total u p from sum_insert ht']
    push_cast
    have hmass : u i + mass u (r.erase i) = mass u r := add_sum_erase _ _ hi
    have hm2 := pow_le_pow_left₀ (root_nn (h.nonneg i)) (hm i hi) 2
    unfold credit at hb'
    linarith only [hb',mul_le_mul_of_nonneg_right hprice hp.le,
      mul_le_mul_of_nonneg_left hm2 (show 0 ≤ P^2*L^3*b by positivity),
      mul_le_mul_of_nonneg_right hm' (show 0 ≤ (2*(n:ℝ)+1)*U by positivity),
      congrArg (fun t => t*(n:ℝ)*U*P) he,
      congrArg (fun t => L^3*P^2*t) hmass,
      congrArg (fun t => L^3*P^2*t) (root_cube (h.nonneg i))]

lemma Profile.top (h : Profile u s L P U) (n : ℕ) (hlen : n*U ≤ 111/1000*P^2) :
    ∃ p ⊆ s, p.card = n ∧
      n*U*P^2*(2-1/80)-2001/1000*(n:ℝ)^2*U^2-12/10000*P^4 ≤ P^3*total u p := by
  obtain ⟨M,hM⟩ := (s.finite_toSet.image (fun i => root (u i))).bddAbove
  have hp := h.positive
  obtain ⟨p,hp',hc,hb⟩ := h.prefix Subset.rfl n (by rw [h.length]; linarith only [hlen,sq_pos_of_pos hp])
    (le_refl (0:ℝ)) (fun i hi => hM ⟨i,hi,rfl⟩) h.bad
  rw [h.weight,h.length] at hb
  have ht := h.lower
  unfold discount at ht
  refine ⟨p,hp',hc,?_⟩
  linarith only [hb,mul_le_mul_of_nonneg_right ht (sq_nonneg P), show 0 < P^4 by positivity]

end CondensedDeep
