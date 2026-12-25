import CondensedDeep.IdentityIteration
import CondensedDeep.IdentityTailAny

/-! The cubic upper bound for the half-nuclear identity exponent.
The tensor argument uses the infimum of the finite bills only. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

noncomputable section
open Module Finset
open CondensedAnalytic.OperatorIdeals
namespace CondensedDeep.Feedback
open Bootstrap Grass Envelope
open scoped Classical

lemma first_width (r : ℕ) : Bootstrap.width (7/18) r = Limit.width r := by
  rw [Bootstrap.width,Limit.width,exact_peak.1,
    show 435/278*(r:ℝ)^2 = ((435*r^2:ℕ):ℝ)/278 by push_cast; ring,
    Nat.floor_div_ofNat,Nat.floor_natCast]

theorem finite_seed : Tensor.expn ≤ 1148/713 := by
  rw [← exact_peak.2.1]
  refine expn_le _ le_rfl (by norm_num) ?_
  intro r hr
  refine ⟨Identity.constant r,fun q hq hq' hs hb => ?_⟩
  let _ : Fact q.Prime := ⟨hq⟩
  rw [Bootstrap.dim,first_width,← show Limit.dim r = r^2 + Limit.width r from rfl]
  have h := Identity.finite hr hq' hs hb
  have hnn : 0 ≤ Identity.constant r * (q:ℝ)^(Limit.dim r + Limit.width r + 32) := by
    obtain ⟨_,_,_,_,_,hc⟩ := h
    exact (sq_nonneg _).trans hc
  exact ⟨Fin (Limit.dim r) → ZMod q,inferInstance,inferInstance,_,by simp [ZMod.card],hnn,h,le_rfl⟩

def fixed (a C : ℝ) (r : ℕ) :=
  2 * (Descent.factor (r+1) * lead r C +
    ((r:ℝ)^2+1)^2 * Varying.spill (Bootstrap.width a r) r)

theorem finite {r q : ℕ} [Fact q.Prime] {a C : ℝ} (ha : 7/18 ≤ a) (ha' : a ≤ 2/5)
    (hC : 0 ≤ C) (hs : supply a C) (hr : 1 ≤ r) (hq : 11 ≤ q)
    (hsize : 4*r ≤ q) (hbig : 2*(2*r+1)^8 < q) :
    C3.HalfCost (C3.eye (ι := Fin (Bootstrap.dim a r) → ZMod q))
      (fixed a C r * (q:ℝ)^(Bootstrap.dim a r + Bootstrap.width a r + 32)) := by
  let V := Fin (2*r) → ZMod q
  let G := Fin (Bootstrap.dim a r) → ZMod q
  have hv : finrank (ZMod q) V = 2*r := by simp [V]
  have hn : Fintype.card G = q^Bootstrap.dim a r := by simp [G,ZMod.card]
  have hq' : 3 ≤ q := by omega
  obtain ⟨A,_,hA⟩ := family q G V (by rw [hv]; omega) r
  rw [hv] at hA
  let W (i j : G) := (invariantSpaces r (A i-A j)).card
  let H := Fintype.card (Spaces q V r)
  have hH : q^(r^2) ≤ H := spaces_lower hq' hv
  have hH' : H ≤ 2*q^(r^2) := by
    have h := subspace_count hq' hv (show r ≤ 2*r by omega)
    rw [Nat.card_eq_fintype_card,show 2*r-r = r by omega,← pow_two] at h
    exact h
  have he (i : G) : W i i = H := by unfold W; rw [sub_self,count_diag]
  have hc (i j : G) : W i j ≤ H := count_upper _ _
  have hm := leading ha ha' hC hs hq hr hv (fun i => A i)
  rw [hn,Nat.cast_pow] at hm
  have hm' : C3.HalfCost (fun i j => (W i j:ℝ)/H)
      ((Descent.factor (r+1)*lead r C) * (q:ℝ)^(Bootstrap.dim a r + Bootstrap.width a r + 32)) := by
    refine hm.mono ?_
    have hp := Descent.factor_nn (r+1)
    have hu := lead_nn hC r
    have hq₁ : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    rw [pow_add,pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq₁)) (by positivity))
    exact le_of_eq (by ring)
  have hs' (j : G) (b : ℕ) : ((univ.erase j).filter
      (fun i => b ≤ W i j)).card * b^3 ≤ 2*(2*r+1)^8 * Fintype.card G := by
    convert! hA j b using 1
    congr 2
    ext x
    simp [W]
  have h := correct_error hq hH hH' he hc hm'
    (fun t ht => Varying.tail_cost (w := Bootstrap.width a r) hq hbig hn hH hs' t ht)
  refine h.mono ?_
  exact le_of_eq (by unfold fixed Varying.dim Bootstrap.dim; ring)

theorem improve {a : ℝ} (ha : 7/18 ≤ a) (ha' : a ≤ 2/5) (hs : a < 2-Tensor.expn) :
    Tensor.expn ≤ Envelope.update a := by
  obtain ⟨C,hC,hb⟩ := Tensor.tensor a (by linarith)
  refine expn_le a ha ha' ?_
  intro r hr
  refine ⟨fixed a C r,fun q hq hq' hsize hbig => ?_⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have h := finite ha ha' hC hb hr hq' hsize hbig
  have hnn : 0 ≤ fixed a C r * (q:ℝ)^(Bootstrap.dim a r + Bootstrap.width a r + 32) := by
    obtain ⟨_,_,_,_,_,hc⟩ := h
    exact (sq_nonneg _).trans hc
  exact ⟨Fin (Bootstrap.dim a r) → ZMod q,inferInstance,inferInstance,_,by simp [ZMod.card],
    hnn,h,le_rfl⟩

lemma seed_strict : Tensor.expn < 29/18 := finite_seed.trans_lt (by norm_num)

lemma self_bound (h : 8/5 ≤ Tensor.expn) :
    Tensor.expn ≤ Envelope.update (2-Tensor.expn) :=
  update_closed h seed_strict (fun _ ha hb => improve ha (by linarith) hb)

theorem decimal_upper : C3.exponent < 1610045631011/1000000000000 :=
  Tensor.lower.trans_lt (decimal_cut seed_strict.le self_bound)

theorem cubic_upper {x : ℝ} (hx : 8/5 ≤ x) (h : 10*x^3-30*x^2+23*x-1 = 0) :
    C3.exponent ≤ x := by
  refine Tensor.lower.trans ?_
  by_contra! ht
  have hl := hx.trans ht.le
  have he := update_cubic hl seed_strict.le (self_bound hl)
  have hu := cubic_increasing hx ht
  exact (not_lt_of_ge he) ((show cubic x = 0 from h) ▸ hu)

theorem range :
    ∃! x : ℝ, 8/5 ≤ x ∧ x ≤ 29/18 ∧ 10*x^3-30*x^2+23*x-1 = 0 ∧
      (3:ℝ)/2 ≤ C3.exponent ∧ C3.exponent ≤ x ∧ x < 1610045631011/1000000000000 := by
  obtain ⟨x,⟨hx,hy,hz⟩,hu⟩ := unique_root
  refine ⟨x,⟨hx,hy,hz,C3.new_range.1,cubic_upper hx hz,?_⟩,?_⟩
  · by_contra! h
    have he : 0 < cubic (1610045631011/1000000000000) := by norm_num [cubic]
    rcases h.eq_or_lt with h'|h'
    · rw [h'] at he; exact hz.not_gt he
    exact hz.not_gt (he.trans (cubic_increasing (by norm_num) h'))
  exact fun y h => hu y ⟨h.1,h.2.1,h.2.2.1⟩

end CondensedDeep.Feedback
