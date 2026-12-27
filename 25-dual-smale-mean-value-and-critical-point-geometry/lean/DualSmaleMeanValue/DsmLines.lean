module
public import DualSmaleMeanValue.DsmSupport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

/-- Positivity of beta moments follows from formal integration by parts. -/
lemma beta_pos (k n : ℕ) : 0 < (area (X^k * (1-X)^n)).re := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, one_mul]
    have h := congrArg Complex.re (area_at_one n)
    simp only [mul_re,add_re,add_im,natCast_re,natCast_im,one_im,one_re,
      zero_add,zero_mul,sub_zero] at h
    exact pos_of_mul_pos_right (by rw [h]; norm_num :
      (0:ℝ) < ((n:ℝ)+1) * (area ((1-X)^n)).re) (by positivity)
  | succ k ih =>
    have h := area_der (X^(k+1) * (1-X)^(n+1))
    rw [derivative_mul, derivative_X_pow, derivative_pow, map_sub, derivative_one,
      derivative_X, zero_sub, mul_neg_one, mul_neg, mul_left_comm (X^(k+1) : ℂ[X]),
      mul_assoc, map_add, area_scale, map_neg, area_scale] at h
    simp only [Nat.add_sub_cancel, eval_mul, eval_pow, eval_sub, eval_one, eval_X,
      sub_self, zero_pow (Nat.succ_ne_zero _), one_pow, one_mul, zero_mul, sub_zero] at h
    have e := congrArg Complex.re h
    simp only [add_re,neg_re,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,zero_re] at e
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ ((n+1:ℕ):ℝ))
    linarith [mul_pos (by positivity : 0 < ((k+1:ℕ):ℝ)) (ih (n+1))]

lemma line_moment (s : Multiset ℂ) (hs : ∀ w ∈ s, w.im = 0 ∧ w.re ≤ 1)
    (k n : ℕ) : (area (X^k * (1-X)^(n+s.card))).re ≤
       (area (X^k * (1-X)^n * factors s)).re ∧
       ((area (X^k * (1-X)^n * factors s)).re ≤
          (area (X^k * (1-X)^(n+s.card))).re → ∀ w ∈ s, w = 1) := by
  induction s using Multiset.induction_on generalizing k n with
  | empty => simp [factors]
  | @cons w s ih =>
    have hw := hs w (Multiset.mem_cons_self _ _)
    have h : ∀ u ∈ s, u.im = 0 ∧ u.re ≤ 1 := fun u hu => hs u (Multiset.mem_cons_of_mem hu)
    obtain ⟨h1,h2⟩ := ih h k (n+1)
    have hpos := (beta_pos _ _).trans_le (ih h (k+1) n).1
    have e : (X:ℂ[X])^k * (1-X)^n * factors (w ::ₘ s) =
        X^k * (1-X)^(n+1) * factors s +
        C (1-w) * (X^(k+1)*(1-X)^n * factors s) := by
      rw [factors_cons, map_sub, map_one]; ring
    rw [e, map_add, area_scale, add_re, mul_re, sub_im, one_im, hw.1, sub_self,
      zero_mul, sub_zero, sub_re, one_re, Multiset.card_cons,
      show n + (s.card + 1) = n+1+s.card by omega]
    have hp := mul_nonneg (sub_nonneg.mpr hw.2) hpos.le
    refine ⟨by linarith, fun he u hu => ?_⟩
    rcases Multiset.mem_cons.mp hu with rfl | hu
    · have heq : 1 - u.re ≤ 0 := nonpos_of_mul_nonpos_left (by linarith) hpos
      exact Complex.ext (by rw [one_re]; linarith [hw.2]) (by rw [hw.1,one_im])
    · exact h2 (by linarith) u hu

theorem collinear {P : ℂ[X]} {d : ℕ} (h : Normal P d) (hd : 2 ≤ d)
    (hline : ∀ z a : ℂ, Crit P z → Crit P a → (z/a).im = 0) : Sharp P d := by
  obtain ⟨z,hz,hmin⟩ := h.nearest hd
  obtain ⟨s,hs,he,hq⟩ := h.secant hz
  have hs' (a : ℂ) (ha : a ∈ s) : Crit P a := (mem_roots h.der_ne).mp
    (by rw [he]; exact Multiset.mem_cons_of_mem ha)
  let T := s.map fun a => z/a
  have ht : ∀ w ∈ T, w.im = 0 ∧ w.re ≤ 1 := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hw
    have hc := hs' a ha
    exact ⟨hline z a hz hc, (re_le_norm _).trans (by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr (h.crit_ne hc))).mpr (hmin a hc))⟩
  by_cases hl : 1/(d:ℝ) < ‖P.eval z/z‖
  · exact Or.inl ⟨z,h.crit_ne hz,hz,hl⟩
  have ht' : 1+T.card+1 = d := by simp only [T,Multiset.card_map,hs]; omega
  have e : area ((1-X)^(1+T.card)) = 1/(d:ℂ) := by
    apply (eq_div_iff (by exact_mod_cast (show d ≠ 0 by omega))).mpr
    rw [mul_comm, ← ht']
    push_cast
    simpa only [Nat.cast_add,Nat.cast_one] using area_at_one (1+T.card)
  have hall := (line_moment T ht 0 1).2
  rw [pow_zero, one_mul, pow_one, one_mul, e] at hall
  have hq' : (P.eval z/z).re ≤ 1/(d:ℝ) := (re_le_norm _).trans (not_lt.mp hl)
  rw [hq] at hq'
  have hall' := hall (by simpa [T] using hq')
  refine Or.inr ⟨_,inv_ne_zero (h.crit_ne hz),h.coincident hd hz ?_⟩
  rw [he]
  intro a ha
  rcases Multiset.mem_cons.mp ha with rfl | ha
  · rfl
  exact ((div_eq_one_iff_eq (h.crit_ne (hs' a ha))).mp
    (hall' _ (Multiset.mem_map.mpr ⟨a,ha,rfl⟩))).symm

theorem real_critical {P : ℂ[X]} {d : ℕ} (h : Normal P d) (hd : 2 ≤ d)
    (hr : ∀ z : ℂ, Crit P z → z.im = 0) : Sharp P d := by
  apply collinear h hd
  intro z a hz ha
  simp [div_im,hr z hz,hr a ha]

#print axioms beta_pos
#print axioms line_moment
#print axioms collinear
#print axioms real_critical

end DualSmaleMeanValue
