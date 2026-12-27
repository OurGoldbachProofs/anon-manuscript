module
public import DualSmaleMeanValue.DsmBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

/-- Separation of the images of exterior points by a fractional linear map. -/
lemma exterior {z w r : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hr : 1 ≤ ‖r‖)
    (hnz : w ≠ z) (hne : r ≠ z) :
    0 ≤ ((1-z*conj w)*(1+(w-z)*(1/(z-r)))).re ∧
    (1 < ‖r‖ → 0 < ((1-z*conj w)*(1+(w-z)*(1/(z-r)))).re) := by
  let s := 1+(w-z)*(1/(z-r))
  have he : s*z-w = (s-1)*r := by
    dsimp [s]
    have e : z-r ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp
    ring
  have gap : 2*((1-z*conj w)*s).re = (‖r‖^2-1)*‖s-1‖^2 +
      (1-‖z‖^2)*‖s‖^2 + (1-‖w‖^2) := by
    have eq := congrArg (fun a : ℂ => ‖a‖^2) he
    simp only [norm_mul, mul_pow, Complex.sq_norm, normSq_sub, map_mul,
      map_one, mul_one] at eq ⊢
    rw [sub_mul, one_mul, sub_re, mul_right_comm z, mul_comm z s]
    linarith
  have t0 : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have t1 : 0 ≤ 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have t2 : 0 ≤ ‖r‖^2-1 := by nlinarith
  constructor
  · change 0 ≤ ((1-z*conj w)*s).re
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
    rw [gap]
    positivity
  · intro h
    have t3 : 0 < ‖r‖^2-1 := by nlinarith
    have sne : s-1 ≠ 0 := by
      intro e
      rw [sub_eq_zero.mp e, one_mul, sub_self, zero_mul] at he
      exact hnz (sub_eq_zero.mp he).symm
    change 0 < ((1-z*conj w)*s).re
    apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 2)
    rw [gap]
    positivity

lemma polar_weight {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hne : w ≠ z) :
    0 < (1-z*conj w).re := by
  have h : 0 < ‖z-w‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) _
  rw [Complex.sq_norm, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq] at h
  rw [sub_re, one_re]
  nlinarith [norm_nonneg z, norm_nonneg w]

lemma polar_sum (s : Multiset ℂ) (A : ℂ) (f : ℂ → ℂ) (n : ℕ) (hn : s.card ≤ n)
    (ha : 0 < A.re) (hf : ∀ r ∈ s, 0 ≤ (A*(1+f r)).re)
    (he : (A * ((n:ℂ) + (s.map f).sum)).re ≤ 0) :
    s.card = n ∧ ∀ r ∈ s, (A*(1+f r)).re = 0 := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, add_zero, mul_re,
      natCast_re, natCast_im, mul_zero, sub_zero] at he
    have h : (n:ℝ) ≤ 0 := nonpos_of_mul_nonpos_right he ha
    simp [Nat.eq_zero_of_le_zero (by exact_mod_cast h : n ≤ 0)]
  | @cons r s ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have h := hf r (Multiset.mem_cons_self _ _)
      have e : A*((↑(n+1 : ℕ):ℂ) + ((r ::ₘ s).map f).sum) =
          A*(1+f r) + A*((n:ℂ) + (s.map f).sum) := by
        rw [Multiset.map_cons, Multiset.sum_cons, Nat.cast_succ]
        ring
      rw [e, add_re] at he
      obtain ⟨h1,h2⟩ := ih n (by simpa using hn)
        (fun x hx => hf x (Multiset.mem_cons_of_mem hx)) (by linarith)
      have hs : A*((n:ℂ) + (s.map f).sum) = (s.map fun x => A*(1+f x)).sum := by
        rw [Multiset.sum_map_mul_left, Multiset.sum_map_add]
        have hconst : (s.map (fun _ => (1 : ℂ))).sum = n := by
          rw [← h1, show (fun _ : ℂ => (1:ℂ)) = Function.const ℂ 1 from rfl,
            Multiset.map_const, Multiset.sum_replicate, nsmul_eq_mul, mul_one]
        rw [hconst]
      rw [hs] at he
      have hh (u : Multiset ℂ) : u.sum.re = (u.map Complex.re).sum := by
        induction u using Multiset.induction_on <;> simp_all only [Multiset.map_zero,
          Multiset.map_cons, Multiset.sum_zero, Multiset.sum_cons, add_re, zero_re]
      rw [hh] at he
      have he' : ((s.map fun x => A*(1+f x)).map Complex.re).sum = 0 := by
        rw [Multiset.map_map, Multiset.map_congr rfl
          (show ∀ x ∈ s, (Complex.re ∘ fun y => A*(1+f y)) x = Function.const ℂ 0 x from h2),
          Multiset.map_const, Multiset.sum_replicate, smul_zero]
      rw [he'] at he
      refine ⟨by simp [h1], ?_⟩
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · linarith
      · exact h2 x hx

theorem polar_obstruction {p : ℂ[X]} {z w : ℂ} {n : ℕ} (hp : p.natDegree ≤ n)
    (hn : 0 < n) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hroot : ∀ r : ℂ, p.eval r = 0 → 1 ≤ ‖r‖)
    (he : (n:ℂ) * p.eval z + (w-z) * p.derivative.eval z = 0)
    (h : p.eval z ≠ 0) :
    p.roots.card = n ∧ ∀ r ∈ p.roots, ‖r‖ ≤ 1 := by
  have pn : p ≠ 0 := by intro e; simp [e] at h
  have ne : w ≠ z := by
    rintro rfl
    rw [sub_self, zero_mul, add_zero] at he
    exact mul_ne_zero (by exact_mod_cast hn.ne') h he
  have key (r : ℂ) (hr : r ∈ p.roots) := exterior hz hw
    (hroot r ((mem_roots pn).mp hr)) ne (by rintro rfl; exact h ((mem_roots pn).mp hr))
  rw [(IsAlgClosed.splits _).natDegree_eq_card_roots] at hp
  have eq : (n:ℂ) + (p.roots.map fun r => (w-z)*(1/(z-r))).sum = 0 := by
    rw [Multiset.sum_map_mul_left, ← (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero h]
    field_simp
    linear_combination he
  obtain ⟨card, hh⟩ := polar_sum _ _ (fun r => (w-z)*(1/(z-r))) _ hp
    (polar_weight hz hw ne) (fun r hr => (key r hr).1) (by rw [eq, mul_zero, zero_re])
  exact ⟨card, fun r hr => le_of_not_gt fun hlt => (key r hr).2 hlt |>.ne' (hh r hr)⟩

#print axioms exterior
#print axioms polar_weight
#print axioms polar_sum
#print axioms polar_obstruction

end DualSmaleMeanValue
