import AffineShiftedStrip.AbsoluteMass

namespace AffineShiftedStrip
open Polynomial Filter Asymptotics
noncomputable section
set_option maxHeartbeats 1200000

namespace Binary
abbrev RingPoly := Polynomial (ZMod 2)

theorem squarefreeDivides (f h : RingPoly) (hs : Squarefree f)
    (all : ∀ p : RingPoly, Prime p → p ∣ f → p ∣ h) : f ∣ h := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hs.ne_zero rfl).elim
  | h₂ x hu => exact hu.dvd
  | h₃ x p _ hp ih =>
    have hr : ¬p ∣ x := fun hd => hp.not_isUnit (hs p (mul_dvd_mul_left p hd))
    have hcop := hp.irreducible.coprime_iff_not_dvd.mpr hr
    exact hcop.isRelPrime.mul_dvd (all p hp (dvd_mul_right p x))
      (ih hs.of_mul_right fun q hq hd => all q hq (dvd_mul_of_dvd_right hd p))

theorem frobeniusSquarefree (k : ℕ) (hk : 0 < k) :
    Squarefree ((X : RingPoly)^(2^k)-X) := by
  apply Separable.squarefree
  rw [separable_def,derivative_sub,derivative_X_pow,derivative_X]
  have he : ((2^k:ℕ):ZMod 2) = 0 := by
    rw [Nat.cast_pow, show ((2:ℕ):ZMod 2) = 0 by decide, zero_pow hk.ne']
  rw [he,map_zero,zero_mul,zero_sub]
  exact isCoprime_one_right.neg_right

/-- An elementary small prime bound with no prime polynomial theorem. -/
theorem shortPrime (h : RingPoly) (hh : h ≠ 0) :
    ∃ p : RingPoly, p.Monic ∧ Prime p ∧ ¬p ∣ h ∧
      p.natDegree ≤ Nat.log 2 h.natDegree + 1 := by
  let k := Nat.log 2 h.natDegree + 1
  have hk : 0 < k := by unfold k; omega
  let F : RingPoly := X^(2^k)-X
  have hn : ¬F ∣ h := by
    intro hd
    have hl := natDegree_le_of_dvd hd hh
    rw [show F = X^(2^k)-X by rfl, natDegree_X_pow_sub_X (one_lt_pow₀ (by decide) hk.ne')] at hl
    exact not_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h.natDegree) hl
  have nex := mt (squarefreeDivides F h (frobeniusSquarefree k hk)) hn
  push Not at nex
  obtain ⟨p,hp,hd,nh⟩ := nex
  let q := normalize p
  have ha : Associated q p := normalize_associated _
  have hp' := ha.symm.irreducible hp.irreducible
  have hd' : q ∣ (X:RingPoly)^(Nat.card (ZMod 2)^k)-X := by
    rw [Nat.card_eq_fintype_card,ZMod.card]
    exact ha.dvd.trans hd
  exact ⟨q,monic_normalize hp.ne_zero,hp'.prime,
    fun d => nh (ha.symm.dvd.trans d),Nat.le_of_dvd hk (hp'.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hd')⟩

theorem minimalDegree (h : RingPoly) (hh : h ≠ 0) :
    ∃ p : RingPoly, p.Monic ∧ Prime p ∧ ¬p ∣ h ∧
      p.natDegree ≤ Nat.log 2 h.natDegree + 1 ∧
      ∀ q : RingPoly, q.Monic → Prime q → ¬q ∣ h → p.natDegree ≤ q.natDegree := by
  classical
  obtain ⟨q,hq,hq',hn,hl⟩ := shortPrime h hh
  have he : ∃ n : ℕ, ∃ p : RingPoly, p.Monic ∧ Prime p ∧ ¬p ∣ h ∧ p.natDegree = n :=
    ⟨_,q,hq,hq',hn,rfl⟩
  obtain ⟨p,hp,hp',hn',hd⟩ := Nat.find_spec he
  refine ⟨p,hp,hp',hn',?_,fun r hr hr' hh' => ?_⟩
  · rw [hd]; exact (Nat.find_min' he ⟨q,hq,hq',hn,rfl⟩).trans hl
  rw [hd]; exact Nat.find_min' he ⟨r,hr,hr',hh',rfl⟩

theorem degreeSmall (g : ℕ → ℝ) (g0 : ∀ d, 1 ≤ g d)
    (hg : ∀ d, g d ≤ (Nat.log 2 d:ℝ)+1) :
    g =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  have hl := Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := (hl.const_mul_left (Real.log 2)⁻¹).add
    (isLittleO_const_id_atTop (1:ℝ) |>.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply Asymptotics.IsBigO.trans_isLittleO _ hs
  refine IsBigO.of_bound 1 (Eventually.of_forall fun d => ?_)
  have hh := Real.natLog_le_logb d 2
  rw [Nat.cast_ofNat,Real.logb,div_eq_inv_mul] at hh
  simp only [Function.comp_apply,one_mul,Real.norm_eq_abs]
  rw [abs_of_nonneg (show 0 ≤ g d by linarith [g0 d])]
  exact (hg d).trans ((add_le_add_left hh 1).trans (le_abs_self _))

theorem allModuli (a : ℝ) (ha : 0 < a) (g : ℕ → ℝ)
    (g0 : ∀ d, 1 ≤ g d) (hg : ∀ d, g d ≤ (Nat.log 2 d:ℝ)+1) :
    (∀ᶠ d : ℕ in atTop, 3*g d < (d:ℝ)) ∧
    Tendsto (fun d : ℕ => g d^2/4 * (2:ℝ)^(2*a*d-(3*a+3/2)*g d)) atTop atTop := by
  have hs := degreeSmall g g0 hg
  refine ⟨?_,resonanceDiverges a ha g g0 hs⟩
  filter_upwards [hs.def (by norm_num : (0:ℝ)<1/4),eventually_ge_atTop 1] with d hd hd'
  rw [Real.norm_of_nonneg (by linarith [g0 d] : 0 ≤ g d),
    Real.norm_of_nonneg (Nat.cast_nonneg d)] at hd
  linarith [g0 d]

end Binary
end
end AffineShiftedStrip
