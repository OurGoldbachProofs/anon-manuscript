import SerreUniformity.ShortWitness
import SerreUniformity.FibreBounds
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformity.PolarizationCut

open ShortWitness

/-- Any integer L majorizing log(2k) is sufficient. -/
def cutoff (u L : ℕ) := max (128^4) ((16*(u+1)*L)^2)

theorem logarithmicPart {p t D : ℝ} (ht : 128 < t) (hp : p = t^4)
    (hd : D ≤ Real.log (4*p)) : (43/40)*D + 19 < t/2 := by
  have h0 : 0 < t := by linarith
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ) < t/(2^7) by positivity)
  rw [Real.log_div h0.ne' (by norm_num), Real.log_pow] at h3
  rw [hp, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at hd
  norm_num at h3 hd
  linarith

theorem rootPart {t k L : ℝ} (ht : 0 < t) (hk : 0 ≤ k)
    (hd : Real.log (2*k) ≤ L) (hcut : (16*k*L)^2 < t^4) :
    Real.sqrt (2*2*k*Real.log (2*k)) < t/2 := by
  have hlt : 16*k*L < t^2 := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ (sq_nonneg t) h 2]
  apply (Real.sqrt_lt' (by positivity : 0 < t/2)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hd hk]

theorem smallRadius {p u L : ℕ} {t D : ℝ} (hp : (p:ℝ) = t^4)
    (ht : 0 ≤ t) (hd : D ≤ Real.log (4*p))
    (hL : Real.log (2*((u:ℝ)+1)) ≤ L) (hc : cutoff u L < p) :
    gm D 2 (u+1) < t := by
  unfold cutoff at hc
  have hc' : max ((128:ℝ)^4) ((16*((u:ℝ)+1)*L)^2) < t^4 := by
    rw [← hp]
    exact_mod_cast hc
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hc'
  have ht' : 128 < t := by
    by_contra! hn
    exact (not_lt_of_ge (pow_le_pow_left₀ ht hn 4)) ha
  have hx := logarithmicPart ht' hp hd
  have hy := rootPart (by linarith : 0 < t) (by positivity) hL hb
  unfold gm
  push_cast
  linarith

/-- The class is trivial in the imaginary quadratic extension.
An injective assignment on the short odd primes is the geometric input. -/
theorem shortMinima {P : Type*} [DecidableEq P] {p u L : ℕ} {t D : ℝ}
    {split : P → Prop} {w : P → ℝ}
    (hp : (p:ℝ) = t^4) (ht : 0 ≤ t) (hd : D ≤ Real.log (4*p))
    (hL : Real.log (2*((u:ℝ)+1)) ≤ L) (hc : cutoff u L < p)
    (gmInput : ShortChebotarev w split D 2)
    (two : P)
    (tag : P → Fin (u+1)) (odd : ∀ a, a ≠ two → split a → w a < t → tag a ≠ tag two)
    (inj : ∀ a b, a ≠ two → b ≠ two → split a → split b → w a < t → w b < t →
      tag a = tag b → a = b) : False := by
  have hr := smallRadius hp ht hd hL hc
  obtain ⟨s,hs,he⟩ := gmInput (u+1)
  have hw : ∀ x ∈ s, w x < t := fun x h => lt_of_le_of_lt (he x h).2 hr
  have hi : Set.InjOn tag (↑s : Set P) := by
    intro x hx y hy eq
    by_cases h : x = two
    · subst x
      by_contra hn
      exact odd y (Ne.symm hn) (he y hy).1 (hw y hy) eq.symm
    by_cases k : y = two
    · subst y
      exact (odd x h (he x hx).1 (hw x hx) eq).elim
    exact inj x y h k (he x hx).1 (he y hy).1 (hw x hx) (hw y hy) eq
  have hf := Finset.card_le_univ (s.image tag)
  rw [Finset.card_image_of_injOn hi, Fintype.card_fin] at hf
  exact (not_lt_of_ge hf) hs

end SerreUniformity.PolarizationCut

#print axioms SerreUniformity.PolarizationCut.logarithmicPart
#print axioms SerreUniformity.PolarizationCut.rootPart
#print axioms SerreUniformity.PolarizationCut.smallRadius
#print axioms SerreUniformity.PolarizationCut.shortMinima
