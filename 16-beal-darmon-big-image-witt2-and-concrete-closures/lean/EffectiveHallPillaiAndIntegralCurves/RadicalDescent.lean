import Mathlib
import EffectiveHallPillaiAndIntegralCurves.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.RadicalDescent

noncomputable def L (n : ℕ) : ℝ := Real.log (n : ℝ)

theorem nonneg (n : ℕ) : 0 ≤ L n := Real.log_natCast_nonneg n

theorem mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : L a ≤ L b :=
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

theorem product {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : L (a*b) = L a + L b := by
  unfold L
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

theorem power (x n : ℕ) : L (x^n) = n * L x := by
  simp only [L, Nat.cast_pow, Real.log_pow]

theorem detect {a b c R : ℕ} (hr : 0 < R)
    (h : ∀ p : ℕ, p.Prime → p ∣ a ∨ p ∣ b ∨ p ∣ c → p ∣ R) :
    Interfaces.rad (a*b*c) ∣ R := by
  apply (Nat.prod_primeFactors_dvd_iff hr.ne').mpr
  intro p hp
  obtain ⟨pr, hm, _⟩ := Nat.mem_primeFactors.mp hp
  rw [pr.dvd_mul, pr.dvd_mul, or_assoc] at hm
  exact Nat.mem_primeFactors.mpr ⟨pr, h p pr hm, hr.ne'⟩

theorem primitive (abc : Interfaces.EffectiveABC) {e : ℝ} (he : 0 < e)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : a.Coprime b) (hs : a+b=c) (hr : 0 < R)
    (h : ∀ p : ℕ, p.Prime → p ∣ a ∨ p ∣ b ∨ p ∣ c → p ∣ R) :
    L c ≤ L (Interfaces.threshold e) + (1+e)*L R := by
  have H := abc.estimate e he a b c ha hb hc hp hs
  rcases le_max_iff.mp H with hT | hR
  · exact le_add_of_le_of_nonneg (mono hc (by exact_mod_cast hT))
      (mul_nonneg (by linarith) (nonneg _))
  · have dr := Nat.le_of_dvd hr (detect hr h)
    have pr := Interfaces.radPos (a*b*c)
    have step : (c : ℝ) ≤ (R : ℝ)^(1+e) :=
      hR.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast dr) (by linarith))
    have hl := Real.log_le_log (by positivity : 0 < (c : ℝ)) step
    rw [Real.log_rpow (by positivity)] at hl
    exact le_add_of_nonneg_of_le (nonneg _) hl

/-- The factor removed from the third term is retained in the support budget. -/
theorem reduce (abc : Interfaces.EffectiveABC) {e : ℝ} (he : 0 < e)
    {u d t R : ℕ} (hu : 0 < u) (hd : 0 < d) (hs : u+d=t) (hr : 0 < R)
    (h : ∀ p : ℕ, p.Prime → p ∣ u ∨ p ∣ d / u.gcd d ∨ p ∣ t → p ∣ R) :
    L t ≤ L (u.gcd d) + L (Interfaces.threshold e) + (1+e)*L R := by
  let g := u.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hu
  have ha : g ∣ u := Nat.gcd_dvd_left _ _
  have hb : g ∣ d := Nat.gcd_dvd_right _ _
  have ht : 0 < t := by omega
  have hc : g ∣ t := hs ▸ Nat.dvd_add ha hb
  have hs' : u/g + d/g = t/g := by rw [← Nat.add_div_of_dvd_left hb, hs]
  have hq := Nat.div_pos (Nat.le_of_dvd ht hc) hg
  have r := primitive abc he (Nat.div_pos (Nat.le_of_dvd hu ha) hg)
    (Nat.div_pos (Nat.le_of_dvd hd hb) hg) hq (Nat.coprime_div_gcd_div_gcd hg)
    hs' hr (fun p pr hp => h p pr (hp.imp (fun h₁ => h₁.trans (Nat.div_dvd_of_dvd ha))
      (Or.imp id (fun h₁ => h₁.trans (Nat.div_dvd_of_dvd hc)))))
  have ht' := product hg hq
  rw [Nat.mul_div_cancel' hc] at ht'
  change L t ≤ L g + _ + _
  linarith

theorem gap (abc : Interfaces.EffectiveABC) {e : ℝ} (he : 0 < e)
    {u d t R : ℕ} (hu : 0 < u) (hd : 0 < d) (hs : u+d=t) (hr : 0 < R)
    (h : ∀ p : ℕ, p.Prime → p ∣ u ∨ p ∣ t → p ∣ R) :
    L t + e*L (u.gcd t) ≤ L (Interfaces.threshold e) + (1+e)*(L R + L d) := by
  have hb := Nat.gcd_dvd_right u d
  have hg := Nat.gcd_pos_of_pos_left d hu
  have hq := Nat.div_pos (Nat.le_of_dvd hd hb) hg
  have r := reduce abc he hu hd hs (Nat.mul_pos hr hq) (by
    intro p pr hp
    rcases hp with h₁ | h₂ | h₃
    · exact dvd_mul_of_dvd_left (h p pr (Or.inl h₁)) _
    · exact dvd_mul_of_dvd_right h₂ _
    · exact dvd_mul_of_dvd_left (h p pr (Or.inr h₃)) _)
  rw [product hr hq] at r
  have hq' := product hg hq
  rw [Nat.mul_div_cancel' hb] at hq'
  rw [show u.gcd t = u.gcd d by rw [← hs, Nat.add_comm, Nat.gcd_add_self_right]]
  linarith [congrArg (fun z : ℝ => e*z) hq']

end EffectiveHallPillaiAndIntegralCurves.RadicalDescent

#print axioms EffectiveHallPillaiAndIntegralCurves.RadicalDescent.nonneg
#print axioms EffectiveHallPillaiAndIntegralCurves.RadicalDescent.mono
#print axioms EffectiveHallPillaiAndIntegralCurves.RadicalDescent.product
#print axioms EffectiveHallPillaiAndIntegralCurves.RadicalDescent.power
#print axioms EffectiveHallPillaiAndIntegralCurves.RadicalDescent.detect
#print axioms EffectiveHallPillaiAndIntegralCurves.RadicalDescent.primitive
#print axioms EffectiveHallPillaiAndIntegralCurves.RadicalDescent.reduce
#print axioms EffectiveHallPillaiAndIntegralCurves.RadicalDescent.gap
