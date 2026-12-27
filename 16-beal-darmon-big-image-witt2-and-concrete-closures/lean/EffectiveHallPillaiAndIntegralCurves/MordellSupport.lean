import Mathlib
import EffectiveHallPillaiAndIntegralCurves.PillaiBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.MordellSupport

local notation "ℒ" => RadicalDescent.L

theorem sumCase (abc : Interfaces.EffectiveABC) {e : ℝ} (he : 0 < e)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a+b=c) (hr : 0 < R)
    (hp : ∀ p : ℕ, p.Prime → p ∣ a ∨ p ∣ b ∨ p ∣ c → p ∣ R) :
    ℒ c ≤ ℒ (a.gcd b) + ℒ (Interfaces.threshold e) + (1+e)*ℒ R := by
  apply RadicalDescent.reduce abc he ha hb hs hr
  intro p pr h
  exact hp p pr (h.imp id (Or.imp (fun h₁ => h₁.trans
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))) id))

theorem three (abc : Interfaces.EffectiveABC) {e : ℝ} (he : 0 < e)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a+b=c ∨ a+c=b ∨ b+c=a) (hr : 0 < R)
    (hp : ∀ p : ℕ, p.Prime → p ∣ a ∨ p ∣ b ∨ p ∣ c → p ∣ R) :
    ℒ (max (max a b) c) ≤ ℒ (a.gcd b) + ℒ (Interfaces.threshold e) + (1+e)*ℒ R := by
  rcases hs with h | h | h
  · rw [max_eq_right (by omega : max a b ≤ c)]
    exact sumCase abc he ha hb h hr hp
  · have g : a.gcd b = a.gcd c := by rw [← h, Nat.add_comm, Nat.gcd_add_self_right]
    rw [max_eq_right (by omega : a ≤ b), max_eq_left (by omega : c ≤ b), g]
    exact sumCase abc he ha hc h hr (fun p pr s => hp p pr (s.imp_right Or.symm))
  · have g : a.gcd b = b.gcd c := by
      rw [Nat.gcd_comm, ← h, Nat.add_comm, Nat.gcd_add_self_right]
    rw [max_eq_left (by omega : b ≤ a), max_eq_left (by omega : c ≤ a), g]
    exact sumCase abc he hb hc h hr (fun p pr s => hp p pr (by tauto))

theorem divisor {a b k w : ℕ} (hw : a.Coprime w)
    (hs : a+b=k*w^6 ∨ a+k*w^6=b ∨ b+k*w^6=a) : a.gcd b ∣ k := by
  apply ((hw.pow_right 6).of_dvd_left (Nat.gcd_dvd_left a b)).dvd_of_dvd_mul_right
  have l := Nat.gcd_dvd_left a b
  have r := Nat.gcd_dvd_right a b
  rcases hs with h | h | h
  · exact h ▸ Nat.dvd_add l r
  · apply (Nat.dvd_add_iff_right l).mpr
    rw [h]
    exact r
  · apply (Nat.dvd_add_iff_right r).mpr
    rw [h]
    exact l

theorem support {u v k w Q : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ k ∨ p ∣ w → p ∣ Q)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ u^3 ∨ p ∣ v^2 ∨ p ∣ k*w^6) :
    p ∣ u*v*Q := by
  rw [hp.dvd_mul] at hd
  rw [hp.dvd_mul, hp.dvd_mul]
  rcases hd with a | b | c | d
  · exact Or.inl (Or.inl (hp.dvd_of_dvd_pow a))
  · exact Or.inl (Or.inr (hp.dvd_of_dvd_pow b))
  · exact Or.inr (h p hp (Or.inl c))
  · exact Or.inr (h p hp (Or.inr (hp.dvd_of_dvd_pow d)))

noncomputable def mordellLimit (g Q : ℕ) : ℕ :=
  (g*Interfaces.threshold (1/12))^12 * Q^13

theorem ceiling (abc : Interfaces.EffectiveABC) {u v k w Q : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) (hw : 0 < w) (hQ : 0 < Q)
    (hs : u^3+v^2=k*w^6 ∨ u^3+k*w^6=v^2 ∨ v^2+k*w^6=u^3)
    (h : ∀ p : ℕ, p.Prime → p ∣ k ∨ p ∣ w → p ∣ Q) :
    max (max (u^3) (v^2)) (k*w^6) ≤ mordellLimit ((u^3).gcd (v^2)) Q := by
  let H := max (max (u^3) (v^2)) (k*w^6)
  have a : u^3 ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have b : v^2 ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hp := lt_of_lt_of_le (by positivity : 0 < u^3) a
  have hg : 0 < (u^3).gcd (v^2) := Nat.gcd_pos_of_pos_left _ (by positivity)
  have ht : 0 < Interfaces.threshold (1/12) := Interfaces.towerPos 5 _
  have hc := three abc (show (0:ℝ) < 1/12 by norm_num) (by positivity) (by positivity)
    (by positivity) hs (Nat.mul_pos (Nat.mul_pos hu hv) hQ) (support h)
  rw [RadicalDescent.product (Nat.mul_pos hu hv) hQ, RadicalDescent.product hu hv] at hc
  have l := WeightedGaps.baseCost hu (by decide : 0 < 3) a
  have r := WeightedGaps.baseCost hv (by decide : 0 < 2) b
  unfold mordellLimit
  apply PillaiBounds.fromLog hp (by positivity)
  rw [RadicalDescent.product (by positivity) (by positivity),
    RadicalDescent.power, RadicalDescent.power, RadicalDescent.product hg ht]
  norm_num only [Nat.cast_ofNat] at l r ⊢
  dsimp [H] at l r
  linarith [RadicalDescent.nonneg H]

end EffectiveHallPillaiAndIntegralCurves.MordellSupport

#print axioms EffectiveHallPillaiAndIntegralCurves.MordellSupport.sumCase
#print axioms EffectiveHallPillaiAndIntegralCurves.MordellSupport.three
#print axioms EffectiveHallPillaiAndIntegralCurves.MordellSupport.divisor
#print axioms EffectiveHallPillaiAndIntegralCurves.MordellSupport.support
#print axioms EffectiveHallPillaiAndIntegralCurves.MordellSupport.ceiling
