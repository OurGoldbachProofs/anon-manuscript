module

public import EffectiveRothLehmerAndPisot.SmythLongGap
public import EffectiveRothLehmerAndPisot.SmythShortGap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveRothLehmerAndPisot

noncomputable section
open PowerSeries
open scoped ComplexConjugate


/-- Lift two integral series through a common factor with constant term one. -/
def smLift (u : PowerSeries ℂ) (p : PowerSeries ℤ) :=
  PowerSeries.map (Int.castRingHom ℂ) p * u

lemma smLead {u : PowerSeries ℂ} (hu : constantCoeff u = 1) {p : PowerSeries ℤ} {k : ℕ}
    (hk : ∀ n < k, coeff n p = 0) : smRe (smLift u p) k = coeff k p := by
  obtain ⟨q, rfl⟩ := X_pow_dvd_iff.mpr hk
  simp [smRe, smLift, mul_assoc, coeff_X_pow_mul', hu]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map]
  simp

lemma smLead_difference {u : PowerSeries ℂ} (hu : constantCoeff u = 1)
    {p q : PowerSeries ℤ} {k : ℕ} (hk : ∀ n < k, coeff n (p-q) = 0) :
    smRe (smLift u p) k - smRe (smLift u q) k = coeff k (p-q) := by
  have h := smLead hu hk
  simpa [smRe, smLift, sub_mul] using h

lemma smLead_shift {u : PowerSeries ℂ} (hu : constantCoeff u = 1)
    {p q : PowerSeries ℤ} {i k : ℕ}
    (hk : ∀ n < i+k, coeff n (p-q-X^k*q) = 0) :
    smRe (smLift u p) (i+k) - smRe (smLift u q) (i+k) - smRe (smLift u q) i =
      ↑(coeff (R := ℤ) (i+k) (p-q-X^k*q)) := by
  have h := smLead hu hk
  simpa [smRe, smLift, sub_mul, mul_assoc, coeff_X_pow_mul] using h

lemma smLift_zero {u : PowerSeries ℂ} (hu : constantCoeff u = 1) {p : PowerSeries ℤ}
    (hp : constantCoeff p = 1) : smRe (smLift u p) 0 = 1 := by
  have h := smLead (p := p) (k := 0) hu (by simp)
  simpa [coeff_zero_eq_constantCoeff_apply, hp] using h

lemma smPositive_lead {r M : ℝ} (hr : 1 ≤ r) (hc : r^3 = r+1) (hm : M^2 < r^2)
    {u : PowerSeries ℂ} (hu : constantCoeff u = 1) {p q : PowerSeries ℤ}
    (hp : constantCoeff p = 1) (hq : constantCoeff q = 1)
    (hf : SmBound M (smLift u p)) (hg : SmBound M (smLift u q))
    {k : ℕ} (hk : 0 < k) (he : ∀ n < k, coeff n (p-q) = 0)
    (hd : 0 < coeff k (p-q)) : False := by
  have hf0 := smLift_zero hu hp
  have hg0 := smLift_zero hu hq
  have hm' := hm.trans (smPlastic_upper hr hc)
  have hfg : ∀ n < k, smRe (smLift u p) n = smRe (smLift u q) n := by
    intro n hn
    have h := smLead_difference (p := p) (q := q) (k := n) hu (fun j hj ↦ he j (by omega))
    simpa [he n hn, sub_eq_zero] using h
  have hfgk := smLead_difference hu he
  have h1 : coeff k (p-q) = 1 := by
    have h2 : (↑(coeff (R := ℤ) k (p-q)) : ℝ) < 2 := by
      linarith only [hfgk, (smCoeff_strict hf hf0 hm' hk).2, (smCoeff_strict hg hg0 hm' hk).1]
    have h3 : coeff k (p-q) < 2 := by exact_mod_cast h2
    omega
  rw [h1, Int.cast_one] at hfgk
  let e := p-q-X^k*q
  have ht : ∀ n < k+k, coeff n e = 0 := by
    by_contra! h
    have ex : ∃ l, l < k+k ∧ coeff l e ≠ 0 := h
    let l := Nat.find ex
    obtain ⟨hl, hl'⟩ : l < k+k ∧ coeff l e ≠ 0 := Nat.find_spec ex
    have hbefore : ∀ n < l, coeff n e = 0 := by
      intro n hn
      by_contra hn'
      exact Nat.find_min ex hn ⟨by omega, hn'⟩
    have hkl : k < l := by
      rcases lt_trichotomy k l with hlt | heq | hgt
      · exact hlt
      · rw [← heq] at hl'
        simp [e, h1, coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, hq] at hl'
      · simp [e, he l hgt, coeff_X_pow_mul', hgt.not_ge] at hl'
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' hkl.le
    rw [hi] at hkl hl hl' hbefore
    exact smEarly_gap hf hg hf0 hg0 hm' (i := i) (by omega) (by omega) hfg hfgk hl'
      (smLead_shift hu hbefore)
  have hgap := smLead_shift (i := k) (k := k) hu ht
  refine smLong_gap hr hc (x := smRe (smLift u p) k) (y := smRe (smLift u p) (k+k))
    (w := smRe (smLift u q) k) (z := smRe (smLift u q) (k+k))
    (fun _ ha ↦ smTest_signed hf hf0 hk hm ha) (fun _ ha ↦ smTest_signed hg hg0 hk hm ha)
    (a := 1) (by norm_num) hfgk (coeff (k+k) e) ?_
  dsimp [e]
  linarith only [hgap]

theorem smIntegral_quotient {r M : ℝ} (hr : 1 ≤ r) (hc : r^3 = r+1) (hm : 0 ≤ M)
    {u : PowerSeries ℂ} (hu : constantCoeff u = 1) {p q : PowerSeries ℤ}
    (hp : constantCoeff p = 1) (hq : constantCoeff q = 1)
    (hf : SmBound M (smLift u p)) (hg : SmBound M (smLift u q))
    (hne : p ≠ q) : r ≤ M := by
  by_contra! h
  have hm' : M^2 < r^2 := by nlinarith only [h, hm]
  have ex : ∃ k, coeff k (p-q) ≠ 0 := by
    by_contra! he
    exact hne (sub_eq_zero.mp ((forall_coeff_eq_zero _).mp he))
  let k := Nat.find ex
  have hd : coeff k (p-q) ≠ 0 := Nat.find_spec ex
  have hk : 0 < k := by
    by_contra! h0
    simp [show k = 0 by omega, coeff_zero_eq_constantCoeff_apply, hp, hq] at hd
  have he : ∀ n < k, coeff n (p-q) = 0 := fun _ hn ↦ not_not.mp (Nat.find_min ex hn)
  rcases lt_or_gt_of_ne hd with hd' | hd'
  · have hs : q-p = -(p-q) := by ring
    refine smPositive_lead hr hc hm' hu hq hp hg hf hk ?_ ?_
    · intro n hn
      rw [hs, map_neg, he n hn, neg_zero]
    · rw [hs, map_neg]
      exact neg_pos.mpr hd'
  · exact smPositive_lead hr hc hm' hu hp hq hf hg hk he hd'

#print axioms smLead
#print axioms smLead_difference
#print axioms smLead_shift
#print axioms smLift_zero
#print axioms smPositive_lead
#print axioms smIntegral_quotient

end
end EffectiveRothLehmerAndPisot
