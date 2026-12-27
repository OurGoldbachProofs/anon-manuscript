import GeneralizedFermatOrderThree.PairedComparison

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

theorem relabelB {a b c : ℕ} (h : Primitive a b c) : Primitive b a c := by
  refine ⟨h.posB,h.posA,h.posC,?_,h.first.symm,h.third,h.second⟩
  have := h.triangle
  omega

theorem relabelC {a b c : ℕ} (h : Primitive a b c) : Primitive c b a := by
  refine ⟨h.posC,h.posB,h.posA,?_,h.third.symm,h.second.symm,h.first.symm⟩
  have := h.triangle
  omega

theorem highAny (I : Comparisons) {a b c : ℕ} (h : Primitive a b c) :
    L (peak a b c) < 36*L 2 + 112500/7187*mass 4 a b c := by
  have which : peak a b c = a ∨ peak b a c = b ∨ peak c b a = c := by
    unfold peak
    omega
  rcases which with ha | hb | hc
  · exact highSlope I h ha
  · have aux := highSlope I (relabelB h) hb
    rw [show peak b a c = peak a b c by unfold peak; omega] at aux
    unfold mass at *
    linarith only [aux]
  · have aux := highSlope I (relabelC h) hc
    rw [show peak c b a = peak a b c by unfold peak; omega] at aux
    unfold mass at *
    linarith only [aux]

theorem logBudget {k n a : ℕ} (h : thin k n ∣ rad a ^ 3) :
    L (thin k n) ≤ 3 * L (rad a) := by
  have aux := logNatMono (thinPos k n) (Nat.le_of_dvd (pow_pos (radPos _) 3) h)
  rw [logNatPow] at aux
  norm_num only [Nat.cast_ofNat] at aux
  exact aux

theorem massBudget {k u v w a b c : ℕ}
    (hu : thin k u ∣ rad a ^ 3) (hv : thin 4 v ∣ rad b ^ 3) (hw : thin 4 w ∣ rad c ^ 3) :
    mass k u v w ≤ L (rad a * rad b * rad c) := by
  rw [logNatMul (Nat.mul_pos (radPos _) (radPos _)) (radPos _),
    logNatMul (radPos _) (radPos _)]
  unfold mass
  linarith only [logBudget hu, logBudget hv, logBudget hw]

theorem polyOfLog {m b : ℕ} (hb : 0 < b) (u v t : ℕ) (ht : 0 < t)
    (h : L m < u * L 2 + v / (t:ℝ) * L b) :
    m^t < (2^u)^t * b^v := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  have e : (t:ℝ) * ((v:ℝ)/t * L b) = v * L b := by
    rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
  have aux := mul_lt_mul_of_pos_left h hp
  rw [mul_add, e] at aux
  by_contra! hn
  have hl := logNatMono (Nat.mul_pos (pow_pos (pow_pos (by decide : 0 < 2) u) t)
    (pow_pos hb v)) hn
  rw [logNatMul (pow_pos (pow_pos (by decide : 0 < 2) u) t) (pow_pos hb v),
    logNatPow,logNatPow,logNatPow,logNatPow] at hl
  exact aux.not_ge hl

theorem coefficientRad {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) :
    rad (a*b*c) = rad a * rad b * rad c := by
  rw [radMul _ _ (mul_ne_zero ha hb) hc (hac.mul_left hbc), radMul _ _ ha hb hab]

theorem mixedRadical (I : Comparisons) {a b c x y z p q r : ℕ}
    (hp : 3 ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    (h : Primitive (a*x^p) (b*y^q) (c*z^r)) :
    peak (a*x^p) (b*y^q) (c*z^r) ^ 50258 < (2^65)^50258 * rad (a*b*c)^2033919 := by
  have bound := massBudget (thinDivides _ _ _ _ ha hx hp)
    (thinDivides _ _ _ _ hb hy hq) (thinDivides _ _ _ _ hc hz hr)
  rw [← coefficientRad ha hb hc hab hac hbc] at bound
  apply polyOfLog (radPos _) 65 2033919 50258 (by decide)
  norm_num only [Nat.cast_ofNat]
  linarith only [mixedSlope I h, bound]

theorem highRadical (I : Comparisons) {a b c x y z p q r : ℕ}
    (hp : 4 ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    (h : Primitive (a*x^p) (b*y^q) (c*z^r)) :
    peak (a*x^p) (b*y^q) (c*z^r) ^ 7187 < (2^36)^7187 * rad (a*b*c)^112500 := by
  have bound := massBudget (thinDivides _ _ _ _ ha hx hp)
    (thinDivides _ _ _ _ hb hy hq) (thinDivides _ _ _ _ hc hz hr)
  rw [← coefficientRad ha hb hc hab hac hbc] at bound
  apply polyOfLog (radPos _) 36 112500 7187 (by decide)
  norm_num only [Nat.cast_ofNat]
  linarith only [highAny I h, bound]

#print axioms relabelB
#print axioms relabelC
#print axioms highAny
#print axioms logBudget
#print axioms massBudget
#print axioms polyOfLog
#print axioms coefficientRad
#print axioms mixedRadical
#print axioms highRadical

end GeneralizedFermatOrderThree
