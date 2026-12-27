import Mathlib
import EffectiveWaringAndMahler.PowerLists
import EffectiveWaringAndMahler.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.RadicalQuotients

/-- Either of the two adjacent multiples, before removing common factors. -/
structure Adjacent (k t d : ℕ) : Prop where
  factorPos : 0 < t
  gapPos : 0 < d
  gapSmall : d < 2^k
  sides : 2^k*t+d = 3^k ∨ 3^k+d = 2^k*t

theorem bothSides {k : ℕ} (hk : 1 ≤ k) :
    Adjacent k (PowerLists.whole k) (PowerLists.residue k) ∧
    Adjacent k (PowerLists.whole k+1) (2^k-PowerLists.residue k) := by
  obtain ⟨hq,hr,hb,he⟩ := PowerLists.divisionData hk
  refine ⟨⟨hq,hr,hb,Or.inl he⟩,⟨by omega,by omega,by omega,Or.inr ?_⟩⟩
  rw [mul_add,mul_one]
  omega

/-- Bounds the reduced support, retaining the reduced adjacent integer. -/
theorem costDivides {k u v z w : ℕ} (hu : u = 2^k*w) (hv : v ∣ 3^k) :
    UniqueFactorizationMonoid.radical (u*z*v) ∣ 6*w*z := by
  have h2 : UniqueFactorizationMonoid.radical ((2:ℕ)^k) ∣ 2 :=
    UniqueFactorizationMonoid.radical_pow_dvd.trans UniqueFactorizationMonoid.radical_dvd_self
  have h3 : UniqueFactorizationMonoid.radical v ∣ 3 :=
    (UniqueFactorizationMonoid.radical_dvd_radical hv (by positivity)).trans
      (UniqueFactorizationMonoid.radical_pow_dvd.trans UniqueFactorizationMonoid.radical_dvd_self)
  rw [hu,show 6*w*z = 2^1*w*z*3 by ring]
  rw [pow_one]
  exact UniqueFactorizationMonoid.radical_mul_dvd.trans (mul_dvd_mul
    (UniqueFactorizationMonoid.radical_mul_dvd.trans (mul_dvd_mul
      (UniqueFactorizationMonoid.radical_mul_dvd.trans (mul_dvd_mul h2
        UniqueFactorizationMonoid.radical_dvd_self)) UniqueFactorizationMonoid.radical_dvd_self)) h3)

theorem logOnEitherSide (abc : Interfaces.EffectiveABC) {e : ℝ} (he : 0 < e)
    {u v z R : ℕ} (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) (hr : 0 < R)
    (hc : u.Coprime v) (hs : u+z = v ∨ v+z = u)
    (ht : 2 ^ Interfaces.cutoffIndex e < u)
    (hd : UniqueFactorizationMonoid.radical (u*z*v) ∣ R) :
    Real.log ((max u v : ℕ) : ℝ) ≤ (1+e)*Real.log (R : ℝ) := by
  have hb : Real.log ((max u v : ℕ) : ℝ) ≤
      (1+e)*Real.log ((UniqueFactorizationMonoid.radical (u*z*v) : ℕ) : ℝ) := by
    rcases hs with rfl | rfl
    · rw [max_eq_right (Nat.le_add_right _ _)]
      exact abc.above e he u z hu hz (Nat.coprime_self_add_right.mp hc)
        (ht.trans_le (Nat.le_add_right _ _))
    · rw [max_eq_left (Nat.le_add_right _ _), show (v+z)*z*v = v*z*(v+z) by ring]
      exact abc.above e he v z hv hz (Nat.coprime_self_add_right.mp hc.symm) ht
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.log_le_log
    (by exact_mod_cast Nat.pos_of_ne_zero UniqueFactorizationMonoid.radical_ne_zero)
    (by exact_mod_cast Nat.le_of_dvd hr hd)) (by positivity))

theorem heightRoom (k : ℕ) (hk : 1 ≤ k) : 3^k+2^k ≤ 5^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ,pow_succ,pow_succ]; omega

/-- Both ends have the same divisor. The odd common divisor divides the
multiplier, so the reduced power of two still has exponent k. -/
theorem reducedData {k t d : ℕ} (hk : 1 ≤ k) (a : Adjacent k t d) :
    ∃ w v z : ℕ, 0 < w ∧ 0 < v ∧ 0 < z ∧ z ≤ d ∧ v ∣ 3^k ∧
      (2^k*w).Coprime v ∧ (2^k*w+z = v ∨ v+z = 2^k*w) ∧ max (2^k*w) v ≤ 5^k := by
  let g := Nat.gcd (2^k*t) (3^k)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by positivity)
  have ha : g ∣ 2^k*t := Nat.gcd_dvd_left _ _
  have hb : g ∣ 3^k := Nat.gcd_dvd_right _ _
  have ht : g ∣ t := ((show Nat.Coprime 3 2 by decide).pow k k |>.of_dvd_left hb
    ).dvd_of_dvd_mul_left ha
  have hd : g ∣ d := by
    rcases a.sides with h|h
    · exact (Nat.dvd_add_right ha).mp (h.symm ▸ hb)
    · exact (Nat.dvd_add_right hb).mp (h.symm ▸ ha)
  have hq := Nat.div_pos (Nat.le_of_dvd a.factorPos ht) hg
  have hz := Nat.div_pos (Nat.le_of_dvd a.gapPos hd) hg
  refine ⟨t/g,3^k/g,d/g,hq,Nat.div_pos (Nat.le_of_dvd (by positivity) hb) hg,hz,
    Nat.div_le_self _ _, Nat.div_dvd_of_dvd hb,?_,?_,?_⟩
  · rw [← Nat.mul_div_assoc _ ht]
    exact Nat.coprime_div_gcd_div_gcd hg
  · rw [← Nat.mul_div_assoc _ ht]
    rcases a.sides with h|h
    · exact Or.inl (by rw [← Nat.add_div_of_dvd_left hd,h])
    · exact Or.inr (by rw [← Nat.add_div_of_dvd_left hd,h])
  · rw [← Nat.mul_div_assoc _ ht]
    have hs := a.gapSmall
    have he := a.sides
    have hroom := heightRoom k hk
    exact max_le ((Nat.div_le_self _ _).trans (by omega)) ((Nat.div_le_self _ _).trans (by omega))

theorem logGap (abc : Interfaces.EffectiveABC) {k t d : ℕ} {e : ℝ}
    (he : 0 < e) (hk : Interfaces.cutoffIndex e < k) (a : Adjacent k t d) :
    Real.log ((2:ℝ)^k) ≤ Real.log (6*(d:ℝ)) + e * Real.log ((5:ℝ)^k) := by
  have hk' := Nat.zero_lt_of_lt hk
  obtain ⟨w,v,z,hw,hv,hz,hzd,hv3,hc,hs,hm⟩ := reducedData hk' a
  have ht : 2 ^ Interfaces.cutoffIndex e < 2^k*w :=
    (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hk).trans_le (Nat.le_mul_of_pos_right _ hw)
  have hr := logOnEitherSide abc he (by positivity) hv hz (by positivity : 0 < 6*w*z)
    hc hs ht (costDivides rfl hv3)
  have hu : Real.log ((2:ℝ)^k*w) ≤ Real.log ((max (2^k*w) v : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast le_max_left (2^k*w) v)
  have hl : Real.log ((max (2^k*w) v : ℕ) : ℝ) ≤ Real.log ((5:ℝ)^k) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hm)
  have hd := Real.log_le_log (by positivity : (0:ℝ) < z) (by exact_mod_cast hzd : (z:ℝ) ≤ d)
  have pd := a.gapPos
  rw [Real.log_mul (by positivity) (by positivity)] at hu ⊢
  push_cast at hr hu hl
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hr
  apply le_of_mul_le_mul_left _ (show 0 < 1+e by positivity)
  have h5 := Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n := k))
  linarith only [hr,hu,hd,mul_le_mul_of_nonneg_left hl he.le,
    mul_le_mul_of_nonneg_left hd he.le,mul_le_mul_of_nonneg_left hu he.le,
    mul_nonneg (sq_nonneg e) h5]

end EffectiveWaringAndMahler.RadicalQuotients

#print axioms EffectiveWaringAndMahler.RadicalQuotients.bothSides
#print axioms EffectiveWaringAndMahler.RadicalQuotients.costDivides
#print axioms EffectiveWaringAndMahler.RadicalQuotients.logOnEitherSide
#print axioms EffectiveWaringAndMahler.RadicalQuotients.heightRoom
#print axioms EffectiveWaringAndMahler.RadicalQuotients.reducedData
#print axioms EffectiveWaringAndMahler.RadicalQuotients.logGap
