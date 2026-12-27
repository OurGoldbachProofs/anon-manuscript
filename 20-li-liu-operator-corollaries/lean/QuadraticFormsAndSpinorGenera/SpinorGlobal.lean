import QuadraticFormsAndSpinorGenera.SpinorStabilizer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Ternary

variable {p : ℕ} [Fact p.Prime]

theorem inert_unit {r : ℤ_[p]} (hp : p % 4 = 3) : IsUnit (1+r^2) := by
  by_contra h
  have hz := mod_zero.mpr h
  rw [map_add,map_one,map_pow] at hz
  have hs : IsSquare (-1 : ZMod p) :=
    ⟨PadicInt.toZMod r, by rw [← sq]; linear_combination -hz⟩
  exact FiniteField.isSquare_neg_one_iff.mp hs ((congrArg (· % 4) (ZMod.card p)).trans hp)

theorem unit_square_of_le {a b : ℚ_[p]} (hp : p % 4 = 3)
    (ht : a^2+b^2 ≠ 0) (hb : ‖b‖ ≤ ‖a‖) : UnitSquare (a^2+b^2) := by
  have ha : a ≠ 0 := by
    intro ha
    have hz : b = 0 := norm_le_zero_iff.mp (by simpa [ha] using hb)
    exact ht (by rw [ha,hz]; ring)
  let r : ℤ_[p] := ⟨b/a,by
    change ‖b/a‖ ≤ 1
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr ha)).mpr hb⟩
  refine ⟨1+r^2,inert_unit hp,a,ha,?_⟩
  push_cast
  change a^2+b^2 = (1+(b/a)^2)*a^2
  field_simp

theorem inert_norm {t : ℚ_[p]} (hp : p % 4 = 3) :
    NormI t ↔ UnitSquare t := by
  constructor
  · rintro ⟨ht,a,b,rfl⟩
    rcases le_total ‖b‖ ‖a‖ with h|h
    · exact unit_square_of_le hp ht h
    · rw [add_comm] at ht ⊢
      exact unit_square_of_le hp ht h
  · exact fun h ↦ (relative_iff _).mp (rotation_relative
      ((rotation_odd (p := p) (by omega) _).mpr h))

theorem valuation_unit {u : ℤ_[p]} (hu : IsUnit u) : (u : ℚ_[p]).valuation = 0 := by
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  have hv' : (u : ℚ_[p])*v = 1 := by rw [← PadicInt.coe_mul, hv, PadicInt.coe_one]
  have hv0 : (v : ℚ_[p]) ≠ 0 := right_ne_zero_of_mul_eq_one hv'
  have hvv := congrArg Padic.valuation hv'
  rw [Padic.valuation_mul (PadicInt.coe_ne_zero.mpr hu.ne_zero) hv0,
    Padic.valuation_one] at hvv
  have h₁ := PadicInt.valuation_coe_nonneg (x := u)
  have h₂ := PadicInt.valuation_coe_nonneg (x := v)
  omega

theorem inert_even {n : ℕ} (hp : p % 4 = 3)
    (h : NormI (n : ℚ_[p])) : Even (padicValNat p n) := by
  obtain ⟨u,hu,s,hs,he⟩ := (inert_norm hp).mp h
  have hv := congrArg Padic.valuation he
  rw [Padic.valuation_natCast, Padic.valuation_mul (PadicInt.coe_ne_zero.mpr hu.ne_zero)
    (pow_ne_zero 2 hs), valuation_unit hu, Padic.valuation_pow] at hv
  rw [Nat.padicValNat_def, ← Int.even_natCast]
  exact ⟨s.valuation,by omega⟩

/-- The local transport test for a possibly imprimitive vector m e₁. -/
def Transport (m : ℕ) (t : ℚ_[p]) : Prop :=
  t ≠ 0 ∧ ∃ a b c d : ℚ_[p], t = a^2+b^2+c^2+d^2 ∧
    ∃ x y z : ℤ_[p], t*x = m*(a^2+b^2-c^2-d^2) ∧
      t*y = m*(2*(b*c+a*d)) ∧ 4*t*z = m*(2*(b*d-a*c))

theorem transport_unit {m : ℕ} {t : ℚ_[p]} (hp : ¬ p ∣ m) (h : Transport m t) :
    Relative t := by
  have hu : IsUnit (m : ℤ_[p]) := by
    by_contra hn
    have he := mod_zero.mpr hn
    rw [map_natCast] at he
    exact hp ((ZMod.natCast_eq_zero_iff m p).mp he)
  obtain ⟨r,hr⟩ := hu.exists_right_inv
  have hv : (m : ℚ_[p])*r = 1 := by
    rw [← PadicInt.coe_natCast, ← PadicInt.coe_mul, hr, PadicInt.coe_one]
  obtain ⟨ht,a,b,c,d,he,x,y,z,hx,hy,hz⟩ := h
  refine ⟨ht,a,b,c,d,he,x*r,y*r,z*r,?_,?_,?_⟩
  · rw [PadicInt.coe_mul, ← mul_assoc, hx, mul_right_comm, hv, one_mul]
  · rw [PadicInt.coe_mul, ← mul_assoc, hy, mul_right_comm, hv, one_mul]
  · rw [PadicInt.coe_mul, ← mul_assoc, hz, mul_right_comm, hv, one_mul]

/-- Proper spinor representation in the adelic quaternion model.
A single positive principal square class is used at all places.
The transition at two is the product of reflections of norms 1 and 3. -/
def SpinorSquare (m : ℕ) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ Transport m (3*(n : ℚ_[2])) ∧
    ∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 → Transport m (n : ℚ_[p])

theorem principal_norm {m n : ℕ} (h : ∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 →
    Transport m (n : ℚ_[p])) (hs : ∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1) :
    ∃ x y : ℕ, n = x^2+y^2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hr
  have hpr := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpr⟩
  have hu : ¬ p ∣ m := by
    intro hd
    have := hs p hpr hd
    omega
  exact inert_even (p := p) hr ((relative_iff _).mp (transport_unit hu (h p (by omega))))

theorem three_times_norm {n : ℕ} (hn : n ≠ 0) (h : ∃ x y : ℕ, n = x^2+y^2) :
    ¬ NormI (3*(n : ℚ_[2])) := by
  rintro ⟨_,a,b,he⟩
  obtain ⟨x,y,hxy⟩ := h
  have hn' : (n : ℚ_[2]) ≠ 0 := by exact_mod_cast hn
  have hu : (n : ℚ_[2]) = (x : ℚ_[2])^2+(y : ℚ_[2])^2 := by exact_mod_cast hxy
  apply three_outside
  refine ⟨by norm_num,(a*x+b*y)/n,(a*y-b*x)/n,?_⟩
  field_simp
  linear_combination (n : ℚ_[2])*he + (a^2+b^2)*hu

theorem spinor_miss (ps : List ℕ) (h : ∀ p ∈ ps, p % 4 = 1 ∧ p.Prime) :
    ¬ SpinorSquare ps.prod := by
  rintro ⟨n,hn,h₂,ho⟩
  obtain ⟨hm,hs⟩ := split_product ps h
  have hr := transport_unit (p := 2) (by omega) h₂
  exact three_times_norm hn (principal_norm ho hs) ((relative_iff _).mp hr)

theorem transport_scale (k : ℕ) {m : ℕ} {t : ℚ_[p]} (h : Transport m t) :
    Transport (m*k) t := by
  obtain ⟨ht,a,b,c,d,he,x,y,z,hx,hy,hz⟩ := h
  refine ⟨ht,a,b,c,d,he,x*k,y*k,z*k,?_,?_,?_⟩ <;>
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, Nat.cast_mul, ← mul_assoc]
  · rw [hx]; ring
  · rw [hy]; ring
  · rw [hz]; ring

theorem norm_transport (m : ℕ) {t : ℚ_[p]} (h : NormI t) : Transport m t := by
  obtain ⟨ht,a,b,he⟩ := h
  refine ⟨ht,a,b,0,0,by simp [he],m,0,0,?_,?_,?_⟩ <;> simp [he,mul_comm]

theorem dyadic_inert {m : ℕ} (hm : m % 4 = 3) : NormI (3*(m : ℚ_[2])) := by
  have hc : DyadicCode (3*(m : ℤ_[2])) := by
    unfold DyadicCode
    simp only [map_mul,map_ofNat,map_natCast]
    have hv : (m : ZMod (2^3)) = 3 ∨ (m : ZMod (2^3)) = 7 := by
      have hu : m ≡ 3 [MOD 2^3] ∨ m ≡ 7 [MOD 2^3] := by
        unfold Nat.ModEq
        norm_num
        omega
      rcases hu with hu|hu
      · left; simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
      · right; simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
    rcases hv with hv|hv <;> rw [hv] <;> decide +kernel
  obtain ⟨a,b,he⟩ := dyadic_sum hc
  have hm0 : m ≠ 0 := by omega
  refine ⟨mul_ne_zero (by norm_num) (by exact_mod_cast hm0), a, b, ?_⟩
  rw [← PadicInt.coe_pow, ← PadicInt.coe_pow, ← PadicInt.coe_add, he, PadicInt.coe_mul,
      PadicInt.coe_natCast]
  rw [show ((3 : ℤ_[2]) : ℚ_[2]) = 3 by simpa using PadicInt.coe_natCast (p := 2) 3]

theorem odd_transport (hp : p ≠ 2) {m : ℕ} (hm : m ≠ 0) : Transport m (m : ℚ_[p]) := by
  obtain ⟨a,b,c,d,he⟩ := Nat.sum_four_squares m
  obtain ⟨r,hr⟩ := (two_unit hp).exists_right_inv
  have h₂ : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := by simpa using PadicInt.coe_natCast (p := p) 2
  have hr' : 2*(r : ℚ_[p]) = 1 := by rw [← h₂, ← PadicInt.coe_mul, hr, PadicInt.coe_one]
  refine ⟨by exact_mod_cast hm, a, b, c, d, by exact_mod_cast he.symm,
    (a:ℤ_[p])^2+b^2-c^2-d^2, 2*((b:ℤ_[p])*c+(a:ℤ_[p])*d),
    r*((b:ℤ_[p])*d-(a:ℤ_[p])*c), ?_, ?_, ?_⟩
  · push_cast; rfl
  · push_cast; rw [h₂]
  · push_cast
    linear_combination 2*(m:ℚ_[p])*((b:ℚ_[p])*d-(a:ℚ_[p])*c)*hr'

theorem spinor_odd_iff (m : ℕ) (hm : m % 2 = 1) :
    SpinorSquare m ↔ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m := by
  constructor
  · rintro ⟨n,hn,h₂,ho⟩
    by_contra h
    have hs : ∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1 := by
      intro p hp hd
      have hh : p % 4 ≠ 3 := fun he ↦ h ⟨p,hp,he,hd⟩
      rcases hp.eq_two_or_odd with he|he
      · subst p; omega
      · omega
    have hr := transport_unit (p := 2) (by omega) h₂
    exact three_times_norm hn (principal_norm ho hs) ((relative_iff _).mp hr)
  · rintro ⟨q,hq,hr,k,rfl⟩
    refine ⟨q,hq.ne_zero,norm_transport _ (dyadic_inert hr),?_⟩
    intro p _ hp
    exact transport_scale k (odd_transport hp hq.ne_zero)

theorem spinor_regular_on_odd_squares (m : ℕ) (hm : m % 2 = 1) :
    SpinorSquare m ↔ ∃ x y z : ℤ, L x y z = (m : ℤ)^2 :=
  (spinor_odd_iff m hm).trans (odd_square_iff m hm).symm

end Ternary
end QuadraticFormsAndSpinorGenera
