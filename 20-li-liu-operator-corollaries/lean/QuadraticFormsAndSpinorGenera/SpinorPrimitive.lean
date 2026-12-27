import QuadraticFormsAndSpinorGenera.SpinorGlobal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Ternary

variable {p : ℕ} [Fact p.Prime]

/-- An integral column is primitive if one coordinate is a unit. -/
def PrimitiveTransport (m : ℕ) (t : ℚ_[p]) : Prop :=
  t ≠ 0 ∧ ∃ a b c d : ℚ_[p], t = a^2+b^2+c^2+d^2 ∧
    ∃ x y z : ℤ_[p], t*x = m*(a^2+b^2-c^2-d^2) ∧
      t*y = m*(2*(b*c+a*d)) ∧ 4*t*z = m*(2*(b*d-a*c)) ∧
      (IsUnit x ∨ IsUnit y ∨ IsUnit z)

def PrimitiveSpinorSquare (m : ℕ) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ PrimitiveTransport m (3*(n : ℚ_[2])) ∧
    ∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 → PrimitiveTransport m (n : ℚ_[p])

theorem forget_primitive {m : ℕ} {t : ℚ_[p]} (h : PrimitiveTransport m t) :
    Transport m t := by
  obtain ⟨ht,a,b,c,d,he,x,y,z,hx,hy,hz,_⟩ := h
  exact ⟨ht,a,b,c,d,he,x,y,z,hx,hy,hz⟩

theorem column {t a b c d : ℚ_[p]} {x y z : ℤ_[p]} {m : ℕ} (ht : t ≠ 0)
    (he : t = a^2+b^2+c^2+d^2) (hx : t*x = m*(a^2+b^2-c^2-d^2))
    (hy : t*y = m*(2*(b*c+a*d))) (hz : 4*t*z = m*(2*(b*d-a*c))) :
    K x y z = (m : ℤ_[p])^2 := by
  apply PadicInt.ext
  unfold K
  push_cast
  rw [show ((16 : ℤ_[p]) : ℚ_[p]) = 16 by simpa using PadicInt.coe_natCast (p := p) 16]
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  linear_combination (t*x + m*(a^2+b^2-c^2-d^2))*hx +
    (t*y + m*(2*(b*c+a*d)))*hy + (4*t*z + m*(2*(b*d-a*c)))*hz -
    (m:ℚ_[p])^2*(t + (a^2+b^2+c^2+d^2))*he

theorem primitive_unit {m : ℕ} {t : ℚ_[p]} (h : Transport m t) (hm : IsUnit (m : ℤ_[p])) :
    PrimitiveTransport m t := by
  obtain ⟨ht,a,b,c,d,he,x,y,z,hx,hy,hz⟩ := h
  refine ⟨ht,a,b,c,d,he,x,y,z,hx,hy,hz,?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨hnx,hny,hnz⟩ := hn
  have hu := congrArg PadicInt.toZMod (column ht he hx hy hz)
  simp only [K,map_add,map_mul,map_pow,mod_zero.mpr hnx,mod_zero.mpr hny,
    mod_zero.mpr hnz,zero_pow two_ne_zero,mul_zero,add_zero] at hu
  exact (mod_zero.mp (sq_eq_zero_iff.mp hu.symm)) hm

theorem inert_binary (hp : p % 4 = 3) {y z : ZMod p}
    (h : y^2+16*z^2 = 0) : y = 0 ∧ z = 0 := by
  by_cases hz : z = 0
  · exact ⟨sq_eq_zero_iff.mp (by simpa [hz] using h),hz⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hu := IsUnit.map PadicInt.toZMod (two_unit (p := p) (by omega))
    rw [map_ofNat] at hu
    exact hu.ne_zero
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2*2 by ring]
    exact mul_ne_zero h2 h2
  have he : IsSquare (-1 : ZMod p) := by
    refine ⟨y/(4*z),?_⟩
    rw [← sq]
    field_simp
    linear_combination -h
  exact (FiniteField.isSquare_neg_one_iff.mp he ((congrArg (· % 4) (ZMod.card p)).trans hp)).elim

theorem inert_x (hp : p % 4 = 3) {x y z : ℤ_[p]} {m : ℕ} (hm : ¬ IsUnit (m : ℤ_[p]))
    (h : K x y z = (m : ℤ_[p])^2) (hu : IsUnit x ∨ IsUnit y ∨ IsUnit z) :
    IsUnit ((m : ℤ_[p])+x) := by
  by_contra hn
  have hx := mod_zero.mpr hn
  rw [map_add,mod_zero.mpr hm,zero_add] at hx
  have he := congrArg PadicInt.toZMod h
  simp only [K,map_add,map_mul,map_pow,map_ofNat,mod_zero.mpr hm,hx,
    zero_pow two_ne_zero,zero_add] at he
  obtain ⟨hy,hz⟩ := inert_binary hp he
  exact hu.elim (mod_zero.mp hx) (fun h' ↦ h'.elim (mod_zero.mp hy) (mod_zero.mp hz))

/-- At an inert prime the relative primitive image is in the coset
selected by the parity of the order of the root. -/
theorem inert_primitive (hp : p % 4 = 3) {m : ℕ} (hm : m ≠ 0) {t : ℚ_[p]}
    (h : PrimitiveTransport m t) : NormI (t*(m : ℚ_[p])) := by
  have hm' : (m : ℚ_[p]) ≠ 0 := by exact_mod_cast hm
  by_cases hu : IsUnit (m : ℤ_[p])
  · have hd : ¬ p ∣ m := by
      intro hd
      apply mod_zero.mp _ hu
      rw [map_natCast]
      exact (ZMod.natCast_eq_zero_iff m p).mpr hd
    have he := (relative_iff _).mp (transport_unit hd (forget_primitive h))
    obtain ⟨ht,a,b,he⟩ := he
    obtain ⟨c,d,hcd⟩ := odd_unit_sum (by omega) hu
    have hc : (m : ℚ_[p]) = (c : ℚ_[p])^2 + (d : ℚ_[p])^2 := by
      rw [← PadicInt.coe_pow, ← PadicInt.coe_pow, ← PadicInt.coe_add, hcd, PadicInt.coe_natCast]
    exact ⟨mul_ne_zero ht hm',sq_add_sq_mul he hc⟩
  obtain ⟨ht,a,b,c,d,he,x,y,z,hx,hy,hz,hv⟩ := h
  have hw := inert_x hp hu (column ht he hx hy hz) hv
  obtain ⟨e,f,hr⟩ := odd_unit_sum (by omega) hw
  refine norm_cancel (mul_ne_zero ht hm') (PadicInt.coe_ne_zero.mpr hw.ne_zero)
    ⟨e,f,by rw [← PadicInt.coe_pow, ← PadicInt.coe_pow, ← PadicInt.coe_add, hr]⟩
    ((m:ℚ_[p])*a) ((m:ℚ_[p])*b) ?_
  push_cast
  linear_combination (m:ℚ_[p])^2 * he + (m:ℚ_[p])*hx

theorem primitive_positive (hp : p ≠ 2) {m : ℕ} (hm : m ≠ 0) :
    PrimitiveTransport m (m : ℚ_[p]) := by
  by_cases hu : IsUnit (m : ℤ_[p])
  · exact primitive_unit (odd_transport hp hm) hu
  have hu' := mod_zero.mpr hu
  have h₁ : IsUnit ((m : ℤ_[p])-1) := by
    by_contra h
    have he := mod_zero.mpr h
    rw [map_sub,hu',map_one,zero_sub] at he
    exact neg_ne_zero.mpr one_ne_zero he
  have h₂ := two_unit hp
  have h₃ : IsUnit (2-(m : ℤ_[p])) := by
    by_contra h
    have he := mod_zero.mpr h
    rw [map_sub,hu',sub_zero] at he
    exact mod_zero.mp he h₂
  obtain ⟨c,d,he⟩ := odd_unit_sum hp h₁
  obtain ⟨r,hr⟩ := h₂.exists_right_inv
  have h₂' : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := by simpa using PadicInt.coe_natCast (p := p) 2
  have hr' : 2*(r : ℚ_[p]) = 1 := by rw [← h₂', ← PadicInt.coe_mul, hr, PadicInt.coe_one]
  have hc := congrArg (fun e : ℤ_[p] ↦ (e : ℚ_[p])) he
  simp only [PadicInt.coe_add,PadicInt.coe_pow,PadicInt.coe_sub,PadicInt.coe_one,
    PadicInt.coe_natCast] at hc
  refine ⟨by exact_mod_cast hm,1,0,c,d,?_,2-(m : ℤ_[p]),2*d,-(r*c),?_,?_,?_,Or.inl h₃⟩
  · linear_combination -hc
  · push_cast
    rw [h₂']
    linear_combination (m:ℚ_[p])*hc
  · push_cast
    rw [h₂']
    ring
  · push_cast
    linear_combination -2*(m:ℚ_[p])*c*hr'

theorem dyadic_one_mod_four {m : ℕ} (hm : m % 4 = 1) : NormI (m : ℚ_[2]) := by
  have hc : DyadicCode (m : ℤ_[2]) := by
    unfold DyadicCode
    simp only [map_natCast]
    have hu : m ≡ 1 [MOD 2^3] ∨ m ≡ 5 [MOD 2^3] := by
      unfold Nat.ModEq
      norm_num
      omega
    rcases hu with hu|hu
    · left; simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
    · right; right; simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
  obtain ⟨a,b,he⟩ := dyadic_sum hc
  have hm0 : m ≠ 0 := by omega
  refine ⟨by exact_mod_cast hm0, a, b, ?_⟩
  rw [← PadicInt.coe_pow, ← PadicInt.coe_pow, ← PadicInt.coe_add, he, PadicInt.coe_natCast]

theorem primitive_odd_iff (m : ℕ) (hm : m % 2 = 1) :
    PrimitiveSpinorSquare m ↔ m % 4 = 3 := by
  have hm0 : m ≠ 0 := by omega
  have hm₂ : ¬ 2 ∣ m := by omega
  constructor
  · rintro ⟨n,hn,h₂,ho⟩
    by_contra hh
    have hnm : ∃ x y : ℕ, n*m = x^2+y^2 := by
      rw [Nat.eq_sq_add_sq_iff]
      intro q hq hr
      have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      apply inert_even (p := q) hr
      rw [Nat.cast_mul]
      exact inert_primitive hr hm0 (ho q (by omega))
    have h₃ := (relative_iff _).mp (transport_unit hm₂ (forget_primitive h₂))
    obtain ⟨h₄,a,b,he⟩ := h₃
    obtain ⟨h₅,c,d,hc⟩ := dyadic_one_mod_four (m := m) (by omega)
    apply three_times_norm (mul_ne_zero hn hm0) hnm
    rw [Nat.cast_mul, ← mul_assoc]
    exact ⟨mul_ne_zero h₄ h₅, sq_add_sq_mul he hc⟩
  · intro hr
    refine ⟨m,hm0,primitive_unit (norm_transport m (dyadic_inert hr)) ?_,?_⟩
    · by_contra hn
      have he := mod_zero.mpr hn
      rw [map_natCast] at he
      exact hm₂ ((ZMod.natCast_eq_zero_iff m 2).mp he)
    · intro q _ hq
      exact primitive_positive hq hm0

theorem parity_difference : SpinorSquare 21 ∧ ¬ PrimitiveSpinorSquare 21 := by
  rw [spinor_odd_iff 21 (by decide), primitive_odd_iff 21 (by decide)]
  exact ⟨⟨3,by decide,by decide,by decide⟩,by decide⟩

end Ternary
end QuadraticFormsAndSpinorGenera
