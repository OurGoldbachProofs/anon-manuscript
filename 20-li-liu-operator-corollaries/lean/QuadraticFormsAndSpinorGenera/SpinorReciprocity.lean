import QuadraticFormsAndSpinorGenera.SpinorClasses

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Ternary

theorem norm_product {F : Type*} [Field F] {x y : F} (hx : NormI x) (hy : NormI y) :
    NormI (x*y) := by
  obtain ⟨hx,a,b,ha⟩ := hx
  obtain ⟨hy,c,d,hc⟩ := hy
  exact ⟨mul_ne_zero hx hy,sq_add_sq_mul ha hc⟩

theorem norm_square {F : Type*} [Field F] {x : F} (hx : x ≠ 0) : NormI (x^2) :=
  ⟨pow_ne_zero 2 hx,x,0,by ring⟩

theorem norm_inverse {F : Type*} [Field F] {x : F} (hx : NormI x) : NormI x⁻¹ := by
  obtain ⟨h,a,b,he⟩ := hx
  refine ⟨inv_ne_zero h,a/x,b/x,?_⟩
  field_simp
  exact he

theorem norm_zpow {F : Type*} [Field F] {x : F} (hx : NormI x) (n : ℤ) :
    NormI (x^n) := by
  have h (k : ℕ) : NormI (x^k) := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact ⟨one_ne_zero,1,0,by ring⟩
    | succ k ih =>
      rw [pow_succ]
      exact norm_product ih hx
  cases n with
  | ofNat k => simpa using h k
  | negSucc k => simpa using norm_inverse (h (k+1))

/-- Away from two every valuation is read modulo two. A finite set of odd
primes with odd order can be encoded by its positive product a. The
dyadic component is left uncompressed. The test removes a single
positive principal square class at all places. -/
def Principal (a : ℕ) (t : ℚ_[2]) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ Rotation (t*(n:ℚ_[2])) ∧
    ∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 → Rotation ((a:ℚ_[p])*(n:ℚ_[p]))

theorem principal_test (a : ℕ) (ha : a ≠ 0) (t : ℚ_[2]) :
    Principal a t ↔ NormI (t*(a:ℚ_[2])) := by
  constructor
  · rintro ⟨n,hn,hh,ho⟩
    have hnm : ∃ x y : ℕ, a*n = x^2+y^2 := by
      rw [Nat.eq_sq_add_sq_iff]
      intro q hq hr
      have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
      apply inert_even (p := q) hr
      rw [Nat.cast_mul]
      exact (relative_iff _).mp (rotation_relative (ho q (by omega)))
    obtain ⟨x,y,he⟩ := hnm
    have hn' : (n : ℚ_[2]) ≠ 0 := by exact_mod_cast hn
    have ha' : (a : ℚ_[2]) ≠ 0 := by exact_mod_cast ha
    have hu : NormI ((a:ℚ_[2])*n) :=
      ⟨mul_ne_zero ha' hn',x,y,by exact_mod_cast he⟩
    have hv := norm_product (norm_product ((rotation_dyadic _).mp hh) hu)
      (norm_inverse (norm_square hn'))
    rwa [show t*n*((a:ℚ_[2])*n)*((n:ℚ_[2])^2)⁻¹ = t*a by field_simp] at hv
  · intro h
    refine ⟨a,ha,(rotation_dyadic _).mpr h,?_⟩
    intro p _ hp
    exact (rotation_odd hp _).mpr
      ⟨1,isUnit_one,a,by exact_mod_cast ha,by simp [sq]⟩

theorem unit_split {u : ℤ_[2]} (hu : IsUnit u) :
    NormI (u : ℚ_[2]) ∨ NormI (3*(u : ℚ_[2])) := by
  let r := PadicInt.toZModPow 3 u
  have hr : IsUnit r := IsUnit.map _ hu
  obtain ⟨v,hv⟩ := hr.exists_right_inv
  have table : ∀ a b : ZMod (2^3), a*b = 1 →
      (a=1 ∨ a=2 ∨ a=5) ∨ (3*a=1 ∨ 3*a=2 ∨ 3*a=5) := by decide +kernel
  have h (w : ℤ_[2]) (hw : DyadicCode w) : NormI (w : ℚ_[2]) := by
    obtain ⟨a,b,he⟩ := dyadic_sum hw
    refine ⟨PadicInt.coe_ne_zero.mpr (dyadic_nonzero hw),a,b,?_⟩
    rw [← PadicInt.coe_pow, ← PadicInt.coe_pow, ← PadicInt.coe_add, he]
  rcases table r v hv with h₁|h₁
  · exact Or.inl (h _ h₁)
  · have he := h (3*u) (by unfold DyadicCode; rw [map_mul,map_ofNat]; exact h₁)
    rw [PadicInt.coe_mul, show ((3 : ℤ_[2]) : ℚ_[2]) = 3 by
      simpa using PadicInt.coe_natCast (p := 2) 3] at he
    exact Or.inr he

theorem two_cosets {t : ℚ_[2]} (ht : t ≠ 0) : NormI (3*t) ↔ ¬ NormI t := by
  constructor
  · intro h hi
    have he := norm_product h (norm_inverse hi)
    rw [mul_assoc,mul_inv_cancel₀ ht,mul_one] at he
    exact three_outside he
  · intro hn
    let s := (2:ℚ_[2])^t.valuation
    have hs : NormI s := norm_zpow ⟨two_ne_zero,1,1,by ring⟩ _
    have hv : (t*s⁻¹).valuation = 0 := by
      have h₂ : (2:ℚ_[2]).valuation = 1 := by simp
      rw [Padic.valuation_mul ht (inv_ne_zero hs.1),Padic.valuation_inv]
      unfold s
      rw [Padic.valuation_zpow,h₂,mul_one,add_neg_cancel]
    have he : ‖t*s⁻¹‖ = 1 := by
      rw [Padic.norm_eq_zpow_neg_valuation (mul_ne_zero ht (inv_ne_zero hs.1)),hv]
      simp
    let u : ℤ_[2] := ⟨t*s⁻¹,he.le⟩
    have hu : IsUnit u := PadicInt.isUnit_iff.mpr (by rw [PadicInt.norm_def]; exact he)
    have hh : (u : ℚ_[2])*s = t := by
      change t*s⁻¹*s = t
      rw [mul_assoc,inv_mul_cancel₀ hs.1,mul_one]
    rcases unit_split hu with h|h
    · exact (hn (hh ▸ norm_product h hs)).elim
    · simpa only [mul_assoc,hh] using norm_product h hs

theorem opposite_class (a : ℕ) (ha : a ≠ 0) (t : ℚ_[2]) (ht : t ≠ 0) :
    Principal a (3*t) ↔ ¬ Principal a t := by
  rw [principal_test a ha,principal_test a ha,mul_assoc]
  exact two_cosets (mul_ne_zero ht (by exact_mod_cast ha))

theorem frobenius_class (a : ℕ) (ha : a % 2 = 1) : Principal a 1 ↔ a % 4 = 1 := by
  have ha' : a ≠ 0 := by omega
  rw [principal_test a ha',one_mul]
  constructor
  · intro h
    by_contra hn
    exact (two_cosets (t := (a:ℚ_[2])) (by exact_mod_cast ha')).mp
      (dyadic_inert (by omega)) h
  · exact dyadic_one_mod_four

theorem parity_of_valuation {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {t : ℚ_[p]} (ht : t ≠ 0) : Rotation t ↔ Even t.valuation := by
  rw [rotation_odd hp]
  constructor
  · rintro ⟨u,hu,s,hs,rfl⟩
    rw [Padic.valuation_mul (PadicInt.coe_ne_zero.mpr hu.ne_zero) (pow_ne_zero 2 hs),
      valuation_unit hu, Padic.valuation_pow]
    exact ⟨s.valuation,by omega⟩
  · rintro ⟨k,hk⟩
    let s := (p : ℚ_[p])^k
    have hs : s ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have hv : (t*(s^2)⁻¹).valuation = 0 := by
      rw [Padic.valuation_mul ht (inv_ne_zero (pow_ne_zero 2 hs)),Padic.valuation_inv,
        Padic.valuation_pow]
      unfold s
      rw [Padic.valuation_zpow, Padic.valuation_p,hk]
      ring
    have he : ‖t*(s^2)⁻¹‖ = 1 := by
      rw [Padic.norm_eq_zpow_neg_valuation
        (mul_ne_zero ht (inv_ne_zero (pow_ne_zero 2 hs))),hv]
      simp
    let u : ℤ_[p] := ⟨t*(s^2)⁻¹,he.le⟩
    have hu : IsUnit u := PadicInt.isUnit_iff.mpr (by rw [PadicInt.norm_def]; exact he)
    refine ⟨u,hu,s,hs,?_⟩
    change t = t*(s^2)⁻¹*s^2
    field_simp

theorem norm_character {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0) :
    NormI (x*y) ↔ (NormI x ↔ NormI y) := by
  constructor
  · intro h
    constructor
    · intro he
      have hu := norm_product (norm_inverse he) h
      rwa [← mul_assoc, inv_mul_cancel₀ hx, one_mul] at hu
    · intro he
      have hu := norm_product h (norm_inverse he)
      rwa [mul_assoc,mul_inv_cancel₀ hy,mul_one] at hu
  · intro h
    by_cases hu : NormI x
    · exact norm_product hu (h.mp hu)
    · have hv := norm_product ((two_cosets hx).mpr hu)
        ((two_cosets hy).mpr (mt h.mpr hu))
      have hh := norm_product hv (norm_inverse (norm_square (show (3 : ℚ_[2]) ≠ 0 by norm_num)))
      rwa [show 3*x*(3*y)*((3:ℚ_[2])^2)⁻¹=x*y by ring] at hh

theorem class_product {a b : ℕ} {x y : ℚ_[2]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    Principal (a*b) (x*y) ↔ (Principal a x ↔ Principal b y) := by
  rw [principal_test _ (mul_ne_zero ha hb),principal_test _ ha,principal_test _ hb,
    Nat.cast_mul,mul_mul_mul_comm]
  exact norm_character (mul_ne_zero hx (by exact_mod_cast ha))
    (mul_ne_zero hy (by exact_mod_cast hb))

end Ternary
end QuadraticFormsAndSpinorGenera
