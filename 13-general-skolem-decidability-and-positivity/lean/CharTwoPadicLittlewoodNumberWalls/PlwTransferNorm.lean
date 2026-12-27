module

public import CharTwoPadicLittlewoodNumberWalls.PlwTransferSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace Plw

variable {K : Type*} [Field K]
variable {c : ℝ}

/-- Depth n+1 corresponds to the coefficient of t^(-n-1). An exactly
polynomial input has fractional size zero. -/
def fractionalSize (c : ℝ) (Z : HahnSeries ℤ K) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, Z.coeff (n+1 : ℤ) ≠ 0 then
    (c ^ (Nat.find h + 1))⁻¹ else 0

def littlewoodProduct (c : ℝ) (P : Polynomial K) (Θ : HahnSeries ℤ K) (Q : Polynomial K) : ℝ :=
  c ^ Q.natDegree * (c ^ (multiplicity P Q * P.natDegree))⁻¹ *
    fractionalSize c (atInfinity Q * Θ)

def littlewoodInfimum (c : ℝ) (P : Polynomial K) (Θ : HahnSeries ℤ K) : ℝ :=
  sInf {x | ∃ Q : Polynomial K, Q ≠ 0 ∧ x = littlewoodProduct c P Θ Q}

theorem digit_threshold (hc : 1 < c) (d a n C : ℕ) :
    (c ^ C)⁻¹ ≤ c ^ d * (c ^ a)⁻¹ * (c ^ (n+1))⁻¹ ↔ n+a < d+C := by
  have hc0 := one_pos.trans hc
  rw [mul_assoc, ← mul_inv, ← pow_add, le_mul_inv_iff₀ (pow_pos hc0 _),
    inv_mul_le_iff₀ (pow_pos hc0 _), ← pow_add, pow_le_pow_iff_right₀ hc]
  omega

theorem fractional_threshold (hc : 1 < c) (Z : HahnSeries ℤ K) (d a C : ℕ) :
    (c ^ C)⁻¹ ≤ c ^ d * (c ^ a)⁻¹ * fractionalSize c Z ↔
      ∃ n : ℕ, n+a < d+C ∧ Z.coeff (n+1 : ℤ) ≠ 0 := by
  classical
  unfold fractionalSize
  split
  next h =>
    rw [digit_threshold hc]
    refine ⟨fun hh => ⟨Nat.find h, hh, Nat.find_spec h⟩, ?_⟩
    rintro ⟨n, hn, hz⟩
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.find_min' h hz) _) hn
  next h =>
    rw [mul_zero]
    refine ⟨fun hh => (not_lt_of_ge hh (inv_pos.mpr (pow_pos (one_pos.trans hc) C))).elim, ?_⟩
    rintro ⟨n, _, hn⟩
    exact (h ⟨n, hn⟩).elim

theorem fractional_adjacent (hc : 1 < c) (Z : HahnSeries ℤ K) (d a C : ℕ)
    (h : (c ^ (C+1))⁻¹ ≤ c ^ d * (c ^ a)⁻¹ * fractionalSize c Z)
    (hk : ¬(c ^ C)⁻¹ ≤ c ^ d * (c ^ a)⁻¹ * fractionalSize c Z) :
    c ^ d * (c ^ a)⁻¹ * fractionalSize c Z = (c ^ (C+1))⁻¹ := by
  classical
  unfold fractionalSize at h hk ⊢
  split
  next hz =>
    rw [dite_eq_left hz, digit_threshold hc] at h hk
    have he : a + (Nat.find hz + 1) = d + (C+1) := by omega
    rw [mul_assoc, ← mul_inv, ← pow_add, he, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos (one_pos.trans hc) d).ne', one_mul]
  next hz =>
    rw [dite_eq_right hz, mul_zero] at h
    exact (not_lt_of_ge h (inv_pos.mpr (pow_pos (one_pos.trans hc) _))).elim

variable (P : Polynomial K) (Θ : HahnSeries ℤ K)

theorem product_nonnegative (hc : 1 < c) (Q : Polynomial K) : 0 ≤ littlewoodProduct c P Θ Q := by
  have hc0 := (one_pos.trans hc).le
  refine mul_nonneg (mul_nonneg (pow_nonneg hc0 _) (inv_nonneg.mpr (pow_nonneg hc0 _))) ?_
  unfold fractionalSize
  split
  · exact inv_nonneg.mpr (pow_nonneg hc0 _)
  exact le_rfl

theorem littlewood_nonnegative (hc : 1 < c) : 0 ≤ littlewoodInfimum c P Θ := by
  apply Real.sInf_nonneg
  rintro _ ⟨Q, _, rfl⟩
  exact product_nonnegative P Θ hc Q

theorem littlewood_le_product (hc : 1 < c) {Q : Polynomial K} (hQ : Q ≠ 0) :
    littlewoodInfimum c P Θ ≤ littlewoodProduct c P Θ Q := by
  refine csInf_le ⟨0, ?_⟩ ⟨Q, hQ, rfl⟩
  rintro _ ⟨R, _, rfl⟩
  exact product_nonnegative P Θ hc R

theorem littlewood_threshold (hc : 1 < c) (C : ℕ) :
    (c ^ C)⁻¹ ≤ littlewoodInfimum c P Θ ↔ exponentBound P Θ C := by
  constructor
  · intro h Q hQ
    exact (fractional_threshold hc _ _ _ _).mp (h.trans (littlewood_le_product P Θ hc hQ))
  intro h
  refine le_csInf ⟨_, 1, one_ne_zero, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact (fractional_threshold hc _ _ _ _).mpr (h Q hQ)

theorem littlewood_positive (hc : 1 < c) :
    0 < littlewoodInfimum c P Θ ↔ ∃ C, exponentBound P Θ C := by
  constructor
  · intro h
    obtain ⟨C, hh⟩ := exists_pow_lt_of_lt_one h (inv_lt_one_of_one_lt₀ hc)
    rw [inv_pow] at hh
    exact ⟨C, (littlewood_threshold P Θ hc C).mp hh.le⟩
  rintro ⟨C, hC⟩
  exact lt_of_lt_of_le (inv_pos.mpr (pow_pos (one_pos.trans hc) _))
    ((littlewood_threshold P Θ hc C).mpr hC)

theorem littlewood_zero (hc : 1 < c) :
    littlewoodInfimum c P Θ = 0 ↔ ∀ C, ¬exponentBound P Θ C := by
  rw [← not_exists, ← littlewood_positive P Θ hc, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (littlewood_nonnegative P Θ hc)⟩

/-- If the least integer bound is B, the infimum is attained and equals c^(-B). -/
theorem littlewood_attained (hc : 1 < c) {B : ℕ} (hb : exponentBound P Θ B)
    (hmin : ∀ b < B, ¬exponentBound P Θ b) :
    littlewoodInfimum c P Θ = (c ^ B)⁻¹ ∧
      ∃ Q : Polynomial K, Q ≠ 0 ∧ littlewoodProduct c P Θ Q = (c ^ B)⁻¹ := by
  cases B with
  | zero =>
    obtain ⟨n, hn, _⟩ := hb 1 one_ne_zero
    rw [Polynomial.natDegree_one, Nat.zero_add] at hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ b =>
    have hs := (littlewood_threshold P Θ hc (b+1)).mpr hb
    have hf : ¬∀ Q : Polynomial K, Q ≠ 0 → (c ^ b)⁻¹ ≤ littlewoodProduct c P Θ Q := by
      intro h
      exact hmin b (Nat.lt_succ_self b) (fun Q hQ =>
        (fractional_threshold hc _ _ _ b).mp (h Q hQ))
    push Not at hf
    obtain ⟨Q, hQ, hq⟩ := hf
    have hval : littlewoodProduct c P Θ Q = (c ^ (b+1))⁻¹ :=
      fractional_adjacent hc _ _ _ b (hs.trans (littlewood_le_product P Θ hc hQ)) hq.not_ge
    exact ⟨le_antisymm ((littlewood_le_product P Θ hc hQ).trans_eq hval) hs, Q, hQ, hval⟩

variable (hP : 0 < P.natDegree) (S : ℕ → K)

theorem substituted_positive (hc : 1 < c) :
    0 < littlewoodInfimum c P (digitsAtInfinity P hP S).hsum ↔ ∃ B, Bounded S B := by
  rw [littlewood_positive P _ hc]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨_, (robertson_formal P hP S b).mp hb⟩
  rintro ⟨B, hb⟩
  refine ⟨B * P.natDegree, ?_⟩
  rw [robertson_formal, Nat.mul_div_cancel _ hP]
  exact hb

theorem substituted_minimum (hc : 1 < c) {B : ℕ} (hb : Bounded S B)
    (hmin : ∀ b < B, ¬Bounded S b) :
    littlewoodInfimum c P (digitsAtInfinity P hP S).hsum = (c ^ (B * P.natDegree))⁻¹ := by
  have hx : exponentBound P (digitsAtInfinity P hP S).hsum (B * P.natDegree) := by
    rw [robertson_formal, Nat.mul_div_cancel _ hP]
    exact hb
  refine (littlewood_attained P _ hc hx ?_).1
  intro b hd
  rw [robertson_formal]
  exact hmin _ ((Nat.div_lt_iff_lt_mul hP).mpr hd)

/-- Exact equality of the two real infima, including when both vanish. -/
theorem robertson_infimum (hc : 1 < c) :
    littlewoodInfimum c P (digitsAtInfinity P hP S).hsum =
      littlewoodInfimum c Polynomial.X (digitsAtInfinity Polynomial.X (by simp) S).hsum ^
        P.natDegree := by
  classical
  have hx : 0 < (Polynomial.X : Polynomial K).natDegree := by simp
  by_cases h : ∃ B, Bounded S B
  · have hb := Nat.find_spec h
    have hm : ∀ b < Nat.find h, ¬Bounded S b := fun _ bl => Nat.find_min h bl
    rw [substituted_minimum P hP S hc hb hm, substituted_minimum Polynomial.X hx S hc hb hm,
      Polynomial.natDegree_X, Nat.mul_one, pow_mul, inv_pow]
  have hz (Q : Polynomial K) (hq : 0 < Q.natDegree) :
      littlewoodInfimum c Q (digitsAtInfinity Q hq S).hsum = 0 := by
    apply le_antisymm _ (littlewood_nonnegative _ _ hc)
    exact not_lt.mp (fun hh => h ((substituted_positive Q hq S hc).mp hh))
  rw [hz P hP, hz Polynomial.X hx, zero_pow hP.ne']

end Plw

end
