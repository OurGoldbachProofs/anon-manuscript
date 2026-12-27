module

public import CharTwoPadicLittlewoodNumberWalls.PlwShift
public import CharTwoPadicLittlewoodNumberWalls.PlwQuadratic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

variable {K : Type*} [Field K]

theorem binary_coeff_carry :
    (1 : ZMod 2) + 1 = 0 ∧ (1 : ℤ) + 1 = 2 ∧
    |(1 : ℝ) + 1| > max |(1 : ℝ)| |(1 : ℝ)| := by
  exact ⟨CharTwo.add_self_eq_zero _, rfl, by norm_num⟩

/-- Same five binary letters and different zero patterns. -/
theorem toeplitz_carry :
    (!![1,0,1; 1,1,0; 0,1,1] : Matrix (Fin 3) (Fin 3) (ZMod 2)).det = 0 ∧
    (!![1,0,1; 1,1,0; 0,1,1] : Matrix (Fin 3) (Fin 3) ℤ).det = 2 := by
  simp [Matrix.det_fin_three, CharTwo.add_self_eq_zero]

/-- The lifted digits have a nonzero 2 by 2 determinant, although its
image in the prime field vanishes. -/
theorem determinant_carry :
    (1 : ZMod 2)^2 - 1 * 1 = 0 ∧ (1 : ℤ)^2 - 3 * 1 = -2 := by
  norm_num

theorem finite_squares [Finite K] [CharP K 2] (z : K) : ∃ x : K, x^2 = z := by
  have h : Function.Injective (fun y : K => y^2) := by
    intro x y e
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun h => h.trans (CharTwo.neg_eq y))
  exact Finite.surjective_of_injective h z

theorem residue_failure [Finite K] [CharP K 2] (z : K) :
    ∃ x y : K, x^2 = z*y^2 ∧ y ≠ 0 := by
  obtain ⟨x,hx⟩ := finite_squares z
  exact ⟨x,1,by simp [hx],one_ne_zero⟩

theorem collapsed_roots [CharP K 2] {z : K} (r : ℕ) (h : z^(2^r) = -1) :
    z = 1 := by
  rw [CharTwo.neg_one_eq_one] at h
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ, pow_mul] at h
    apply ih
    have e : (z^(2^r))^2 = (1 : K)^2 := h.trans (one_pow _).symm
    simpa [CharTwo.neg_one_eq_one] using sq_eq_sq_iff_eq_or_eq_neg.mp e

theorem no_zero_bound (S : ℕ → K) : ¬ Bounded S 0 := by
  intro h
  obtain ⟨i,hi,_⟩ := h 0 0 (fun _ => 1) (fun e => one_ne_zero (congrFun e 0))
  omega

variable (P : Polynomial K) {c : ℝ}

theorem periodic_littlewood {S : ℕ → K} {s p : ℕ} (hp : 0 < p)
    (he : ∀ n, S (s+p+n) = S (s+n)) (hc : 1 < c) :
    littlewoodInfimum c P (series S) = 0 := by
  let Q : Polynomial K := Polynomial.X^(s+p) - Polynomial.X^s
  have hq : Q ≠ 0 := by
    intro hz
    have h := congrArg Polynomial.natDegree (sub_eq_zero.mp hz)
    simp only [Polynomial.natDegree_X_pow] at h
    omega
  rw [littlewood_zero _ _ hc]
  intro D h
  obtain ⟨n,_,hn⟩ := h Q hq
  apply hn
  rw [series, fractional_multiply]
  unfold Q
  rw [sub_mul, map_sub, ← pow_add, ← pow_add]
  have hz (i : ℕ) : substituted Polynomial.X (by simp) S (Polynomial.X ^ i) = S i := by
    rw [← fractional_coeff, substitution_X]
  rw [hz, hz, he, sub_self]


theorem quadratic_infimum [Finite K] (hp : 0 < P.natDegree)
    {Θ : HahnSeries ℤ K} {A B C : Polynomial K} (ha : A ≠ 0)
    (he : atInfinity A * Θ^2 + atInfinity B * Θ + atInfinity C = 0)
    (hc : 1 < c) : littlewoodInfimum c P Θ = 0 :=
  (littlewood_zero _ _ hc).mpr (quadratic_littlewood hp ha he)

/-- Even a degree-one bound on every digit of the initial series can coexist
with an unbounded set of degrees once all translates are included. -/
theorem fixed_gauss [Finite K] (hp : 0 < P.natDegree)
    {x : HahnSeries ℤ K} (hx : x ≠ 0) (hf : gauss x = x) (ho : x.order = 1)
    (hc : 1 < c) :
    DigitsBounded x 1 ∧ littlewoodInfimum c P x = 0 := by
  have hd : Deep x 1 := ho ▸ deep_order x
  constructor
  · intro n
    have e : gauss^[n] x = x := Function.iterate_fixed hf n
    rw [e]
    have := digit_degree hx hd
    exact ⟨hx, by omega⟩
  apply quadratic_infimum P hp (A := 1) (B := digit x) (C := -1) one_ne_zero _ hc
  have hv : x⁻¹ = x + atInfinity (digit x) := sub_eq_iff_eq_add.mp hf
  have e := inv_mul_cancel₀ hx
  rw [hv] at e
  rw [map_one, map_neg, map_one]
  linear_combination e

end Plw
