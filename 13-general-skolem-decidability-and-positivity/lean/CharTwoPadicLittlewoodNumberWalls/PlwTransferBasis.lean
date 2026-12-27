module

public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace Plw

variable {K : Type*} [Field K]
variable (P : Polynomial K) (hP : 0 < P.natDegree)

theorem positiveDegree_ne_zero {P : Polynomial K} (hP : 0 < P.natDegree) : P ≠ 0 := by
  intro h
  simp [h] at hP

/-- In increasing degree, the vectors are X^j P^k for j below the degree of P. -/
def blockSequence (h : 0 < P.natDegree) : Polynomial.Sequence K where
  elems' n := Polynomial.X ^ (n % P.natDegree) * P ^ (n / P.natDegree)
  degree_eq' n := by
    have hp := pow_ne_zero (n / P.natDegree) (positiveDegree_ne_zero h)
    have hx := pow_ne_zero (n % P.natDegree) (Polynomial.X_ne_zero (R := K))
    rw [Polynomial.degree_eq_natDegree (mul_ne_zero hx hp),
      Polynomial.natDegree_mul hx hp, Polynomial.natDegree_X_pow, Polynomial.natDegree_pow,
      Nat.mul_comm (n / P.natDegree), Nat.mod_add_div]

theorem blockSequence_unit (i : ℕ) :
    IsUnit ((blockSequence P hP) i).leadingCoeff :=
  isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr
    ((blockSequence P hP).ne_zero i))

theorem blockSequence_at {j : ℕ} (hj : j < P.natDegree) (k : ℕ) :
    (blockSequence P hP) (j + P.natDegree * k) = Polynomial.X ^ j * P ^ k := by
  change Polynomial.X ^ ((j + P.natDegree * k) % P.natDegree) *
    P ^ ((j + P.natDegree * k) / P.natDegree) = _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.add_mul_div_left _ _ hP,
    Nat.div_eq_of_lt hj, zero_add]

/-- The functional R ↦ [t⁻¹] R Θ(P), defined on the degree-ordered basis.
On X^j P^k with j < deg P, only S k / P contributes and only at the last j. -/
def substituted (h : 0 < P.natDegree) (S : ℕ → K) : Polynomial K →ₗ[K] K :=
  ((blockSequence P h).basis (blockSequence_unit P h)).constr K
    (fun n => if n % P.natDegree + 1 = P.natDegree
      then S (n / P.natDegree) / P.leadingCoeff else 0)

theorem substituted_block (S : ℕ → K) {j : ℕ} (hj : j < P.natDegree) (k : ℕ) :
    substituted P hP S (Polynomial.X ^ j * P ^ k) =
      if j + 1 = P.natDegree then S k / P.leadingCoeff else 0 := by
  rw [← blockSequence_at P hP hj, ← Polynomial.Sequence.basis_eq_self _
    (blockSequence_unit P hP), substituted, Module.Basis.constr_basis]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.add_mul_div_left _ _ hP,
    Nat.div_eq_of_lt hj, zero_add]

include hP in
/-- Every polynomial of degree below (d+1)e has d+1 digits of length e. -/
theorem blocks_exist {d : ℕ} (Q : Polynomial K)
    (hQ : Q.natDegree < (d + 1) * P.natDegree) :
    ∃ a : Fin P.natDegree → Fin (d + 1) → K,
      Q = ∑ j, ∑ k, a j k • (Polynomial.X ^ j.val * P ^ k.val) := by
  let v := fun x : Fin P.natDegree × Fin (d + 1) => Polynomial.X ^ x.1.val * P ^ x.2.val
  have hv : Q ∈ Submodule.span K (Set.range v) := by
    have hs : Q ∈ Polynomial.degreeLT K ((d + 1) * P.natDegree) :=
      Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt Polynomial.degree_le_natDegree
        (Nat.cast_lt.mpr hQ))
    rw [← (blockSequence P hP).span_degreeLT (fun i _ => blockSequence_unit P hP i)] at hs
    refine Submodule.span_mono ?_ hs
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨(⟨i % P.natDegree, Nat.mod_lt _ hP⟩,
      ⟨i / P.natDegree, (Nat.div_lt_iff_lt_mul hP).mpr hi⟩), rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv
  rw [Fintype.sum_prod_type] at hc
  exact ⟨fun j k => c (j, k), hc.symm⟩

include hP in
/-- Linear combinations against a nonconstant polynomial preserve nonvanishing. -/
theorem polynomial_packet_ne_zero {d : ℕ} (q : Fin (d+1) → K) (hq : q ≠ 0) :
    (∑ k, q k • P ^ k.val) ≠ 0 := by
  let f : Fin (d + 1) → ℕ := fun k => 0 + P.natDegree * k.val
  have hf : Function.Injective f := by
    intro a b hab
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hP (Nat.add_left_cancel hab))
  have hi := (blockSequence P hP).linearIndependent.comp f hf
  intro hz
  apply hq
  ext k
  apply (Fintype.linearIndependent_iff.mp hi q _ k)
  simpa only [Function.comp_apply, f, blockSequence_at P hP hP, pow_zero, one_mul] using hz

/-- A degree-ordered basis detects a nonzero value of a linear form below any cutoff. -/
theorem basis_detect {D : ℕ} (A : Polynomial.Sequence K)
    (L : Polynomial K →ₗ[K] K) (Q : Polynomial K) (hQ : Q.natDegree < D)
    (hne : L Q ≠ 0) :
    ∃ n < D, L (A n) ≠ 0 := by
  by_contra! hz
  apply hne
  have hs : Q ∈ Polynomial.degreeLT K D :=
    Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt Polynomial.degree_le_natDegree
      (Nat.cast_lt.mpr hQ))
  have hu : ∀ i < D, IsUnit (A i).leadingCoeff := fun i _ =>
    isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (A.ne_zero i))
  rw [← A.span_degreeLT hu] at hs
  refine LinearMap.mem_ker.mp (show Q ∈ L.ker from ?_)
  refine (Submodule.span_le.mpr ?_ : Submodule.span K (A '' Set.Iio D) ≤ L.ker) hs
  rintro _ ⟨i, hi, rfl⟩
  exact LinearMap.mem_ker.mpr (hz i hi)

/-- Every linear functional encodes an ordinary sequence of Laurent coefficients. -/
theorem residue_coefficients (L : Polynomial K →ₗ[K] K) (Q : Polynomial K) (n : ℕ) :
    L (Q * Polynomial.X ^ n) =
      ∑ j ∈ Finset.range (Q.natDegree + 1), L (Polynomial.X ^ (n+j)) * Q.coeff j := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  simp only [Finset.sum_mul, Polynomial.C_mul', smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, ← pow_add, Nat.add_comm]

/-- The multiplicative form of change of testing basis. -/
theorem test_basis_detect {D : ℕ} (A : Polynomial.Sequence K)
    (L : Polynomial K →ₗ[K] K) (Q R : Polynomial K) (hR : R.natDegree < D)
    (hne : L (Q * R) ≠ 0) :
    ∃ n < D, L (Q * A n) ≠ 0 := by
  exact basis_detect A (L.comp (LinearMap.mulLeft K Q)) R hR hne

theorem monomials_detect {D : ℕ} (L : Polynomial K →ₗ[K] K) (Q R : Polynomial K)
    (hR : R.natDegree < D) (hne : L (Q * R) ≠ 0) :
    ∃ n < D, L (Q * Polynomial.X ^ n) ≠ 0 := by
  let A : Polynomial.Sequence K := ⟨fun n => Polynomial.X ^ n, Polynomial.degree_X_pow⟩
  exact test_basis_detect A L Q R hR hne

theorem blocks_detect {D n : ℕ} (h : 0 < P.natDegree) (L : Polynomial K →ₗ[K] K)
    (Q : Polynomial K) (hn : n < D) (hne : L (Q * Polynomial.X ^ n) ≠ 0) :
    ∃ m < D, L (Q * (Polynomial.X ^ (m % P.natDegree) * P ^ (m / P.natDegree))) ≠ 0 := by
  refine test_basis_detect (blockSequence P h) L Q (Polynomial.X ^ n) ?_ hne
  rwa [Polynomial.natDegree_X_pow]

end Plw

end
