import Char2Symplectic.DoublePacking

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Spectrum
open Module Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Triangular separation via prefix products. In the application the
columns are proper suffixes followed by the marked vector. Rows are
prefixes followed by a fixed functional. The last row is a functional
which does not vanish on the marked vector. -/
theorem separatedSuffixes {n : ℕ} (W : Submodule K V) [FiniteDimensional K W]
    (v : Fin n → W) (p : Fin n → (W →ₗ[K] K))
    (diag : ∀ i, p i (v i) ≠ 0)
    (short : ∀ i j, i < j → p i (v j) = 0) :
    n ≤ finrank K W := by
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => p i (v j)
  have d : M.det ≠ 0 := by
    rw [det_of_isLowerTriangular M (fun i j h => short i j h)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => diag i
  have li : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c h
    have z : M.mulVec c = 0 := by
      ext i
      have e := congrArg (p i) h
      simpa [mulVec,dotProduct,M,map_sum,mul_comm] using e
    have eq := congrArg (M⁻¹.mulVec) z
    rw [Matrix.mulVec_mulVec,M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr d),
      one_mulVec,mulVec_zero] at eq
    rw [eq]
    simp
  simpa using li.fintype_card_le_finrank

theorem longUnitImpossible (k d : ℕ) (enough : 5 ≤ k)
    (bound : k*d ≤ (k-1)*4) (growth : k-1 ≤ d) : False := by
  have h : 4 ≤ d := by omega
  have := Nat.mul_le_mul_left k h
  omega

/-- No linear interior step survives past four sites. -/
theorem longBudget {I : Type*} (s : Finset I) (c : I → ℕ) (x y k : ℕ)
    (large : 5 ≤ k) (size : s.card+2 = k)
    (bill : x+y+(∑ i ∈ s, c i) = 16)
    (pos : ∀ i ∈ s, 1 ≤ c i)
    (growth : ∀ i ∈ s, c i = 1 → ∃ d : ℕ, k*d ≤ (k-1)*4 ∧ k-1 ≤ d)
    (hx : 4 ≤ x) (hy : 4 ≤ y) :
    k ≤ 6 ∧ (k = 6 → x = 4 ∧ y = 4 ∧ ∀ i ∈ s, c i = 2) := by
  have lo (i : I) (hi : i ∈ s) : 2 ≤ c i := by
    by_contra! l
    have := pos i hi
    obtain ⟨d,h,g⟩ := growth i hi (by omega)
    exact longUnitImpossible k d large h g
  have sum : 2 * s.card ≤ ∑ i ∈ s, c i := by
    simpa [mul_comm] using (Finset.sum_le_sum (f := fun _ => 2) lo)
  refine ⟨by omega,fun e => ⟨by omega,by omega,?_⟩⟩
  intro i hi
  have h := lo i hi
  by_contra bad
  have lt := Finset.sum_lt_sum (f := fun _ => 2) lo ⟨i,hi,by omega⟩
  simp only [Finset.sum_const,smul_eq_mul] at lt
  omega

/-- In a cyclic neighbour, a commutation law on a vector's orbit
gives an actual joint eigenvector whenever a rank-one spectral
projection is available on that orbit. -/
theorem commonFromProjection (A B P : End K V) (v : V) (μ : K)
    (U : Submodule K V) (hv : A v ∈ U)
    (ne : P v ≠ 0) (line : ∀ w ∈ U, ∃ b : K, P w = b • P v)
    (commuteOn : A (P v) = P (A v))
    (eigen : B (P v) = μ • P v) :
    ∃ u : V, u ≠ 0 ∧ ∃ a : K, A u = a • u ∧ B u = μ • u := by
  obtain ⟨a,h⟩ := line (A v) hv
  exact ⟨P v, ne, a, commuteOn.trans h, eigen⟩

end Char2Symplectic.Spectrum
