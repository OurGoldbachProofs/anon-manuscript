import AlgebraicLifting.Convex.DiscPolarization
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Simultaneous congruence for mixed discriminants

Right multiplication acts on every row chosen in the row expansion.
Transposition interchanges the two permutation indices up to reindexing.
Consequently any congruence has weight det(G)². The spectral theorem then
reduces a positive definite and a symmetric matrix to 1 and a diagonal.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

namespace AlgebraicLifting.Convex

open Matrix Equiv

variable {n : ℕ} {F : Type*} [Field F]
local notation "Mat" => Matrix (Fin n) (Fin n) F
local notation "RealMat" => Matrix (Fin n) (Fin n) ℝ

theorem mixedDisc_mul_right (A : Fin n → Mat) (G : Mat) :
    mixedDisc (fun i => A i * G) = mixedDisc A * G.det := by
  rw [mixedDisc_eq, mixedDisc_eq, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact det_mul (Matrix.of fun i j => A (σ i) i j) G

theorem mixedDisc_transpose (A : Fin n → Mat) :
    mixedDisc (fun i => (A i)ᵀ) = mixedDisc A := by
  rw [mixedDisc_eq, mixedDisc_eq]
  congr 1
  simp only [det_apply', of_apply, transpose_apply]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun σ τ : Perm (Fin n) =>
    ((τ.sign : ℤ) : F) * ∏ i, A (σ (τ i)) (τ i) i)]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin n)))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_rhs => rw [← Equiv.prod_comp τ]
  simp

theorem mixedDisc_mul_left (A : Fin n → Mat) (G : Mat) :
    mixedDisc (fun i => G * A i) = mixedDisc A * G.det := by
  rw [← mixedDisc_transpose]
  simp_rw [transpose_mul]
  rw [mixedDisc_mul_right, mixedDisc_transpose, det_transpose]

theorem mixedDisc_congr (A : Fin n → Mat) (G : Mat) :
    mixedDisc (fun i => Gᵀ * A i * G) = G.det ^ 2 * mixedDisc A := by
  rw [mixedDisc_mul_right, mixedDisc_mul_left, det_transpose]
  ring

theorem posDef_congr {A G : RealMat} (ha : A.PosDef) (hg : IsUnit G) :
    (Gᵀ * A * G).PosDef := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hg).mpr ha

theorem symm_congr {A : RealMat} (ha : A.IsSymm) (G : RealMat) :
    (Gᵀ * A * G).IsSymm := by
  unfold IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, ha.eq, mul_assoc]

theorem symm_spectral {A : RealMat} (ha : A.IsSymm) :
    ∃ U : RealMat, Uᵀ * U = 1 ∧
      Uᵀ * A * U = diagonal (isHermitian_iff_isSymm.mpr ha).eigenvalues := by
  let h := isHermitian_iff_isSymm.mpr ha
  let U := h.eigenvectorUnitary
  have hu : (U : RealMat)ᵀ * (U : RealMat) = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U
  refine ⟨U, hu, ?_⟩
  have he : A = (U : RealMat) * diagonal h.eigenvalues * (U : RealMat)ᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      h.spectral_theorem
  conv_lhs => rw [he]
  rw [← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]

theorem posDef_to_one {A : RealMat} (ha : A.PosDef) :
    ∃ G : RealMat, IsUnit G ∧ Gᵀ * A * G = 1 := by
  obtain ⟨U, _, hu⟩ := symm_spectral ha.isHermitian.isSymm
  let s := fun i => (Real.sqrt (ha.isHermitian.eigenvalues i))⁻¹
  suffices e : (U * diagonal s)ᵀ * A * (U * diagonal s) = 1 by
    refine ⟨_, ?_, e⟩
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    apply_fun Matrix.det at e
    rw [det_mul, det_one] at e
    exact right_ne_zero_of_mul (e.trans_ne one_ne_zero)
  rw [transpose_mul, diagonal_transpose, ← mul_assoc,
    mul_assoc (diagonal s * Uᵀ), mul_assoc (diagonal s), ← mul_assoc Uᵀ, hu, diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine (congrArg diagonal (funext fun i => ?_)).trans diagonal_one
  change (s i * ha.isHermitian.eigenvalues i) * s i = 1
  have hp := ha.eigenvalues_pos i
  have h : 0 < Real.sqrt (ha.isHermitian.eigenvalues i) := Real.sqrt_pos.mpr hp
  dsimp [s]
  field_simp
  exact (Real.sq_sqrt hp.le).symm

theorem simultaneous_diagonal {A C : RealMat} (ha : A.PosDef) (hc : C.IsSymm) :
    ∃ (G : RealMat) (x : Fin n → ℝ),
      IsUnit G ∧ Gᵀ * A * G = 1 ∧ Gᵀ * C * G = diagonal x := by
  obtain ⟨V, hvu, hv⟩ := posDef_to_one ha
  obtain ⟨U, hu, he⟩ := symm_spectral (symm_congr hc V)
  have eqn (M : RealMat) : (V * U)ᵀ * M * (V * U) = Uᵀ * (Vᵀ * M * V) * U := by
    simp only [transpose_mul, mul_assoc]
  have hA : (V * U)ᵀ * A * (V * U) = 1 := by rw [eqn, hv, mul_one, hu]
  have hU : IsUnit U := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    apply_fun Matrix.det at hu
    rw [det_mul, det_one] at hu
    exact right_ne_zero_of_mul (hu.trans_ne one_ne_zero)
  exact ⟨V * U, _, hvu.mul hU, hA, (eqn C).trans he⟩

end AlgebraicLifting.Convex
