module
public import InterlacingAndEntropy.EntropyMixedChoice
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Mixed
open Finset Matrix


open scoped Matrix.Norms.L2Operator ComplexOrder
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem cap_norm {A : Matrix V V ℂ} (ha : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (h : Matching.Cap A.charpoly c) : ‖A‖ ≤ c := by
  have he := ha.isHermitian
  rw [he.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg (ha.eigenvalues_nonneg i)]
  apply h (he.eigenvalues i)
  rw [Polynomial.IsRoot.def, he.charpoly_eq, Polynomial.eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

theorem cap_norm_real {A : Matrix V V ℝ} (ha : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (h : Matching.Cap (A.map Complex.ofRealHom).charpoly c) : ‖A‖ ≤ c := by
  have he := ha.isHermitian
  rw [he.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Function.comp_apply, RCLike.norm_ofReal, abs_of_nonneg (ha.eigenvalues_nonneg i)]
  apply h (Complex.ofRealHom (he.eigenvalues i))
  rw [Polynomial.IsRoot.def, charpoly_map, Polynomial.eval_map_apply, he.charpoly_eq,
    Polynomial.eval_prod, prod_eq_zero (mem_univ i) (by simp), map_zero]

theorem block_cap {B : J → Matrix V V ℂ} {c : ℝ}
    (h : Matching.Cap (blockDiagonal B).charpoly c) (j : J) :
    Matching.Cap (B j).charpoly c := by
  intro z hz
  apply h z
  rw [Polynomial.IsRoot.def, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal,
    ← blockDiagonal_one (o := J) (m := V), ← blockDiagonal_smul, ← blockDiagonal_sub,
    det_blockDiagonal]
  apply prod_eq_zero (mem_univ j)
  rw [Polynomial.IsRoot.def, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hz
  exact hz

theorem scale_cap {A : Matrix V V ℂ} {c d : ℝ} (hd : 0 < d)
    (h : Matching.Cap ((d : ℂ) • A).charpoly c) :
    Matching.Cap A.charpoly (c / d) := by
  intro z hz
  rw [le_div_iff₀ hd, mul_comm]
  have he : ((d : ℂ) * z).re = d * z.re := by simp
  rw [← he]
  apply h
  rw [Polynomial.IsRoot.def, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hz ⊢
  rw [mul_smul, ← smul_sub, det_smul, hz, mul_zero]

theorem sample_norm {E Ω : Type} [Fintype E] [DecidableEq E] [Fintype Ω] [DecidableEq Ω]
    (v : E → Ω → V → ℂ) {w : E → Ω → ℝ} (hw : Matching.Law w)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, c < t → mixed (meanList w v) ((t : ℂ) • (1 : Matrix V V ℂ)) ≠ 0) :
    ∃ f, (∀ e, 0 < w e (f e)) ∧ ‖sample v f‖ ≤ c := by
  obtain ⟨f, hf, ht⟩ := sample_select v hw c h
  exact ⟨f, hf, cap_norm (sample_psd v f) hc ht⟩

end InterlacingAndEntropy.Mixed
