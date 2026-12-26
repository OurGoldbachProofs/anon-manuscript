import TwistCompatibility.Elliptic.Boundary.TangentMinors
import TwistCompatibility.Genus2.Minors.Presentation

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.Tangent
open Matrix Module
open MvPolynomial (X eval pderiv)
variable {K : Type} [Field K] {n v r : ℕ}

abbrev Poly (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K

variable (A : Matrix (Fin v) (Fin v) (Poly K n)) (Z : Matrix (Fin n) (Fin v) (Poly K n))
    (t : Fin n → K) (e : Fin r → Fin v)

/-- All ordered minors of order r+1. Repeated indices give zero rows. -/
def jacobian (r : ℕ) : Matrix
    ((Fin (r+1) → Fin v) × (Fin (r+1) → Fin v)) (Fin n) K :=
  Matrix.of fun ij i => eval t (pderiv i (A.submatrix ij.1 ij.2).det)

def chartJacobian : Matrix (Fin v) (Fin n) K :=
  Matrix.of fun j i => eval t (pderiv i (augmented A e j).det)

theorem chart_le : (chartJacobian A t e).rank ≤ (jacobian A t r).rank :=
  (jacobian A t r).rank_submatrix_le
    (fun j => (Fin.cons j e, Fin.cons j e)) id

theorem chart_zero (dt : Fin n → K) (h : jacobian A t r *ᵥ dt = 0) :
    chartJacobian A t e *ᵥ dt = 0 :=
  funext fun j => congrFun h (Fin.cons j e, Fin.cons j e)

variable [CharP K 2]
    (diag : ∀ w, w ⬝ᵥ A *ᵥ w = ∑ i, X i * (Z *ᵥ w) i ^ 2)
    (hr : (A.map (eval t)).rank = r)
    (hd : ((A.map (eval t)).submatrix e e).det ≠ 0)

include diag hr in
theorem gradient (j : Fin v) (i : Fin n) :
    chartJacobian A t e j i * ((A.map (eval t)).submatrix e e).det =
      (Z.map (eval t) *ᵥ companion (A.map (eval t)) e j) i ^ 2 := by
  have eq := cofactor_identity A e j
  rw [diag] at eq
  have d := congrArg (fun f => eval t (pderiv i f)) eq.symm
  have hn : eval t (augmented A e j).det = 0 := by
    rw [RingHom.map_det]
    exact minors_vanish e j _ hr
  simp only [MvPolynomial.pderiv_mul,map_add,map_mul,hn,zero_mul,add_zero,map_sum,
    MvPolynomial.pderiv_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,MvPolynomial.pderiv_X,
    Pi.single_apply,ite_mul,one_mul,mul_zero] at d
  simp [apply_ite (eval t),RingHom.map_mulVec,map_companion] at d
  rw [submatrix_map]
  change eval t (pderiv i (augmented A e j).det) * ((eval t).mapMatrix (A.submatrix e e)).det = _
  rwa [← RingHom.map_det]

include diag hr hd in
/-- Entrywise squares of all Z-images of kernel vectors lie in the row
space of the actual Jacobian. The only scalar factor is the pivot determinant. -/
theorem kernel_gradient (u : Fin v → K) (hu : A.map (eval t) *ᵥ u = 0) (i : Fin n) :
    ∑ j, u j ^ 2 * chartJacobian A t e j i =
      ((A.map (eval t)).submatrix e e).det * (Z.map (eval t) *ᵥ u) i ^ 2 := by
  apply mul_right_cancel₀ hd
  rw [Finset.sum_mul]
  simp_rw [mul_assoc,gradient A Z t e diag hr,← mul_pow,← sum_pow_char]
  have h := congrArg (fun w => (Z.map (eval t) *ᵥ w) i)
    (kernel_expansion e _ hr hd u hu)
  simp only [mulVec_sum,mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [h]
  ring

include diag hr hd in
theorem kernel_direction (dt : Fin n → K) (ht : chartJacobian A t e *ᵥ dt = 0)
    (u : Fin v → K) (hu : A.map (eval t) *ᵥ u = 0) :
    ∑ i, dt i * (Z.map (eval t) *ᵥ u) i ^ 2 = 0 := by
  apply (mul_eq_zero.mp (show ((A.map (eval t)).submatrix e e).det * _ = 0 from ?_)).resolve_left hd
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm ((A.map (eval t)).submatrix e e).det (dt _),
    ← kernel_gradient A Z t e diag hr hd u hu,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have h : ∑ i, chartJacobian A t e j i * dt i = 0 := congrFun ht j
  simp_rw [mul_comm (dt _),mul_assoc]
  rw [← Finset.mul_sum,h,mul_zero]

include diag hr hd in
theorem chart_rank (hz : Function.Injective (Z.map (eval t)).mulVec) :
    v - r ≤ (chartJacobian A t e).rank := by
  let T := A.map (eval t)
  let N := LinearMap.ker T.mulVecLin
  let b := Module.finBasis K N
  let Q : Matrix (Fin v) (Fin (finrank K N)) K := Matrix.of fun i j => (b j).val i
  have hq : Function.Injective Q.mulVec := by
    rw [mulVec_injective_iff]
    exact b.linearIndependent.map' N.subtype (LinearMap.ker_eq_bot.mpr N.subtype_injective)
  have hi : Function.Injective (Z.map (eval t) * Q).mulVec := by
    intro x y h
    rw [← mulVec_mulVec,← mulVec_mulVec] at h
    exact hq (hz h)
  let F := frobenius K 2
  have hinj := Genus2.Minors.map_independent F hi
  let J := chartJacobian A t e
  let C := (Q.map F)ᵀ * J
  have he : Cᵀ = (T.submatrix e e).det • (Z.map (eval t) * Q).map F := by
    ext i j
    exact kernel_gradient A Z t e diag hr hd (b j).val (b j).property i
  have hci : Function.Injective Cᵀ.mulVec := by
    intro x y h
    rw [he,smul_mulVec,smul_mulVec] at h
    exact hinj (smul_right_injective _ hd h)
  have hc : C.rank = finrank K N := by
    rw [LinearIndependent.rank_matrix (M := C) (mulVec_injective_iff.mp hci),Fintype.card_fin]
  have ht : T.rank + finrank K N = v := by
    simpa only [Module.finrank_pi,Fintype.card_fin,Matrix.rank,N] using T.mulVecLin.finrank_range_add_finrank_ker
  have hle := Matrix.rank_mul_le_right (Q.map F)ᵀ J
  change C.rank ≤ J.rank at hle
  rw [hc] at hle
  change T.rank = r at hr
  change _ ≤ J.rank
  omega

include diag hr in
theorem minors_differential (hs : Aᵀ = A) (hz : Function.Injective (Z.map (eval t)).mulVec) :
    v - r ≤ (jacobian A t r).rank ∧
    ∀ dt, jacobian A t r *ᵥ dt = 0 → ∀ u, A.map (eval t) *ᵥ u = 0 →
       ∑ i, dt i * (Z.map (eval t) *ᵥ u) i ^ 2 = 0 := by
  obtain ⟨e,he⟩ := principal_chart (A.map (eval t)) (by rw [← transpose_map,hs])
  subst r
  refine ⟨(chart_rank A Z t e diag rfl he hz).trans (chart_le A t e),?_⟩
  exact fun dt h => kernel_direction A Z t e diag rfl he dt (chart_zero A t e dt h)

end TwistCompatibility.Elliptic.Boundary.Tangent
