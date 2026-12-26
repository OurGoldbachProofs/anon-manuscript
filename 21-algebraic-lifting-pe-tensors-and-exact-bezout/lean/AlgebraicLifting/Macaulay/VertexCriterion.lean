import AlgebraicLifting.Macaulay.Maximal
import AlgebraicLifting.Macaulay.VertexDeformation
import AlgebraicLifting.Resultants.MacaulayCriterion

/-! From the isolated affine vertex to a nonvanishing maximal minor. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset


variable {n : ℕ} {d : Fin n → ℕ} {K : Type} [Field K] {f : Fin n → Form n K}

def extract (d : Fin n → ℕ) (p : Form n K) := fun s : Rows d => p.coeff s.val

theorem extract_mul (hf : ∀ i, (f i).IsHomogeneous (d i)) (i : Fin n) (p : Form n K) :
    extract d (f i * p) ∈ (columns d f).mulVecLin.range := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add,show extract d (f i*p + f i*q) = extract d (f i*p) + extract d (f i*q) by
      ext; simp [extract]]
    exact Submodule.add_mem _ hp hq
  | monomial a r =>
    by_cases ha : d i + a.degree = critical d
    · let t : Rows d := ⟨Finsupp.single i (d i) + a,mem_layers.mpr
        (by rw [map_add,Finsupp.degree_single,add_zero,ha])⟩
      let u : Flag d true := ⟨(t,{i}),singleton_subset_iff.mpr
        (hit.mpr (Finsupp.single_le_iff.mp le_self_add)),by simp⟩
      refine ⟨Pi.single u r,?_⟩
      funext s
      rw [mulVecLin_apply,mulVec_single]
      have h : columns d f s u = (f i * monomial a 1).coeff s.val := by
        rw [columns,submatrix_apply,id_eq,differential,of_apply,Fintype.sum_eq_single i]
        · simp [boundaryStep,u,emptyFlag,orientation,filter_singleton,entry,t]
        intro j hj
        simp [boundaryStep,u,hj]
      change columns d f s u * r = _
      rw [h,extract,show monomial a r = (C r * monomial a 1 : Form n K) by rw [C_mul_monomial,mul_one],
        mul_left_comm,coeff_C_mul,mul_comm]
    have he : extract d (f i * monomial a r) = 0 := by
      funext s
      have hh : s.val.degree + 0 = critical d := layer_degree s
      exact ((hf i).mul (isHomogeneous_monomial (d := a) r rfl)).coeff_eq_zero (by omega)
    rw [he]
    exact Submodule.zero_mem _

theorem extract_mem (hf : ∀ i, (f i).IsHomogeneous (d i)) {p : Form n K}
    (hp : p ∈ Ideal.span (Set.range f)) : extract d p ∈ (columns d f).mulVecLin.range := by
  obtain ⟨v,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  have h : extract d (∑ i, v i * f i) = ∑ i, extract d (f i * v i) := by
    funext s
    simp only [Finset.sum_apply,extract,coeff_sum,mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => extract_mul hf i (v i)

set_option maxHeartbeats 500000 in
theorem columns_surjective [IsAlgClosed K] (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hz : ¬ ∃ x : Fin n → K, x ≠ 0 ∧ ∀ i, eval x (f i) = 0) :
    Function.Surjective (columns d f).mulVec := by
  intro v
  change v ∈ (columns d f).mulVecLin.range
  have h : expandLayer v ∈ Ideal.span (Set.range f) := by
    rw [expandLayer]
    apply Ideal.sum_mem
    intro s _
    rw [show monomial s.val (v s) = (C (v s) * monomial s.val 1 : Form n K)
      by rw [C_mul_monomial, mul_one]]
    exact Ideal.mul_mem_left _ _ (no_root_span hd hf hz s)
  have hv := extract_mem hf h
  rw [show extract d (expandLayer v) = v from funext (coeff_expandLayer v)] at hv
  exact hv

theorem resultant_zero_implies_root [IsAlgClosed K] (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (h : macaulayResN d hd f = 0) :
    ∃ x : Fin n → K, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  by_contra hz
  obtain ⟨c,hc⟩ := Resultants.exists_full_minor (columns_surjective hd hf hz)
  exact hc (zero_dvd_iff.mp (h ▸ resultant_dvd_minor hd hf c))

end AlgebraicLifting.Macaulay
