import AlgebraicLifting.Macaulay.VertexCriterion
import AlgebraicLifting.Macaulay.Elimination

/-! The common zero criterion, with no regularity condition on the correction determinant. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset


variable {n : ℕ} [NeZero n] {d : Fin n → ℕ} {K : Type} [Field K]

theorem resultant_zero_of_root (hd : ∀ i, 0 < d i) {f : Fin n → Form n K}
    (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hz : ∃ x : Fin n → K, x ≠ 0 ∧ ∀ i, eval x (f i) = 0) :
    macaulayResN d hd f = 0 := by
  obtain ⟨x,hx,hf'⟩ := hz
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  exact chart_zero hd hf (x := (x k)⁻¹ • x) (k := k)
    (fun i => by rw [(hf i).eval_smul,hf',mul_zero]) (inv_mul_cancel₀ hk)

theorem macaulay_iff [IsAlgClosed K] (hd : ∀ i, 0 < d i)
    {f : Fin n → Form n K} (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    macaulayResN d hd f = 0 ↔ ∃ x : Fin n → K, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 :=
  ⟨resultant_zero_implies_root hd hf,resultant_zero_of_root hd hf⟩

theorem all_minors_iff [IsAlgClosed K] (hd : ∀ i, 0 < d i)
    {f : Fin n → Form n K} (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    (∀ c : Rows d ↪ Flag d true, ((columns d f).submatrix id c).det = 0) ↔
      macaulayResN d hd f = 0 := by
  constructor
  · intro h
    apply (macaulay_iff hd hf).mpr
    by_contra hz
    obtain ⟨c,hc⟩ := Resultants.exists_full_minor (columns_surjective hd hf hz)
    exact hc (h c)
  exact fun h c => zero_dvd_iff.mp (h ▸ resultant_dvd_minor hd hf c)

end AlgebraicLifting.Macaulay
