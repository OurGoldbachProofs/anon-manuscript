import NoetherCalogeroMoserAndBrauerObstructions.NcmOrientationDet
import NoetherCalogeroMoserAndBrauerObstructions.NcmFFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix Polynomial

theorem orientation_eval {E : Type*} [Field E] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) E) (h₂ : (2 : E) ≠ 0) :
    orientDet A = (2 : E)^n * A.charpoly.eval (2 : E)⁻¹ := by
  have he : (2 : E) • (scalar (Fin n) (2 : E)⁻¹ - A) = 1 - (2 : E) • A := by
    rw [smul_sub, scalar_apply, ← smul_one_eq_diagonal, smul_smul, mul_inv_cancel₀ h₂, one_smul]
  rw [orientDet, ← he, det_smul, Fintype.card_fin, eval_charpoly]

theorem isolate_coefficient {k E : Type*} [Field k] [Field E] [Algebra k E]
    (L : IntermediateField k E) (p : E[X]) (i : ℕ) (hi : i ≤ p.natDegree)
    (h : ∀ j ≤ p.natDegree, j ≠ i → p.coeff j ∈ L) (a : E) (ha : a ∈ L)
    (hn : a ≠ 0) (he : p.eval a ∈ L) : p.coeff i ∈ L := by
  rw [eval_eq_sum_range, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))] at he
  have hs : (∑ j ∈ (Finset.range (p.natDegree+1)).erase i, p.coeff j * a ^ j) ∈ L := by
    apply L.sum_mem
    intro j hj
    obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
    exact L.mul_mem (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj')) hji) (pow_mem ha _)
  have hm := L.div_mem (L.sub_mem he hs) (pow_mem ha i)
  rw [add_sub_cancel_right, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)] at hm
  exact hm

end NoetherCalogeroMoserAndBrauerObstructions
