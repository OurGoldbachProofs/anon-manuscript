import SerreUniformitySiegelAndNonSplitCartan.SusCCommute
import SerreUniformitySiegelAndNonSplitCartan.SusCDegree
import SerreUniformitySiegelAndNonSplitCartan.SusCMirror

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k] {u : k}

variable [Fact (¬ IsSquare u)]

theorem generator_square (g : GL (Fin 2) k) :
    g * embed u (generator u) ^ 2 * g⁻¹ = embed u (generator u) ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  change g.val * !![0,u*1;1,0] ^ 2 = !![0,u*1;1,0] ^ 2 * g.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem normalizer_cosets (g : GL (Fin 2) k)
    (h : g ∈ Subgroup.normalizer (torus u : Set (GL (Fin 2) k))) :
    g ∈ torus u ∨ g * (mirror k)⁻¹ ∈ torus u := by
  let w := generator u
  obtain ⟨z,hz⟩ := (Subgroup.mem_normalizer_iff.mp h (embed u w)).mp ⟨w,rfl⟩
  have e : z ^ 2 = w ^ 2 := by
    apply embed_injective u
    rw [map_pow, map_pow, hz, sq, mul_assoc, ← mul_assoc g⁻¹, ← mul_assoc g⁻¹,
      inv_mul_cancel, one_mul, ← mul_assoc, mul_assoc g (embed u w), ← sq]
    exact generator_square g
  have e' : z.val ^ 2 = w.val ^ 2 := congrArg Units.val e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e' with h1|h2
  · left
    apply centralizer_test
    rw [Units.ext h1, eq_mul_inv_iff_mul_eq] at hz
    exact hz.symm
  · right
    apply centralizer_test
    have he : (mirror k)⁻¹ * embed u w = embed u z * (mirror k)⁻¹ := by
      rw [mirror_inv, ← mul_inv_eq_iff_eq_mul, mirror_action]
      apply congrArg (embed u)
      apply Units.ext
      rw [h2]
      change star (generator u).val = - (generator u).val
      ext <;> simp [generator]
    change g * (mirror k)⁻¹ * embed u w = embed u w * (g * (mirror k)⁻¹)
    rw [mul_assoc, he, ← mul_assoc]
    have hinv : g * embed u z = embed u w * g := by
      have eqneg : (embed u z).val = -(embed u w).val := by
        change regular u z.val = - regular u w.val
        rw [h2]
        ext i j; fin_cases i <;> fin_cases j <;> simp [regular]
      have hd := congrArg Units.val (eq_mul_inv_iff_mul_eq.mp hz)
      rw [Units.val_mul, Units.val_mul, eqneg, neg_mul] at hd
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, eqneg, mul_neg, ← hd, neg_neg]
    rw [hinv, mul_assoc]

theorem nonsplit_normalizer_order [Finite k] [NeZero (2 : k)] :
    Nat.card (Subgroup.normalizer (torus u : Set (GL (Fin 2) k))) =
      2 * (Nat.card k ^ 2 - 1) := by
  rw [card_doubled _ _ (mirror_normalizes u) (mirror_outside u) normalizer_cosets, torus_order]

theorem nonsplit_normalizer_index [Finite k] [NeZero (2 : k)] :
    (Subgroup.normalizer (torus u : Set (GL (Fin 2) k))).index * 2 =
      Nat.card k * (Nat.card k - 1) := by
  apply linear_index
  rw [nonsplit_normalizer_order, linear_order]
  ring

end SerreUniformitySiegelAndNonSplitCartan.Cartan
