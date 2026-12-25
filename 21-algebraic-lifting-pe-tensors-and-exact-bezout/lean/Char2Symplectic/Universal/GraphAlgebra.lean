import Char2Symplectic.Universal.PointCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Universal.Graph

section Ring
variable {K : Type*} [CommRing K]

def J : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]

def A (s e z : K) : Matrix (Fin 2) (Fin 2) K :=
  !![s, 0; e, s + e] + z • 1 + z ^ 2 • (1 + J)

theorem pair_smul_left (x : K) (v w : V K) :
    pair (x • v) w = x * pair v w := by
  simp [pair, mul_add, mul_assoc]

theorem pair_smul_right (x : K) (v w : V K) :
    pair v (x • w) = x * pair v w := by
  simp [pair, mul_add, mul_left_comm]

variable [CharP K 2]

theorem graphIsotropic (s e z : K) :
    J * A s e z + (A s e z).transpose * J = e • J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, A, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> grind

theorem graphQuadricRemainder (s e z : K) (v : V K) :
    quadric s e v ((A s e z).mulVec v) = (e ^ 2 + e) * v 0 ^ 2 := by
  simp [quadric, pair, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, J, Matrix.one_apply]
  grind

theorem graphQuadric (s e z : K) (v : V K) (he : e^2 = e) :
    quadric s e v ((A s e z).mulVec v) = 0 := by
  rw [graphQuadricRemainder, he, CharTwo.add_self_eq_zero, zero_mul]

theorem graphDet (s e z w : K) :
    (A s e z - A s e w).det = (z + w)^2 := by
  simp [Matrix.det_fin_two, A, J]
  grind

theorem graphDisjoint [NoZeroDivisors K] {s e z w : K} (h : z ≠ w) {v : V K}
    (hv : (A s e z).mulVec v = (A s e w).mulVec v) : v = 0 := by
  have hd : (A s e z - A s e w).det ≠ 0 := by
    rw [graphDet]
    exact pow_ne_zero _ (mt CharTwo.add_eq_zero.mp h)
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  rw [Matrix.sub_mulVec, hv, sub_self, Matrix.mulVec_zero]

theorem graphProduct (z : K) :
    (z • (1 : Matrix (Fin 2) (Fin 2) K) + z^2 • (1 + J)) *
      ((1 + z) • 1 + z • J) = z • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> grind

theorem schurReciprocity {m n : Type*} [Fintype m] [DecidableEq m]
    (W : Matrix n n K) (B : Matrix m n K) (D : Matrix m m K) (h : D.transpose = D) :
    W - B.transpose * D⁻¹ * B + (W - B.transpose * D⁻¹ * B).transpose =
      W + W.transpose := by
  have hS : (B.transpose * D⁻¹ * B).transpose = B.transpose * D⁻¹ * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, h, Matrix.mul_assoc]
  rw [Matrix.transpose_sub, hS]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply]
  grind

def flipV (a : V K) : V K := ![a 1, a 0]

def mix (z : K) (a : V K) : V K := (1 + z) • a + z • flipV a

theorem mix_twice (z : K) (a : V K) : mix z (mix z a) = a := by
  ext i
  fin_cases i
  · change (1+z) * ((1+z) * a 0 + z * a 1) + z * ((1+z) * a 1 + z * a 0) = a 0
    grind
  · change (1+z) * ((1+z) * a 1 + z * a 0) + z * ((1+z) * a 0 + z * a 1) = a 1
    grind

theorem mix_ne_zero (z : K) {a : V K} (h : a ≠ 0) : mix z a ≠ 0 := by
  intro he
  apply h
  rw [← mix_twice z a, he]
  ext i
  fin_cases i <;> simp [mix, flipV]

theorem graphInterpolate (s e z : K) (a : V K) :
    (1 + z) • (A s e 0).mulVec a + z • (A s e 1).mulVec (flipV a) =
    (A s e z).mulVec (mix z a) := by
  ext i
  fin_cases i <;>
    simp [mix, flipV, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, J, Matrix.one_apply] <;>
    grind

theorem samePair (s e z : K) (a b : V K) :
    pair a ((A s e z).mulVec b) + pair ((A s e z).mulVec a) b + e * pair a b = 0 := by
  simp [pair, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, J, Matrix.one_apply]
  grind

theorem endpointPair (s e : K) (a b : V K) :
    pair a ((A s e 1).mulVec b) + pair ((A s e 0).mulVec a) b + e * pair a b =
      a 0 * b 0 + a 1 * b 1 := by
  simp [pair, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, J, Matrix.one_apply]
  grind

end Ring

section Field
variable {K : Type*} [Field K] [CharP K 2]

theorem rescale {a b : V K} (hb : b ≠ 0) (hab : a 0 * b 0 + a 1 * b 1 = 0) :
    ∃ c : K, c • b = flipV a := by
  have h := CharTwo.add_eq_zero.mp hab
  by_cases h0 : b 0 = 0
  · have h1 : b 1 ≠ 0 := by
      intro hz
      apply hb
      ext i
      fin_cases i <;> simp [h0, hz]
    have ha : a 1 = 0 := (mul_eq_zero.mp (by rw [← h, h0, mul_zero])).resolve_right h1
    refine ⟨a 0 / b 1, ?_⟩
    ext i
    fin_cases i <;> simp [flipV, h0, ha, h1]
  · refine ⟨a 1 / b 0, ?_⟩
    ext i
    fin_cases i <;> simp [flipV, h0]
    field_simp
    exact h.symm.trans (mul_comm _ _)

end Field

#print axioms graphIsotropic
#print axioms graphQuadric
#print axioms graphDet
#print axioms graphDisjoint
#print axioms graphProduct
#print axioms schurReciprocity
#print axioms graphInterpolate
#print axioms pair_smul_left
#print axioms pair_smul_right
#print axioms graphQuadricRemainder
#print axioms mix_twice
#print axioms mix_ne_zero
#print axioms samePair
#print axioms endpointPair
#print axioms rescale

end Char2Symplectic.Universal.Graph
