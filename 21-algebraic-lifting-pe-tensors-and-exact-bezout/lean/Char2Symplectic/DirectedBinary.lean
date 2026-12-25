import Char2Symplectic.DirectedBorder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic.Network
open Matrix Finset
variable {K : Type} [Field K] {n : ℕ}

abbrev Plane (K : Type) := Matrix (Fin 2) (Fin 2) K

def binary (W : Matrix (Fin n) (Fin n) K) (L N : Fin n → Plane K)
    (t : Fin n → K) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) K :=
  Matrix.of fun (i,a) (j,b) => (W i j • (1 : Plane K)) a b +
    if i = j then (L i + t i • (1 : Plane K) + (t i)^2 • N i) a b else 0

def peel (n : ℕ) : (Fin 2 ⊕ Fin n × Fin 2) ≃ Fin (n+1) × Fin 2 where
  toFun := Sum.elim (fun a => (0,a)) (fun p => (p.1.succ,p.2))
  invFun := fun p => Fin.cases (.inl p.2) (fun i => .inr (i,p.2)) p.1
  left_inv := by rintro (a|⟨i,a⟩) <;> simp
  right_inv := by rintro ⟨i,a⟩; cases i using Fin.cases <;> simp

def rest (W : Matrix (Fin (n+1)) (Fin (n+1)) K) (x : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => W i.succ j.succ + x * (W i.succ 0 * W 0 j.succ)

theorem firstBlock [Fintype K] [CharP K 2] (hk : 4 < Fintype.card K)
    (W : Matrix (Fin (n+1)) (Fin (n+1)) K) (L N : Fin (n+1) → Plane K) (t : Fin n → K) :
    ∑ x : K, x⁻¹ * (binary W L N (Fin.cons x t)).det =
      (L 0 0 0 + L 0 1 1) * (binary (rest W 0) (L ∘ Fin.succ) (N ∘ Fin.succ) t).det +
      ∑ x : K, x⁻¹ * (binary (rest W x) (L ∘ Fin.succ) (N ∘ Fin.succ) t).det := by
  let D := binary (rest W 0) (L ∘ Fin.succ) (N ∘ Fin.succ) t
  let R : Matrix (Fin 2) (Fin n × Fin 2) K :=
    Matrix.of fun a p => (W 0 p.1.succ • (1 : Plane K)) a p.2
  let S : Matrix (Fin n × Fin 2) (Fin 2) K :=
    Matrix.of fun p b => (W p.1.succ 0 • (1 : Plane K)) p.2 b
  let A := W 0 0 • (1 : Plane K) + L 0
  have eq (x : K) : (binary W L N (Fin.cons x t)).det =
      (fromBlocks (A + x • (1 : Plane K) + x^2 • N 0) R S D).det := by
    rw [← Matrix.det_submatrix_equiv_self (peel n)]
    congr 1
    ext (a|⟨i,a⟩) (b|⟨j,b⟩)
    all_goals simp [peel, binary, A, R, S, D, rest, add_assoc, Ne.symm (Fin.succ_ne_zero _)]
  have trace : A 0 0 + A 1 1 = L 0 0 0 + L 0 1 1 := by
    simp [A, add_add_add_comm (W 0 0), CharTwo.add_self_eq_zero]
  have changeW (x : K) : D + x • (S * R) =
      binary (rest W x) (L ∘ Fin.succ) (N ∘ Fin.succ) t := by
    ext ⟨i,a⟩ ⟨j,b⟩
    fin_cases a <;> fin_cases b <;>
      simp [D, binary, rest, S, R, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  simp only [eq]
  rw [borderCoeff hk, trace]
  simp only [changeW]
  rfl

variable [Fintype K] [CharP K 2]

theorem binaryCoefficient (hk : 4 < Fintype.card K)
    (W : Matrix (Fin n) (Fin n) K) (L N : Fin n → Plane K) :
    ∑ t : Fin n → K, (∏ i, (t i)⁻¹) * (binary W L N t).det =
      ∏ i, (L i 0 0 + L i 1 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g (x : K) (t : Fin n → K) :=
      (binary (rest W x) (L ∘ Fin.succ) (N ∘ Fin.succ) t).det
    let a (t : Fin n → K) := ∏ i, (t i)⁻¹
    let b := ∏ i : Fin n, (L i.succ 0 0 + L i.succ 1 1)
    have hi (x : K) : ∑ t, a t * g x t = b := ih _ _ _
    have h (t : Fin n → K) :
        ∑ x : K, (x⁻¹ * a t) * (binary W L N (Fin.cons x t)).det =
        (L 0 0 0 + L 0 1 1) * (a t * g 0 t) + ∑ x : K, x⁻¹ * (a t * g x t) := by
      simp only [mul_assoc, mul_left_comm _ (a t), ← mul_sum]
      rw [firstBlock hk]
      unfold g
      ring
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => K)), Fintype.sum_prod_type,
      Finset.sum_comm, Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    change ∑ t : Fin n → K, ∑ x : K, (x⁻¹ * a t) *
      (binary W L N (Fin.cons x t)).det = (L 0 0 0 + L 0 1 1) * b
    simp only [h, sum_add_distrib, ← mul_sum, hi]
    rw [Finset.sum_comm]
    simp only [← mul_sum, hi, ← sum_mul, invSum hk, zero_mul, add_zero]

theorem binaryInvertible (hk : 4 < Fintype.card K)
    (W : Matrix (Fin n) (Fin n) K) (L N : Fin n → Plane K)
    (h : ∀ i, L i 0 0 + L i 1 1 ≠ 0) :
    ∃ t, (binary W L N t).det ≠ 0 := by
  by_contra! ht
  have e := binaryCoefficient hk W L N
  simp only [ht, mul_zero, sum_const_zero] at e
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => h i)) e.symm

end Char2Symplectic.Network
