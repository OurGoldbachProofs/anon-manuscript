import CentralSimpleAlgebrasAndCubics.CentralProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Central

/-! Matrix stabilization, inverse classes and division representatives. -/

open Module TensorProduct

section

variable (F D : Type*) [Field F] [Ring D] [Algebra F D] {n m : ℕ}

/-- The matrix supported in a single column. -/
def putColumn (k : Fin n) : (Fin n → D) →ₗ[F] Matrix (Fin n) (Fin n) D where
  toFun x := Matrix.of fun i j => if j = k then x i else 0
  map_add' x y := by ext i j; by_cases h : j = k <;> simp [h]
  map_smul' r x := by ext i j; by_cases h : j = k <;> simp [h]

lemma putColumn_mul (k : Fin n) (x : Fin n → D) (y : Matrix (Fin n) (Fin n) D)
    (i j : Fin n) : (putColumn F D k x * y) i j = x i * y k j := by
  simp [Matrix.mul_apply, putColumn, ite_mul]

variable [FiniteDimensional F D] [NoZeroDivisors D] [NeZero m]

/-- Pull back the first column ideal. A single nonzero entry in the pullback
of the first diagonal idempotent gives an injection of an entire column. -/
lemma columnBound (e : Matrix (Fin n) (Fin n) D ≃ₐ[F] Matrix (Fin m) (Fin m) F) :
    n * finrank F D ≤ m := by
  let p : Matrix (Fin m) (Fin m) F := Matrix.single 0 0 1
  let y := e.symm p
  have hy : y ≠ 0 := by
    have hp : p ≠ 0 := by
      intro h
      have := congrArg (fun a => a 0 0) h
      simp [p] at this
    exact (map_ne_zero_iff e.symm e.symm.injective).mpr hp
  obtain ⟨k, j, hkj⟩ : ∃ k j, y k j ≠ 0 := by
    by_contra! h
    exact hy (Matrix.ext fun i j => h i j)
  let f : (Fin n → D) →ₗ[F] (Fin m → F) := {
    toFun := fun x i => e (putColumn F D k x) i 0
    map_add' := by intro x z; ext i; simp
    map_smul' := by intro r x; ext i; simp }
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' (i : Fin m) : e (putColumn F D k x) i 0 = 0 := congrFun hx i
    have hxy : putColumn F D k x * y = 0 := by
      apply e.injective
      rw [map_mul, map_zero, show e y = p from e.apply_symm_apply _]
      ext i j'
      by_cases h : (0 : Fin m) = j'
      · subst j'
        simp [p, Matrix.mul_apply, Matrix.single_apply, hx']
      · simp [p, Matrix.mul_apply, h]
    funext i
    have hi : x i * y k j = 0 := by rw [← putColumn_mul F D, hxy]; rfl
    exact (mul_eq_zero.mp hi).resolve_right hkj
  simpa [finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hi

/-- A stably split finite division algebra has dimension one. -/
theorem divisionRank [NeZero n] [Nontrivial D]
    (e : Matrix (Fin n) (Fin n) D ≃ₐ[F] Matrix (Fin m) (Fin m) F) :
    finrank F D = 1 := by
  have h := columnBound F D e
  have hdim : n * n * finrank F D = m * m := by
    simpa [finrank_matrix] using e.toLinearEquiv.finrank_eq
  have hm : m ≤ n := by
    apply Nat.le_of_mul_le_mul_right (c := m) _ (NeZero.pos m)
    rw [← hdim, mul_assoc]
    exact Nat.mul_le_mul_left _ h
  have hh := h.trans hm
  exact le_antisymm (Nat.le_of_mul_le_mul_left (by simpa using hh : n * finrank F D ≤ n * 1)
    (NeZero.pos n)) finrank_pos

end

universe u

variable (F A : Type u) [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [IsSimpleRing A] [Algebra.IsCentral F A]

section
variable (K R : Type*) [Field K] [Ring R] [Algebra K R]

def matrixOne : Matrix (Fin 1) (Fin 1) R ≃ₐ[K] R where
  toFun a := a 0 0
  invFun x := Matrix.of fun _ _ => x
  left_inv := by intro x; ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  map_mul' := by intro x y; simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' := by intro r; simp [Algebra.algebraMap_eq_smul_one]

end

theorem splitClass {n : ℕ} [NeZero n] (e : A ≃ₐ[F] Matrix (Fin n) (Fin n) F) :
    classOf F A = baseClass F := by
  apply Quotient.sound
  exact (show IsBrauerEquivalent (pack F A) (pack F F) from
    ⟨1, n, one_ne_zero, NeZero.ne _, ⟨(matrixOne F A).trans e⟩⟩)

theorem divisionClassRank [NoZeroDivisors A] (h : classOf F A = baseClass F) :
    finrank F A = 1 := by
  have rel : IsBrauerEquivalent (pack F A) (pack F F) := Quotient.exact h
  obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := rel
  have : NeZero n := ⟨hn⟩
  have : NeZero m := ⟨hm⟩
  exact divisionRank F A e

/-- Opposite algebras are inverse representatives in the Brauer quotient. -/
theorem inverseClass :
    let _ := simpleTensor F A Aᵐᵒᵖ
    let _ := tensorCentral F A Aᵐᵒᵖ
    classOf F (A ⊗[F] Aᵐᵒᵖ) = baseClass F := by
  let _ := simpleTensor F A Aᵐᵒᵖ
  let _ := tensorCentral F A Aᵐᵒᵖ
  have : NeZero (finrank F A) := ⟨finrank_pos.ne'⟩
  exact splitClass F _ ((tensorEnd F A).trans (LinearMap.toMatrixAlgEquiv (finBasis F A)))

end Central
end CentralSimpleAlgebrasAndCubics
