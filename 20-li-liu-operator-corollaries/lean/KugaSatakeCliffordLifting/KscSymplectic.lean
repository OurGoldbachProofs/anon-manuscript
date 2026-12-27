import KugaSatakeCliffordLifting.KscMatrix
import KugaSatakeCliffordLifting.KscSpin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}
open Matrix
open scoped TensorProduct Kronecker

abbrev FourMat (K : Type*) := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K

def alternator (K : Type*) [Field K] : MatTwo K := !![0,1;-1,0]
def symplectic (K : Type*) [Field K] : FourMat K := alternator K ⊗ₖ (1 : MatTwo K)

theorem symplecticForm (K : Type*) [Field K] :
    (symplectic K)ᵀ = -symplectic K ∧ symplectic K * symplectic K = -1 := by
  have h : (alternator K)ᵀ = -alternator K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [alternator]
  have e : alternator K * alternator K = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [alternator,Matrix.mul_apply, Fin.sum_univ_succ]
  have t (a b : MatTwo K) : (a ⊗ₖ b)ᵀ = aᵀ ⊗ₖ bᵀ := rfl
  constructor
  · rw [symplectic,t,h,transpose_one]
    ext i j
    exact neg_mul ((alternator K) i.1 j.1) ((1 : MatTwo K) i.2 j.2)
  · rw [symplectic, ← mul_kronecker_mul,e,mul_one]
    conv => rhs; arg 1; rw [← one_kronecker_one (m := Fin 2) (n := Fin 2)]
    ext i j
    exact neg_mul ((1 : MatTwo K) i.1 j.1) ((1 : MatTwo K) i.2 j.2)

def revE (x : even Q) : even Q := ⟨reverse x.val, (reverse_mem_evenOdd_iff Q (n := 0)).mpr x.property⟩

theorem revProduct (x y : even Q) : revE (x*y) = revE y * revE x :=
  Subtype.ext (reverse.map_mul _ _)

def compatible (P : even Q ≃ₐ[K] FourMat K) : Subalgebra K (even Q) where
  carrier := {x | (P x)ᵀ * symplectic K = symplectic K * P (revE x)}
  add_mem' := by
    intro x y hx hy
    have e : revE (x+y) = revE x + revE y := Subtype.ext (map_add reverse _ _)
    simp only [Set.mem_ofPred_eq] at *
    rw [e,map_add,map_add,transpose_add,add_mul,mul_add,hx,hy]
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [revProduct,map_mul,map_mul,transpose_mul,mul_assoc,hx,← mul_assoc,hy,mul_assoc]
  algebraMap_mem' r := by
    have e : revE (algebraMap K (even Q) r) = algebraMap K (even Q) r :=
      Subtype.ext (reverse.commutes _)
    simp only [Set.mem_ofPred_eq,e,AlgEquiv.commutes]
    rw [Algebra.algebraMap_eq_smul_one, transpose_smul, transpose_one,
      smul_mul_assoc,mul_smul_comm,mul_one,one_mul]

variable (D : Orthogonal Q 4)

theorem reverseAxis (j : Fin 4) : revE ((frame D).e j) = -(frame D).e j := by
  apply Subtype.ext
  change reverse (ι Q (D.b 0) * ι Q (D.b j.succ)) = -(ι Q (D.b 0) * ι Q (D.b j.succ))
  rw [reverse.map_mul, reverse_ι, reverse_ι,
    ι_mul_ι_comm_of_isOrtho (D.orth _ _ (Fin.succ_ne_zero _))]

theorem reverseShrink (j : Fin 2) :
    revE ((shrink (frame D)).e j) = (shrink (frame D)).e j := by
  let F := frame D
  change revE (F.e 0 * F.e (second 2) * F.e j.succ.succ) = _
  rw [revProduct,revProduct,reverseAxis,reverseAxis,reverseAxis,neg_mul_neg,neg_mul,
    (frame D).anti (second 2) 0 (by decide), mul_neg,neg_neg]
  exact (kAxis (frame D) j).eq.symm

theorem allCompatible (P : even Q ≃ₐ[K] FourMat K)
    (h : (block (frame D)).i ∈ compatible P)
    (hj : (block (frame D)).j ∈ compatible P)
    (hk : ∀ j, (shrink (frame D)).e j ∈ compatible P) (x : even Q) :
    (P x)ᵀ * symplectic K = symplectic K * P (revE x) := by
  apply generated D (compatible P) _ x
  refine Fin.cases h (fun m => Fin.cases hj (fun j => ?_) m)
  have hb : (block (frame D)).k ∈ compatible P := mul_mem h hj
  have e := mul_mem hb (hk j)
  change (block (frame D)).k * ((block (frame D)).k * axis (frame D) j) ∈ compatible P at e
  rw [← mul_assoc, blockSquare, smul_mul_assoc, one_mul] at e
  have he := (compatible P).smul_mem e (twist (frame D))⁻¹
  rw [inv_smul_smul₀ (twistNZ _)] at he
  exact he

theorem spinPreserves (P : even Q ≃ₐ[K] FourMat K)
    (h : ∀ x, (P x)ᵀ * symplectic K = symplectic K * P (revE x)) (g : spinGroup Q) :
    (P (spinEven g))ᵀ * symplectic K * P (spinEven g) = symplectic K := by
  have e : revE (spinEven g) * spinEven g = 1 := by
    apply Subtype.ext
    have t := spinGroup.coe_star_mul_self g
    rwa [star_def, spinGroup.involute_eq g.property] at t
  rw [h,mul_assoc,← map_mul,e,map_one,mul_one]

end KugaSatakeCliffordLifting
