import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}

def normElement (x : CliffordAlgebra Q) := reverse x * x

theorem reverseWord (l : List V) :
    reverse (l.map (ι Q)).prod = (l.map (ι Q)).reverse.prod :=
  reverse_prod_map_ι l

theorem vectorNorm (x : V) :
    normElement (ι Q x) = algebraMap K _ (Q x) := by
  rw [normElement, reverse_ι, ι_sq_scalar]

theorem faithful (Q : QuadraticForm K V) [Invertible (2 : K)] :
    Function.Injective (ι Q) := by
  intro x y h
  have he := congrArg (equivExterior Q) h
  simp only [equivExterior, changeFormEquiv_apply, changeForm_ι] at he
  exact (ExteriorAlgebra.ι_inj K x y).mp he

def bladeBasis (Q : QuadraticForm K V) [Invertible (2 : K)] {n : ℕ}
    (b : Module.Basis (Fin n) K V) : Module.Basis (Finset (Fin n)) K (CliffordAlgebra Q) :=
  b.ExteriorAlgebra.map (equivExterior Q).symm

theorem fullDimension (Q : QuadraticForm K V) [Invertible (2 : K)] {n : ℕ}
    (b : Module.Basis (Fin n) K V) :
    Module.finrank K (CliffordAlgebra Q) = 2^n := by
  rw [Module.finrank_eq_card_basis (bladeBasis Q b), Fintype.card_finset, Fintype.card_fin]

def flipGrade (Q : QuadraticForm K V) (v : V) (i : ZMod 2) :
    evenOdd Q i →ₗ[K] evenOdd Q (1+i) :=
  ((LinearMap.mulLeft K (ι Q v)).comp (evenOdd Q i).subtype).codRestrict _
    (fun x => SetLike.mul_mem_graded (ι_mem_evenOdd_one Q v) x.property)

def swapGrade (t : V) (ht : Q t ≠ 0) : evenOdd Q 0 ≃ₗ[K] evenOdd Q 1 where
  toLinearMap := flipGrade Q t 0
  invFun := fun y => (Q t)⁻¹ • flipGrade Q t 1 y
  left_inv x := by
    apply Subtype.ext
    change (Q t)⁻¹ • (ι Q t * (ι Q t * x.val)) = x.val
    rw [← mul_assoc, ι_sq_scalar, ← Algebra.smul_def, inv_smul_smul₀ ht]
  right_inv y := by
    apply Subtype.ext
    change ι Q t * ((Q t)⁻¹ • (ι Q t * y.val)) = y.val
    rw [mul_smul_comm, ← mul_assoc, ι_sq_scalar, ← Algebra.smul_def, inv_smul_smul₀ ht]

theorem evenDimension [Invertible (2 : K)] {n : ℕ} (b : Module.Basis (Fin (n+1)) K V)
    (t : V) (ht : Q t ≠ 0) : Module.finrank K (even Q) = 2^n := by
  let := Module.Finite.of_basis (bladeBasis Q b)
  have e := Submodule.finrank_add_eq_of_isCompl (evenOdd_isCompl Q)
  rw [← (swapGrade t ht).finrank_eq, fullDimension Q b, pow_succ] at e
  change Module.finrank K (evenOdd Q 0) = _
  omega

def pair (Q : QuadraticForm K V) := (even.ι Q).bilin

def psi (Q : QuadraticForm K V) (t : V) : V →ₗ[K] Module.End K (even Q) :=
  LinearMap.mk₂ K (fun v x =>
    ⟨ι Q v * x.val * ι Q t, SetLike.mul_mem_graded
      (SetLike.mul_mem_graded (ι_mem_evenOdd_one Q v)
        (show x.val ∈ evenOdd Q 0 from x.property)) (ι_mem_evenOdd_one Q t)⟩)
    (fun _ _ _ => Subtype.ext (by simp only [map_add, add_mul]; rfl))
    (fun _ _ _ => Subtype.ext (by simp only [map_smul, smul_mul_assoc]; rfl))
    (fun _ _ _ => Subtype.ext (by simp only [Subalgebra.coe_add, mul_add, add_mul]))
    (fun _ _ _ => Subtype.ext (by simp only [Subalgebra.coe_smul, mul_smul_comm, smul_mul_assoc]))

theorem psiVal (t v : V) (x : even Q) :
    (psi Q t v x : CliffordAlgebra Q) = ι Q v * x.val * ι Q t := rfl

theorem psiInjective [Invertible (2 : K)] (t : V) (ht : Q t ≠ 0) :
    Function.Injective (psi Q t) := by
  intro a b e
  have h := congrArg (fun f : Module.End K (even Q) => (f 1).val) e
  simp only [psiVal, Subalgebra.coe_one, mul_one] at h
  exact faithful Q ((isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr ht)).mul_right_cancel h)

theorem psiClifford (t v w : V) :
    psi Q t v * psi Q t w + psi Q t w * psi Q t v =
      (Q t * QuadraticMap.polar Q v w) • (1 : Module.End K (even Q)) := by
  ext x
  change ι Q v * (ι Q w * x.val * ι Q t) * ι Q t +
    ι Q w * (ι Q v * x.val * ι Q t) * ι Q t = (Q t * QuadraticMap.polar Q v w) • x.val
  simp only [mul_assoc, ι_sq_scalar]
  rw [← mul_assoc (ι Q v), ← mul_assoc (ι Q w) (ι Q v), ← add_mul,
    ι_mul_ι_add_swap, ← Algebra.commutes (Q t), ← Algebra.smul_def, ← Algebra.smul_def, smul_smul,
    mul_comm]

end KugaSatakeCliffordLifting
