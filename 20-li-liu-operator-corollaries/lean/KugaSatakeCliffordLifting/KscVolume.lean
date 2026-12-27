import KugaSatakeCliffordLifting.KscClassification
import KugaSatakeCliffordLifting.KscCenter

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}
open scoped TensorProduct
open QuadraticAlgebra

def normalizeQuad {d t : K} (u : K) (hu : u ≠ 0) (h : u*u*d = t) :
    Quad d ≃ₐ[K] Quad t := by
  let f : Quad d →ₐ[K] Quad t := QuadraticAlgebra.lift ⟨u⁻¹ • omega, by
    rw [smul_mul_assoc, mul_smul_comm, omega_mul_omega_eq_add, zero_smul,
      add_zero, zero_smul, add_zero, smul_smul, smul_smul, ← h, ← mul_inv,
      inv_mul_cancel_left₀ (mul_ne_zero hu hu)]⟩
  have hs : Function.Surjective f := by
    intro x
    refine ⟨⟨x.re,x.im*u⟩,?_⟩
    change x.re • (1 : Quad t) + (x.im*u) • (u⁻¹ • omega) = x
    rw [smul_smul, mul_inv_cancel_right₀ hu, re_smul_add_im_smul]
  have eq : Module.finrank K (Quad d) = Module.finrank K (Quad t) :=
    (finrank_eq_two _ _).trans (finrank_eq_two _ _).symm
  exact AlgEquiv.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq
    (f := f.toLinearMap)).mpr hs, hs⟩

def discFour (D : Orthogonal Q 3) := Q (D.b 0)*Q (D.b 1)*Q (D.b 2)*Q (D.b 3)
def discSix (D : Orthogonal Q 5) :=
  Q (D.b 0)*Q (D.b 1)*Q (D.b 2)*Q (D.b 3)*Q (D.b 4)*Q (D.b 5)

def volumeFour (D : Orthogonal Q 3) := pair Q (D.b 0) (D.b 1) * pair Q (D.b 2) (D.b 3)
def volumeSix (D : Orthogonal Q 5) :=
  pair Q (D.b 0) (D.b 1) * pair Q (D.b 2) (D.b 3) * pair Q (D.b 4) (D.b 5)

def scaleSix (D : Orthogonal Q 5) := -(Q (D.b 0)^4 * Q (D.b 1) * Q (D.b 2))

theorem scaleSixNe (D : Orthogonal Q 5) : scaleSix D ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (D.regular _)) (D.regular _))
    (D.regular _))

theorem shrinkFour (D : Orthogonal Q 3) :
    (-Q (D.b 0)) * (-Q (D.b 0)) * discFour D = (shrink (frame D)).q 0 := by
  change _ = -((-(Q (D.b 0) * Q (D.b 1))) * (-(Q (D.b 0) * Q (D.b 2)))) *
    (-(Q (D.b 0)*Q (D.b 3)))
  unfold discFour
  ring

theorem shrinkSix (D : Orthogonal Q 5) :
    scaleSix D * scaleSix D * (-discSix D) = (shrink (shrink (frame D))).q 0 := by
  let a := fun i => -(Q (D.b 0) * Q (D.b i))
  let b := fun i => -(a 1 * a 2) * a i
  change _ = -(b 3 * b 4) * b 5
  unfold b a scaleSix discSix
  ring

variable [Invertible (2 : K)]

def evenFour (D : Orthogonal Q 3) :
    quaternionBlock (frame D) ⊗[K] Quad (discFour D) ≃ₐ[K] even Q :=
  (Algebra.TensorProduct.congr AlgEquiv.refl
    (normalizeQuad _ (neg_ne_zero.mpr (D.regular 0)) (shrinkFour D))).trans (quaternary D)

abbrev biquat (D : Orthogonal Q 5) :=
  quaternionBlock (frame D) ⊗[K] quaternionBlock (shrink (frame D))

set_option maxHeartbeats 900000 in
def evenSix (D : Orthogonal Q 5) : biquat D ⊗[K] Quad (-discSix D) ≃ₐ[K] even Q :=
  (Algebra.TensorProduct.congr AlgEquiv.refl
    (normalizeQuad _ (scaleSixNe D) (shrinkSix D))).trans
    ((Algebra.TensorProduct.assoc K K K (quaternionBlock (frame D))
      (quaternionBlock (shrink (frame D))) (Quad ((shrink (shrink (frame D))).q 0))).trans (senary D))

omit [Invertible (2 : K)] in
theorem frontPair {a b c : V} (hab : Q.IsOrtho a b) :
    pair Q a b * pair Q a c = (-Q a) • pair Q b c := by
  rw [pairFlip hab, neg_mul, pairContract, neg_smul]

omit [Invertible (2 : K)] in
theorem rawFour (D : Orthogonal Q 3) :
    (shrink (frame D)).e 0 = (-Q (D.b 0)) • volumeFour D := by
  change pair Q (D.b 0) (D.b 1) * pair Q (D.b 0) (D.b 2) * pair Q (D.b 0) (D.b 3) = _
  rw [mul_assoc, frontPair (D.orth 0 2 (by decide)), mul_smul_comm]
  rfl

omit [Invertible (2 : K)] in
theorem rawSix (D : Orthogonal Q 5) :
    (shrink (shrink (frame D))).e 0 = scaleSix D • volumeSix D := by
  change (shrink (frame D)).e 0 * (shrink (frame D)).e 1 * (shrink (frame D)).e 2 = _
  rw [mul_assoc]
  change (pair Q (D.b 0) (D.b 1) * pair Q (D.b 0) (D.b 2) * pair Q (D.b 0) (D.b 3)) *
    ((block (frame D)).k * axis (frame D) 1 * ((block (frame D)).k * axis (frame D) 2)) = _
  rw [twoBlocks]
  change _ * ((-((-(Q (D.b 0)*Q (D.b 1))) * (-(Q (D.b 0)*Q (D.b 2))))) •
    (pair Q (D.b 0) (D.b 4) * pair Q (D.b 0) (D.b 5))) = _
  rw [mul_assoc (pair Q _ _) (pair Q _ _), frontPair (D.orth 0 2 (by decide)),
    frontPair (D.orth 0 4 (by decide))]
  simp only [volumeSix, scaleSix, mul_smul_comm, smul_mul_assoc]
  module

variable [CharZero K]

theorem fourCenter (D : Orthogonal Q 3) :
    (centralAction (evenFour D)).range = Subalgebra.center K (even Q) := by
  let := blockAz (frame D)
  exact exactCenter _

theorem sixCenter (D : Orthogonal Q 5) :
    (centralAction (evenSix D)).range = Subalgebra.center K (even Q) := by
  let := blockAz (frame D)
  let := blockAz (shrink (frame D))
  let := tensorAz (K := K) (A := quaternionBlock (frame D))
    (B := quaternionBlock (shrink (frame D)))
  exact exactCenter _

def fourSplit (D : Orthogonal Q 3) (r : K) (hr : r*r = discFour D) (hn : r ≠ 0) :=
  splitProduct (evenFour D) r hr hn

end KugaSatakeCliffordLifting
