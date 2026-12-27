import KugaSatakeCliffordLifting.KscFactor
import KugaSatakeCliffordLifting.KscPlane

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
variable {n : ℕ} {B : Type*} [Ring B] [Algebra K B]

structure Orthogonal (Q : QuadraticForm K V) (n : ℕ) where
  b : Module.Basis (Fin (n+1)) K V
  orth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)
  regular : ∀ j, Q (b j) ≠ 0

variable (D : Orthogonal Q n)

def frame : Frame K (even Q) n where
  e i := pair Q (D.b 0) (D.b i.succ)
  q i := -(Q (D.b 0) * Q (D.b i.succ))
  sq i := pairSquares (D.orth _ _ (Ne.symm (Fin.succ_ne_zero i)))
  nz i := neg_ne_zero.mpr (mul_ne_zero (D.regular _) (D.regular _))
  anti i j h := pairSwap (D.orth _ _ (Ne.symm (Fin.succ_ne_zero i)))
    (D.orth _ _ (Ne.symm (Fin.succ_ne_zero j))) (D.orth _ _ (by simpa using h))

theorem generated (S : Subalgebra K (even Q)) (h : ∀ j, (frame D).e j ∈ S)
    (x : even Q) : x ∈ S := by
  have row (j : Fin (n+1)) : pair Q (D.b 0) (D.b j) ∈ S := by
    refine Fin.cases ?_ h j
    rw [pairSelf]
    exact S.smul_mem S.one_mem _
  have col (i : Fin (n+1)) : pair Q (D.b i) (D.b 0) ∈ S := by
    by_cases hi : i = 0
    · rw [hi]; exact row 0
    rw [pairFlip (D.orth _ _ hi)]
    exact S.neg_mem (row i)
  have entry (i j) : pair Q (D.b i) (D.b j) ∈ S := by
    have e := S.smul_mem (S.mul_mem (col i) (row j)) (Q (D.b 0))⁻¹
    rwa [pairContract, inv_smul_smul₀ (D.regular _)] at e
  have allPairs (v w : V) : pair Q v w ∈ S := by
    rw [← D.b.sum_repr v, ← D.b.sum_repr w, map_sum (pair Q), LinearMap.sum_apply]
    refine S.sum_mem fun i _ => ?_
    rw [map_smul (pair Q), LinearMap.smul_apply, map_sum]
    exact S.smul_mem (S.sum_mem fun j _ => by rw [map_smul]; exact S.smul_mem (entry i j) _) _
  obtain ⟨x,hx⟩ := x
  induction x, hx using even_induction with
  | algebraMap r => exact S.algebraMap_mem r
  | add _ _ _ _ a b => exact S.add_mem a b
  | ι_mul_ι_mul a b _ _ ih => exact S.mul_mem (allPairs a b) ih

variable [Invertible (2 : K)]

def classify (G : Factor (frame D) B) : B ≃ₐ[K] even Q := by
  have hd := evenDimension D.b _ (D.regular 0)
  let := Module.finite_of_finrank_pos (G.size.symm ▸ (by positivity : 0 < (2:ℕ)^n) :
    0 < Module.finrank K B)
  let := Module.finite_of_finrank_pos (show 0 < Module.finrank K (even Q) by rw [hd]; positivity)
  have hs : Function.Surjective G.hom := fun x => generated D G.hom.range G.contains x
  exact AlgEquiv.ofBijective G.hom
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (G.size.trans hd.symm)
      (f := G.hom.toLinearMap)).mpr hs, hs⟩

def ternary (E : Orthogonal Q 2) := classify E (twoFactor (frame E))
def quaternary (E : Orthogonal Q 3) := classify E (factorThree (frame E))
def quinary (E : Orthogonal Q 4) := classify E (factorFour (frame E))
def senary (E : Orthogonal Q 5) := classify E (factorFive (frame E))
def octonary (E : Orthogonal Q 7) := classify E (factorSeven (frame E))

variable [CharZero K]

omit [Invertible (2 : K)] in
theorem blockAz (G : Frame K (even Q) (n+2)) : IsAzumaya K (quaternionBlock G) :=
  quatAz (G.nz _) (G.nz _)

theorem ternaryAz (E : Orthogonal Q 2) : IsAzumaya K (even Q) := by
  let := blockAz (frame E)
  exact IsAzumaya.of_AlgEquiv K _ _ (ternary E)

theorem quinaryAz (E : Orthogonal Q 4) : IsAzumaya K (even Q) := by
  let := blockAz (frame E)
  let := blockAz (shrink (frame E))
  let := tensorAz (K := K) (A := quaternionBlock (frame E))
    (B := quaternionBlock (shrink (frame E)))
  exact IsAzumaya.of_AlgEquiv K _ _ (quinary E)

end KugaSatakeCliffordLifting
