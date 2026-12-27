import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbCyclicAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cyclic

open Polynomial
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

theorem generated (R : Type*) [CommRing R] [Algebra R A] (i j : A) :
    let D := Algebra.adjoin R {i,j}
    let I : D := ⟨i,Algebra.subset_adjoin (by simp)⟩
    let J : D := ⟨j,Algebra.subset_adjoin (by simp)⟩
    Algebra.adjoin R {I,J}=⊤ := by
  intro D I J
  let T := Algebra.adjoin R {I,J}
  apply top_unique
  rintro ⟨x,hx⟩ topX
  clear topX
  change (⟨x,hx⟩ : D) ∈ T
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with rfl|h
    · exact (Algebra.subset_adjoin (by simp) : I ∈ T)
    obtain rfl := Set.mem_singleton_iff.mp h
    exact (Algebra.subset_adjoin (by simp) : J ∈ T)
  | algebraMap r => exact T.algebraMap_mem r
  | add x y _ _ hx hy => exact T.add_mem hx hy
  | mul x y _ _ hx hy => exact T.mul_mem hx hy

/-- The coefficient ring is R, even when the cubic polynomial has no root in R. -/
def algebra (w a b : R) : Subalgebra R (Mat (AdjoinRoot (X^3-C a))) :=
  let ι := algebraMap R (AdjoinRoot (X^3-C a))
  Algebra.adjoin R {diag (AdjoinRoot.root _) (ι w),shift (ι b)}

theorem azumaya [Nontrivial R] {w a b : R} (h : w^2+w+1=0)
    (ht : IsUnit (3:R)) (ha : IsUnit a) (hb : IsUnit b) :
    IsAzumaya R (algebra w a b) ∧ Module.finrank R (algebra w a b)=9 := by
  let f := X^3-C a
  let S := AdjoinRoot f
  let ι := algebraMap R S
  let r := AdjoinRoot.root f
  let D := algebra w a b
  let I : D := ⟨diag r (ι w),Algebra.subset_adjoin (by left; rfl)⟩
  let J : D := ⟨shift (ι b),Algebra.subset_adjoin (by right; rfl)⟩
  have monic : f.Monic := monic_X_pow_sub_C _ (by decide)
  have deg : 0 < f.degree := by rw [degree_X_pow_sub_C (by decide : 0 < 3)]; decide
  have inj : Function.Injective ι := AdjoinRoot.of.injective_of_monic_of_degree_pos monic deg
  have faithful : FaithfulSMul R D := by
    apply (faithfulSMul_iff_algebraMap_injective R D).mpr
    intro x y e
    have k := congrArg (fun z : D => (z.val : Mat S) 0 0) e
    apply inj
    change (algebraMap R (Mat S) x) 0 0=(algebraMap R (Mat S) y) 0 0 at k
    simpa [Algebra.algebraMap_eq_smul_one,ι] using k
  have eq : r^3=ι a := (splitChart ha hb ht h).2.1
  have hw : (ι w)^2+ι w+1=0 := by simpa using congrArg ι h
  obtain ⟨a',b',w'⟩ := cubes r (ι w) (ι b) hw
  apply cyclicAzumaya (I:=I) (J:=J) h ht ha hb
  · apply Subtype.ext
    change shift (ι b)*diag r (ι w) = w • (diag r (ι w)*shift (ι b))
    exact w'.trans (IsScalarTower.algebraMap_smul S w _)
  · apply Subtype.ext
    change diag r (ι w)^3=algebraMap R (Mat S) a
    rw [a',eq,IsScalarTower.algebraMap_smul,Algebra.algebraMap_eq_smul_one]
  · apply Subtype.ext
    change shift (ι b)^3=algebraMap R (Mat S) b
    rw [b',IsScalarTower.algebraMap_smul,Algebra.algebraMap_eq_smul_one]
  exact generated R (diag r (ι w)) (shift (ι b))

end Cyclic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
