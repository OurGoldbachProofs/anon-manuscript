import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbWeyl

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cyclic
open Matrix
variable {R : Type*} [CommRing R]

theorem corner (r w : R) (h : w^2+w+1=0) :
    (diag r w)^2+r • diag r w+r^2 • (1:Mat R) =
      (3*r^2) • (single 0 0 1:Mat R) := by
  have v := unity h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag,single,sq] <;> grind

theorem edges (b : R) :
    (single 0 0 1:Mat R)*shift b=single 0 1 1 ∧
    (single 0 1 1:Mat R)*shift b=single 0 2 1 ∧
    shift b*(single 0 0 1:Mat R)=b • (single 2 0 1:Mat R) ∧
    shift b*(single 2 0 1:Mat R)=single 1 0 1 := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shift,single,Matrix.mul_apply]

theorem removeUnit (S : Subalgebra R (Mat R)) {a : R} {x : Mat R}
    (h : IsUnit a) (m : a • x ∈ S) : x ∈ S := by
  obtain ⟨t,e⟩ := h.exists_left_inv
  simpa [smul_smul,e] using S.smul_mem m t

theorem spans (r w b : R) (h : w^2+w+1=0)
    (hr : IsUnit r) (hb : IsUnit b) (ht : IsUnit (3:R)) :
    Algebra.adjoin R {diag r w,shift b}=⊤ := by
  let S := Algebra.adjoin R {diag r w,shift b}
  have I : diag r w ∈ S := Algebra.subset_adjoin (by simp)
  have J : shift b ∈ S := Algebra.subset_adjoin (by simp)
  have E : (single 0 0 1:Mat R) ∈ S :=
    removeUnit S (ht.mul (hr.pow 2)) ((corner _ _ h) ▸
      S.add_mem (S.add_mem (S.pow_mem I 2) (S.smul_mem I _)) (S.smul_mem S.one_mem _))
  obtain ⟨l,m,p,q⟩ := edges b
  have A : (single 0 1 1:Mat R) ∈ S := l ▸ S.mul_mem E J
  have B : (single 0 2 1:Mat R) ∈ S := m ▸ S.mul_mem A J
  have C : (single 2 0 1:Mat R) ∈ S := removeUnit S hb (p ▸ S.mul_mem J E)
  have D : (single 1 0 1:Mat R) ∈ S := q ▸ S.mul_mem J C
  have row (j : Fin 3) : (single 0 j 1:Mat R) ∈ S := by fin_cases j <;> assumption
  have col (i : Fin 3) : (single i 0 1:Mat R) ∈ S := by fin_cases i <;> assumption
  apply top_unique
  intro x _
  rw [matrix_eq_sum_single x]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  have one := S.mul_mem (col i) (row j)
  rw [single_mul_single_same,one_mul] at one
  have v : x i j • (single i j 1:Mat R)=single i j (x i j) := by
    ext k l
    simp [single]
  exact v ▸ S.smul_mem one _

open Polynomial
theorem splitChart [Nontrivial R] {a b w : R} (ha : IsUnit a) (hb : IsUnit b)
    (ht : IsUnit (3:R)) (h : w^2+w+1=0) :
    let f := X^3-C a
    let S := AdjoinRoot f
    let ι := algebraMap R S
    let r := AdjoinRoot.root f
    Module.finrank R S=3 ∧ r^3=ι a ∧ IsUnit (3*r^2) ∧
    Algebra.adjoin S {diag r (ι w),shift (ι b)}=⊤ ∧ IsAzumaya S (Mat S) := by
  intro f S ι r
  have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
  have eq : r^3=ι a := by
    have e : aeval r f=0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    simp [f,sub_eq_zero] at e
    exact e
  have hr : IsUnit r := by
    have v := ha.map ι
    rw [← eq,pow_succ] at v
    exact isUnit_of_mul_isUnit_right v
  have ht' : IsUnit (3:S) := by simpa [map_ofNat] using ht.map ι
  have e : (ι w)^2+ι w+1=0 := by simpa using congrArg ι h
  exact ⟨(AdjoinRoot.powerBasis' mon).finrank.trans ((AdjoinRoot.powerBasis'_dim mon).trans
    (natDegree_X_pow_sub_C _)),eq,ht'.mul (hr.pow 2),spans _ _ _ e hr (hb.map ι) ht',
    IsAzumaya.matrix S (Fin 3)⟩
end Cyclic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
