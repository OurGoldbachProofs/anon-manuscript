import KugaSatakeCliffordLifting.KscGamma
import KugaSatakeCliffordLifting.KscMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open Quaternion CliffordAlgebra
open scoped TensorProduct
variable {K : Type*} [Field K] {d : K}

theorem quatSeparates (x : ℍ[K]) (h : ∀ y, (x * star y).re = 0) : x = 0 := by
  have a := h ⟨1,0,0,0⟩
  have b := h ⟨0,1,0,0⟩
  have c := h ⟨0,0,1,0⟩
  have e := h ⟨0,0,0,1⟩
  simp at a b c e
  ext <;> assumption

theorem octSeparates (hd : d ≠ 0) (x : Oct K) (h : ∀ y, octB d x y = 0) : x = 0 := by
  apply Prod.ext
  · apply quatSeparates
    intro y
    have t := h (y,0)
    change (x.1 * star y).re - d * (x.2 * star (0:ℍ[K])).re = 0 at t
    simpa only [star_zero,mul_zero,re_zero,sub_zero] using t
  · apply quatSeparates
    intro y
    have t := h (0,y)
    change (x.1 * star (0:ℍ[K])).re - d * (x.2 * star y).re = 0 at t
    rw [star_zero,mul_zero,re_zero,zero_sub,neg_eq_zero] at t
    exact (mul_eq_zero.mp t).resolve_left hd

theorem octExt (hd : d ≠ 0) {x y : Oct K} (h : ∀ z, octB d x z = octB d y z) : x = y :=
  sub_eq_zero.mp (octSeparates hd _ (fun z => by rw [map_sub,LinearMap.sub_apply,h,sub_self]))

variable [CharZero K]

theorem diagonalOct (hd : d ≠ 0) : Nonempty (Orthogonal (octForm d) 7) := by
  have hs : LinearMap.IsSymm (octB d) := ⟨octSymm d⟩
  have h := LinearMap.BilinForm.exists_orthogonal_basis hs
  rw [dimensionOct] at h
  obtain ⟨b,h⟩ := h
  refine ⟨b,fun i j he => ?_,fun i hi => ?_⟩
  · change octB d (b i + b j) (b i + b j) = octB d (b i) (b i) + octB d (b j) (b j)
    rw [map_add (octB d),LinearMap.add_apply,map_add,map_add,h he,h he.symm,add_zero,zero_add]
  · apply b.ne_zero i
    apply octSeparates hd
    intro x
    rw [← b.sum_repr x,map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    have e : octB d (b i) (b j) = 0 := by
      by_cases hij : i = j
      · rw [← hij]; exact hi
      exact h hij
    rw [e,smul_zero]

variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
  (D : Orthogonal Q 7)

def fullFrame : Frame K (CliffordAlgebra Q) 8 where
  e i := ι Q (D.b i)
  q i := Q (D.b i)
  sq i := by rw [ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
  nz := D.regular
  anti i j h := ι_mul_ι_comm_of_isOrtho (D.orth _ _ h)

def factorEight (F : Frame K (CliffordAlgebra Q) 8) :=
  extendFactor F (extendFactor (shrink F) (factorFour (shrink (shrink F))))

variable {B : Type*} [Ring B] [Algebra K B]

def fullEight (G : Factor (fullFrame D) B) : B ≃ₐ[K] CliffordAlgebra Q := by
  let := Module.Finite.of_basis (bladeBasis Q D.b)
  let := Module.finite_of_finrank_pos (show 0 < Module.finrank K B by rw [G.size]; decide)
  have hs : Function.Surjective G.hom := by
    intro x
    change x ∈ G.hom.range
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r => exact G.hom.range.algebraMap_mem r
    | add _ _ h k => exact add_mem h k
    | ι_mul x v h =>
      refine mul_mem ?_ h
      rw [← D.b.sum_repr v,map_sum]
      exact G.hom.range.sum_mem fun i _ => by rw [map_smul]; exact G.hom.range.smul_mem (G.contains i) _
  have eq := G.size.trans (fullDimension Q D.b).symm
  exact AlgEquiv.ofBijective G.hom
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq (f := G.hom.toLinearMap)).mpr hs, hs⟩

theorem genericAz {n : ℕ} (F : Frame K (CliffordAlgebra Q) (n+2)) : IsAzumaya K (quaternionBlock F) :=
  quatAz (F.nz _) (F.nz _)

include D in
theorem eightAz : IsAzumaya K (CliffordAlgebra Q) := by
  let F := fullFrame D
  let G := shrink F
  let H := shrink G
  let L := shrink H
  let := genericAz F
  let := genericAz G
  let := genericAz H
  let := genericAz L
  let := tensorAz (K := K) (A := quaternionBlock H) (B := quaternionBlock L)
  let := tensorAz (K := K) (A := quaternionBlock G)
    (B := quaternionBlock H ⊗[K] quaternionBlock L)
  let := tensorAz (K := K) (A := quaternionBlock F)
    (B := quaternionBlock G ⊗[K] (quaternionBlock H ⊗[K] quaternionBlock L))
  exact IsAzumaya.of_AlgEquiv K _ _ (fullEight D (factorEight F))

theorem gammaBijective (hd : d ≠ 0) : Function.Bijective (cliffAction d) := by
  obtain ⟨E⟩ := diagonalOct hd
  let := eightAz E
  have inj := azFaithful (cliffAction d)
  have h : Module.finrank K (CliffordAlgebra (octForm d)) =
      Module.finrank K (Module.End K (DoubleOct K)) := by
    rw [fullDimension _ E.b, Module.finrank_linearMap K K, Module.finrank_prod,dimensionOct]
    rfl
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
    (f := (cliffAction d).toLinearMap)).mp inj⟩

end KugaSatakeCliffordLifting
