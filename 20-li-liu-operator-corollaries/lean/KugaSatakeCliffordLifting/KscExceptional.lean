import KugaSatakeCliffordLifting.KscFiveCriterion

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

/-- The symplectic matrices in the paired row indexing. -/
def symplecticFour (K : Type*) [Field K] : Submonoid (FourMat K) where
  carrier := {m | mᵀ * symplectic K * m = symplectic K}
  one_mem' := by simp
  mul_mem' := by
    intro m n hm hn
    simp only [Set.mem_ofPred_eq] at *
    rw [transpose_mul,mul_assoc nᵀ,mul_assoc nᵀ,← mul_assoc _ m n,hm,← mul_assoc,hn]

variable [CharZero K] (D : Orthogonal Q 4) (h : (frame D).q (second 2) = 1)
  (k : (shrink (frame D)).q (second 0) = 1) (a : (shrink (frame D)).q 0 = 1)

def symplecticEquiv (E : Orthogonal Q 4) (P : even Q ≃ₐ[K] FourMat K)
    (hp : ∀ x, (P x)ᵀ * symplectic K = symplectic K * P (revE x)) :
    spinGroup Q ≃* symplecticFour K where
  toFun g := ⟨P (spinEven g),spinPreserves P hp g⟩
  invFun m := ⟨(P.symm m.val).val, symplecticLift E P hp (P.symm m.val)
    (by rw [AlgEquiv.apply_symm_apply]; exact m.property)⟩
  left_inv g := Subtype.ext (congrArg (fun x : even Q => x.val) (P.symm_apply_apply (spinEven g)))
  right_inv m := Subtype.ext (P.apply_symm_apply m.val)
  map_mul' g f := Subtype.ext (map_mul P (spinEven g) (spinEven f))

def spinSymplecticEquiv : spinGroup Q ≃* symplecticFour K :=
  symplecticEquiv D (spinMatrix D h k) (symplecticAdjoint D h k a)

include a in
theorem spinImage (m : FourMat K) :
    mᵀ * symplectic K * m = symplectic K ↔ ∃ g : spinGroup Q, spinMatrix D h k (spinEven g) = m := by
  constructor
  · intro hm
    obtain ⟨g,hg⟩ := (spinSymplecticEquiv D h k a).surjective ⟨m,hm⟩
    exact ⟨g,congrArg Subtype.val hg⟩
  · rintro ⟨g,rfl⟩
    exact symplecticSpin D h k a g

end KugaSatakeCliffordLifting
