import AllGenusPrimeTwist.BlockDeterminant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Linear part of removing a new place. A local graph is specified by a
map from valuations to units. The first factor of an ambient pair consists
of classes supported at the old places. -/
namespace AllGenusPrimeTwist.Bridge
open Module LinearMap
abbrev F := ZMod 2
abbrev Vec (ι : Type) := ι → F
variable {ι τ : Type}

/-- Reciprocity against the valuation basis recovers the missing local condition. -/
theorem automatic {U : Type} [Zero U] (pair : U → U → F)
    (faithful : ∀ u, (∀ v, pair u v = 0) → u = 0)
    (old : Vec ι → Prop) (unit : Vec ι → U)
    (law : ∀ a, old a → ∀ v, pair (unit a) v = 0) :
    ∀ a, old a → unit a = 0 :=
  fun a ha => faithful _ (law a ha)

def proj (S : Submodule F (Vec ι × Vec τ)) : S →ₗ[F] Vec τ :=
  (LinearMap.snd F (Vec ι) (Vec τ)).comp S.subtype

variable [Fintype ι]

def toSlice (S : Submodule F (Vec ι × Vec τ)) (M : Matrix ι ι F)
    (slice : ∀ x, (x,0) ∈ S ↔ M.mulVec x = 0) :
    LinearMap.ker M.mulVecLin ≃ₗ[F] LinearMap.ker (proj S) where
  toFun x := ⟨⟨(x.val,0), (slice _).mpr x.property⟩, rfl⟩
  invFun y := ⟨y.val.val.1, (slice _).mp (by
    have e : y.val.val.2 = 0 := y.property
    rw [← e, Prod.mk.eta]
    exact y.val.property)⟩
  left_inv x := rfl
  right_inv y := by
    have e : y.val.val.2 = 0 := y.property
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl e.symm
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (zero_add _).symm
  map_smul' c x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (smul_zero c).symm

variable [Fintype τ]

theorem remove (S : Submodule F (Vec ι × Vec τ)) (M : Matrix ι ι F)
    (slice : ∀ x, (x,0) ∈ S ↔ M.mulVec x = 0)
    (roots : ∀ y, ∃ x, (x,y) ∈ S) :
    finrank F S = Fintype.card τ + Block.nullity M := by
  have surj : Function.Surjective (proj S) := by
    intro y
    obtain ⟨x,h⟩ := roots y
    exact ⟨⟨(x,y),h⟩,rfl⟩
  have h := (proj S).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, ← (toSlice S M slice).finrank_eq,
    finrank_pi] at h
  exact h.symm

theorem from_local {U : Type} [Zero U] (pair : U → U → F)
    (faithful : ∀ u, (∀ v, pair u v = 0) → u = 0)
    (S : Submodule F (Vec ι × Vec τ)) (M : Matrix ι ι F) (unit : Vec ι → U)
    (test : ∀ x, (x,0) ∈ S ↔ M.mulVec x = 0 ∧ unit x = 0)
    (law : ∀ a, M.mulVec a = 0 → ∀ v, pair (unit a) v = 0)
    (roots : ∀ y, ∃ x, (x,y) ∈ S) :
    finrank F S = Fintype.card τ + Block.nullity M := by
  apply remove S M _ roots
  intro x
  rw [test]
  exact and_iff_left_of_imp (automatic pair faithful _ unit law x)

end AllGenusPrimeTwist.Bridge
