import AllGenusPrimeTwist.SymplecticSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Recognition of the dyadic image in the three square-class layers.
Generators come from the finite local calculation. -/
namespace AllGenusPrimeTwist.Dyadic
open Matrix Module
abbrev F := ZMod 2
variable {g : ℕ}
abbrev V (g : ℕ) := Fin (2*g) → F
abbrev Triple (g : ℕ) := Fin 3 → V g
abbrev Mat (g : ℕ) := Matrix (Fin (2*g)) (Fin (2*g)) F

def form (J : Mat g) (x y : Triple g) : F :=
  dotProduct (x 0) (J *ᵥ y 0) + dotProduct (x 1) (J *ᵥ y 2) + dotProduct (x 2) (J *ᵥ y 1)

def simultaneous (P : Mat g) : Triple g →ₗ[F] Triple g :=
  LinearMap.pi (fun j => P.mulVecLin.comp (LinearMap.proj j))

theorem isometry (J P : Mat g) (hp : Pᵀ * J * P = J) (x y : Triple g) :
    form J (simultaneous P x) (simultaneous P y) = form J x y := by
  have aux (u v : V g) :
      dotProduct (P *ᵥ u) (J *ᵥ (P *ᵥ v)) = dotProduct u (J *ᵥ v) := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec P, mulVec_mulVec, mulVec_mulVec,
      hp]
  simp only [form,simultaneous,LinearMap.pi_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,mulVecLin_apply,aux]

theorem inj (J P : Mat g) (hj : J.det ≠ 0) (hp : Pᵀ * J * P = J) :
    Function.Injective (simultaneous P) := by
  have hn : P.det ≠ 0 := by
    intro he
    apply hj
    calc
      _ = (Pᵀ * J * P).det := congrArg det hp.symm
      _ = 0 := by rw [det_mul,he,mul_zero]
  intro x y h
  funext i
  exact mulVec_injective_of_det_ne_zero hn (congrFun h i)

set_option maxHeartbeats 900000 in
theorem recognition (J P : Mat g) (hj : J.det ≠ 0) (hp : Pᵀ * J * P = J)
    (L : Submodule F (Triple g)) (b : Fin (3*g) → Triple g)
    (orth : ∀ x, x ∈ L ↔ ∀ j, form J x (b j) = 0)
    (W : Set (Triple g)) (hd : finrank F L = finrank F (Submodule.span F W)) :
    Submodule.map (simultaneous P) (Submodule.span F W) = L ↔
    ∀ x ∈ W, ∀ j, form J (simultaneous P x) (b j) = 0 := by
  constructor
  · intro h x hx
    apply (orth _).mp
    rw [← h]
    exact ⟨x, Submodule.subset_span hx,rfl⟩
  intro h
  have incl : Submodule.map (simultaneous P) (Submodule.span F W) ≤ L := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    exact (orth _).mpr (h x hx)
  apply Submodule.eq_of_le_of_finrank_le incl
  rw [hd]
  exact (Submodule.equivMapOfInjective (simultaneous P) (inj J P hj hp) (Submodule.span F W)).finrank_eq.le

end AllGenusPrimeTwist.Dyadic
