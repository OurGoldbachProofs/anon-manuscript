import SelmerDescent.Weil
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Elimination
open Module LinearMap
noncomputable section

def units (t : F) (x : Vec 2) : Vec 2 := ![(1+t)*x 0+x 1,x 0+t*x 1]

theorem unit_injective (t : F) (x y : Vec 2) : units t x = units t y → x = y := by
  revert t x y
  decide

variable {k : ℕ} {V : Type} [AddCommGroup V] [Module F V]
  (free : V →ₗ[F] Vec 3) (val : Fin k → V →ₗ[F] Vec 2)
  (t : Fin k → F) (old : Fin k → V → Vec 2)

/-- The old unit at index i only sees the archimedean and dyadic free
coordinates and valuations of strictly earlier primes. -/
def Earlier : Prop :=
  ∀ i x y, free x = free y → (∀ j < i, val j x = val j y) → old i x = old i y

def Equations : Prop := ∀ i x, units (t i) (val i x) = old i x

theorem unique (dep : Earlier free val old) (eq : Equations val t old)
    {x y : V} (h : free x = free y) : ∀ i, val i x = val i y := by
  intro i
  induction i using Fin.strong_induction_on with
  | h i ih =>
    apply unit_injective (t i)
    rw [eq,eq]
    exact dep i x y h ih

theorem avoid [FiniteDimensional F V] (dep : Earlier free val old) (eq : Equations val t old)
    (coords : ∀ x y, free x = free y → (∀ i, val i x = val i y) → x = y) :
    finrank F V ≤ 3 ∧ finrank F V ≠ 4 ∧ finrank F V ≠ 6 := by
  have inj : Function.Injective free := fun x y h => coords x y h (unique free val t old dep eq h)
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_fin] at h
  omega

end
end SelmerDescent.Elimination
