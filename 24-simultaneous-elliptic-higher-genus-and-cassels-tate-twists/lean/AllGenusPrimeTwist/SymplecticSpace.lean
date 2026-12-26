import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Hilbert symbols in the ordered bases (-1,5,2) and (nonsquare,uniformizer).
The global matrix of local symbols is allowed to have any finite size. -/
namespace AllGenusPrimeTwist.Symplectic
open Finset
variable {K : Type} [Field K] {ι P S : Type}

abbrev PlaneSum (ι K : Type) := (ι → K) × (ι → K)

def form [Fintype ι] (a b : PlaneSum ι K) : K :=
  ∑ i, (a.1 i * b.2 i + a.2 i * b.1 i)

def perpendicular [Fintype ι] (L : Set (PlaneSum ι K)) : Set (PlaneSum ι K) :=
  {a | ∀ b ∈ L, form a b = 0}

def Lagrangian [Fintype ι] (L : Submodule K (PlaneSum ι K)) : Prop :=
  (L : Set (PlaneSum ι K)) = perpendicular L

def dyadic [Fintype ι] (x y : Fin 3 → PlaneSum ι K) : K :=
  form (x 0) (y 0) + form (x 1) (y 2) + form (x 2) (y 1)

def odd [Fintype ι] (e : K) (x y : Fin 2 → PlaneSum ι K) : K :=
  form (x 0) (y 1) + form (x 1) (y 0) + e * form (x 1) (y 1)

variable [Fintype ι]

theorem alternating [CharP K 2] (x : PlaneSum ι K) : form x x = 0 := by
  apply sum_eq_zero
  intro i _
  rw [mul_comm, CharTwo.add_self_eq_zero]

theorem nondegenerate (x : PlaneSum ι K) (hx : ∀ y, form x y = 0) : x = 0 := by
  classical
  apply Prod.ext
  · ext i
    simpa [form, Pi.single_apply] using hx (0, Pi.single i 1)
  · ext i
    simpa [form, Pi.single_apply] using hx (Pi.single i 1, 0)

theorem horizontal :
    {a : PlaneSum ι K | a.2 = 0} = perpendicular {a : PlaneSum ι K | a.2 = 0} := by
  classical
  ext a
  constructor
  · intro h b hb
    change a.2 = 0 at h
    change b.2 = 0 at hb
    simp [form, h, hb]
  · intro h
    change a.2 = 0
    ext i
    simpa [form, Pi.single_apply] using h (Pi.single i 1, 0) rfl

variable [Fintype S] [Fintype P]

def atPlace (H : P → S → S → K) (x y : S → PlaneSum ι K) (p : P) : K :=
  ∑ i, ∑ j, H p i j * form (x i) (y j)

theorem reciprocity (H : P → S → S → K) (h : ∀ i j, ∑ p, H p i j = 0)
    (x y : S → PlaneSum ι K) : ∑ p, atPlace H x y p = 0 := by
  unfold atPlace
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← sum_mul, h, zero_mul]

theorem remaining_place (H : P → S → S → K) (h : ∀ i j, ∑ p, H p i j = 0)
    (x y : S → PlaneSum ι K) (q : P) (ht : ∀ p, p ≠ q → atPlace H x y p = 0) :
    atPlace H x y q = 0 := by
  have w := reciprocity H h x y
  rw [sum_eq_single q (fun p _ hp => ht p hp) (by simp)] at w
  exact w

end AllGenusPrimeTwist.Symplectic
