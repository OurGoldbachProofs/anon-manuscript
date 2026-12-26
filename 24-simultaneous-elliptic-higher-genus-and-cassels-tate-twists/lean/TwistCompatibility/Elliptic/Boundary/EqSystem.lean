import TwistCompatibility.Elliptic.Boundary.EqBudget

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix Finset
open scoped Classical
open TwistCompatibility.Upstream.Frequency

/-- Coordinates after substitution of the lower pivots. The upper inputs have
matrices G and Nᵀ. Bottom inputs on free and pivot sites have matrices B and P.
The two pivot columns have the common linear part Lx + Su. Constant shifts
on them are absorbed in Fx and Fy. The x-only terms may include all constants. -/
structure System (K : Type) [Field K] (n m g l : ℕ) where
  G : Matrix (Fin n) (Fin n) K
  N : Matrix (Fin m) (Fin n) K
  B : Matrix (Fin m) (Fin n) K
  P : Matrix (Fin l) (Fin n) K
  L : Matrix (Fin l) (Fin n) K
  S : Matrix (Fin l) (Fin m) K
  Y : Matrix (Fin g) (Fin n) K
  independent : LinearIndependent K Y.row
  cx : Col K g
  cy : Col K g
  bx : Col K m
  by' : Col K m
  px : Col K l
  py : Col K l
  α : Col K n
  β : Col K n
  X : Col K n → Col K n
  Y' : Col K n →+ Col K n
  H : Col K n → Col K m
  J : Col K n →+ Col K m
  Fx : Col K n → Col K l
  Fy : Col K n →+ Col K l

namespace System
variable {K : Type} [Field K] {n m g l : ℕ} (A : System K n m g l)

def model : Model K n m where
  G := A.G
  B := A.N
  α := A.α
  β := A.β
  F := A.X
  G₂ := A.Y'
  H := 0
  J := 0

def top (z : Args K n m) := A.model.front z.1 z.2.1 z.2.2.1 z.2.2.2

def bottom (z : Args K n m) : Col K m :=
  let (x,y,u,v) := z
  fun j => u j * ((A.B *ᵥ y) j + A.by' j) + v j * ((A.B *ᵥ x) j + A.bx j) + A.H x j + A.J y j

def pivot (z : Args K n m) : Col K l :=
  let (x,y,u,v) := z
  fun i => (A.L *ᵥ x + A.S *ᵥ u) i * (A.P *ᵥ y) i +
    (A.L *ᵥ y + A.S *ᵥ v) i * (A.P *ᵥ x) i + (A.S *ᵥ u) i * A.py i +
    (A.S *ᵥ v) i * A.px i + A.Fx x i + A.Fy y i

def admissible (x y : Col K n) : Prop :=
  A.Y *ᵥ x = A.cx ∧ A.Y *ᵥ y = A.cy ∧
    (∀ j, (A.B *ᵥ x) j ≠ A.bx j ∨ (A.B *ᵥ y) j ≠ A.by' j) ∧
    (∀ i, (A.P *ᵥ x) i ≠ A.px i ∨ (A.P *ᵥ y) i ≠ A.py i)

def good (z : Args K n m) : Prop :=
  A.admissible z.1 z.2.1 ∧ A.top z = 0 ∧ A.bottom z = 0 ∧ A.pivot z = 0

def fx (w : Col K l) (p : Freq K n m) (x : Col K n) :=
  p.1 ⬝ᵥ A.X x + p.2 ⬝ᵥ A.H x + w ⬝ᵥ A.Fx x

def fy (w : Col K l) (p : Freq K n m) (y : Col K n) :=
  p.1 ⬝ᵥ A.Y' y + p.2 ⬝ᵥ A.J y + w ⬝ᵥ A.Fy y

theorem fy_add (w : Col K l) (p : Freq K n m) (x y : Col K n) :
    A.fy w p (x+y) = A.fy w p x + A.fy w p y := by
  simp only [fy,map_add,dotProduct_add]
  abel

theorem bottom_phase (x y : Col K n) (u v w : Col K m) :
    w ⬝ᵥ A.bottom (x,y,u,v) =
      u ⬝ᵥ (diagonal w * A.B) *ᵥ y + v ⬝ᵥ (diagonal w * A.B) *ᵥ x +
      u ⬝ᵥ diagonal w *ᵥ A.by' + v ⬝ᵥ diagonal w *ᵥ A.bx + w ⬝ᵥ A.H x + w ⬝ᵥ A.J y := by
  simp only [bottom,← mulVec_mulVec,dotProduct,mulVec_diagonal,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem pivot_phase (x y : Col K n) (u v : Col K m) (w : Col K l) :
    let T := diagonal w * A.P
    w ⬝ᵥ A.pivot (x,y,u,v) =
      (A.L *ᵥ x + A.S *ᵥ u) ⬝ᵥ T *ᵥ y + (A.L *ᵥ y + A.S *ᵥ v) ⬝ᵥ T *ᵥ x +
      (A.S *ᵥ u) ⬝ᵥ diagonal w *ᵥ A.py + (A.S *ᵥ v) ⬝ᵥ diagonal w *ᵥ A.px +
      w ⬝ᵥ A.Fx x + w ⬝ᵥ A.Fy y := by
  simp only [pivot,← mulVec_mulVec,dotProduct,mulVec_diagonal,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

variable [Fintype K] [CharP K 2]

def root (t : Col K n) := Classical.choose (roots t)

theorem root_sq (t : Col K n) (i : Fin n) : root t i ^ 2 = t i :=
  Classical.choose_spec (roots t) i

/-- Fix all l pivot frequencies. Remaining pure squares are absorbed through
trace invariance. The two masked coordinates are also the coefficients of
each free lower frequency. -/
def family (w : Col K l) : Family K n m g l where
  G := A.G
  L := A.L
  H := diagonal w * A.P
  N := A.N
  B := A.B
  U := A.Sᵀ * (diagonal w * A.P)
  Y := A.Y
  independent := A.independent
  cx := A.cx
  cy := A.cy
  bx := A.bx
  by' := A.by'
  a := fun t => A.model.rhs A.β (root t) + A.Sᵀ *ᵥ diagonal w *ᵥ A.px
  b := fun t => A.model.rhs A.α (root t) + A.Sᵀ *ᵥ diagonal w *ᵥ A.py

def phaseValue (w : Col K l) (p : Freq K n m) (z : Args K n m) :=
  p.1 ⬝ᵥ A.top z + p.2 ⬝ᵥ A.bottom z + w ⬝ᵥ A.pivot z

set_option maxHeartbeats 900000 in
theorem split_phase (w : Col K l) (p : Freq K n m) (x y : Col K n) (u v : Col K m) :
    let F := A.family w
    A.phaseValue w p (x,y,u,v) =
      y ⬝ᵥ F.M p.1 *ᵥ x + A.fx w p x + A.fy w p y +
      u ⬝ᵥ (F.D p.1 p.2 *ᵥ y + A.Sᵀ *ᵥ diagonal w *ᵥ A.py + diagonal p.2 *ᵥ A.by') +
      v ⬝ᵥ (F.D p.1 p.2 *ᵥ x + A.Sᵀ *ᵥ diagonal w *ᵥ A.px + diagonal p.2 *ᵥ A.bx) +
      (u ⬝ᵥ A.model.rhs A.α (root p.1))^2 + (v ⬝ᵥ A.model.rhs A.β (root p.1))^2 := by
  have h := A.model.phase_eq (p.1,0) x y (root p.1) u v (root_sq p.1)
  simp only [Model.fx,Model.gy,Pencil.M,Pencil.D,model,zero_dotProduct,add_zero,
    show diagonal (0 : Col K m) = 0 by ext; simp [diagonal_apply],Matrix.zero_mul] at h
  simp only [phaseValue,top,model,h,bottom_phase,pivot_phase,family,Family.M,Family.D,
    Tangent.upper,phase,fx,fy,add_mulVec,dotProduct_add,add_dotProduct,
    dotProduct_transpose_mulVec,← mulVec_mulVec]
  simp only [dotProduct_comm (A.L *ᵥ _),dotProduct_comm (A.S *ᵥ _)]
  abel

end System
end TwistCompatibility.Elliptic.Boundary.EqNine
