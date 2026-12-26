import TwistCompatibility.Upstream.FourierProof
import TwistCompatibility.Elliptic.Boundary.EqOutputs

noncomputable section
namespace TwistCompatibility.Elliptic.Boundary.EqNine
open Matrix
open TwistCompatibility.Upstream.Graph
open TwistCompatibility.Upstream.Frequency

variable {K : Type} [Field K] {a b n m g l k : ℕ}

/-- A simultaneous fiber of the local quadrics. Upper and lower row orders
are arbitrary. The shifts tx, ty, bx, by' encode all prescribed affine inputs.
Rows U and W record the two outputs (or any number of scalar outputs). -/
structure Problem (K : Type) [Field K] (a b n k : ℕ) where
  D : Data K k
  upper : Fin n → Fin k
  lower : Fin b → Fin k
  upper_one : ∀ i, D.e (upper i) = 1
  lower_zero : ∀ j, D.e (lower j) = 0
  lower_diag : ∀ j, D.s (lower j) = 0
  G : Matrix (Fin n) (Fin n) K
  B : Matrix (Fin b) (Fin n) K
  tx : Col K n
  ty : Col K n
  bx : Col K b
  by' : Col K b
  U : Matrix (Fin a) (Fin n) K
  W : Matrix (Fin a) (Fin b) K
  cx : Col K a
  cy : Col K a

def localForm (D : Data K k) (i : Fin k) (x y z w : K) :=
  quadric (D.s i) (D.e i) (D.C i ![x,y]) (D.C i ![z,w])

namespace Problem

variable (A : Problem K a b n k)

def input (x : Col K n) (u : Col K b) (t : Col K n) :=
  A.G *ᵥ x + A.Bᵀ *ᵥ u + t

def bottom (z : Args K n b) (j : Fin b) : Prop :=
  let (x,y,u,v) := z
  let p := (A.B *ᵥ x) j + A.bx j
  let q := (A.B *ᵥ y) j + A.by' j
  (p ≠ 0 ∨ q ≠ 0) ∧ localForm A.D (A.lower j) (u j) (v j) p q = 0

def solutions (z : Args K n b) : Prop :=
  let (x,y,u,v) := z
  A.U *ᵥ x + A.W *ᵥ u = A.cx ∧ A.U *ᵥ y + A.W *ᵥ v = A.cy ∧
    (∀ i, localForm A.D (A.upper i) (x i) (y i) (A.input x u A.tx i) (A.input y v A.ty i) = 0) ∧
    ∀ j, A.bottom z j

def outputRank := (fromCols A.U A.W).rank

variable (C : Coordinates K n b m g l) (f h : Col K l)

def Bp := A.B.submatrix (C.e ∘ Sum.inl) id
def Bf := A.B.submatrix (C.e ∘ Sum.inr) id

def G' := A.G + (A.Bp C)ᵀ * C.L
def N := A.Bf C + C.Sᵀ * A.Bp C
def shift (t : Col K n) := (A.Bp C)ᵀ *ᵥ f + t

theorem replace_input (x : Col K n) (u : Col K b) (t : Col K n)
    (hu : C.piv u = C.L *ᵥ x + C.S *ᵥ C.free u + f) :
    A.input x u t = A.G' C *ᵥ x + (A.N C)ᵀ *ᵥ C.free u + A.shift C f t := by
  have e : A.Bᵀ *ᵥ u = (A.Bp C)ᵀ *ᵥ C.piv u + (A.Bf C)ᵀ *ᵥ C.free u :=
    split_vector A.Bᵀ C.e u
  simp only [input,e,hu,G',N,shift,add_mulVec,transpose_add,transpose_mul,transpose_transpose,
    mulVec_add,← mulVec_mulVec]
  abel

def lowerX (x : Col K n) (j : Fin b) :=
  (coef A.D (A.lower j) 0 * ((A.B *ᵥ x) j + A.bx j))^2 +
    (coef A.D (A.lower j) 1 * A.by' j)^2

def lowerY (y : Col K n) (j : Fin b) := (coef A.D (A.lower j) 1 * (A.B *ᵥ y) j)^2

def topX (x : Col K n) (i : Fin n) :=
  let j := A.upper i
  let dx := A.shift C f A.tx i
  let dy := A.shift C h A.ty i
  x i * dy + sqpart A.D j 0 (x i) ((A.G' C *ᵥ x) i) +
    (coef A.D j 0 * dx)^2 + (coef A.D j 1 * dy)^2

def topY (y : Col K n) (i : Fin n) :=
  y i * A.shift C f A.tx i + sqpart A.D (A.upper i) 1 (y i) ((A.G' C *ᵥ y) i)

def pivX (x : Col K n) (i : Fin l) :=
  let j := C.e (.inl i)
  A.lowerX x j + ((C.L *ᵥ x) i + f i) * A.by' j + h i * ((A.B *ᵥ x) j + A.bx j)

def pivY (y : Col K n) (i : Fin l) :=
  let j := C.e (.inl i)
  A.lowerY y j + f i * (A.B *ᵥ y) j + (C.L *ᵥ y) i * A.bx j

variable [CharP K 2]

def system (d e : Col K g) : System K n m g l where
  G := A.G' C
  N := A.N C
  B := A.Bf C
  P := A.Bp C
  L := C.L
  S := C.S
  Y := C.Y
  independent := C.independent
  cx := d
  cy := e
  bx := C.free A.bx
  by' := C.free A.by'
  px := C.piv A.bx
  py := C.piv A.by'
  α := fun i => coef A.D (A.upper i) 0
  β := fun i => coef A.D (A.upper i) 1
  X := A.topX C f h
  Y' :=
    { toFun := A.topY C f
      map_zero' := by ext; simp [topY,sqpart]
      map_add' := by intros; ext; simp [topY,mulVec_add,sqadd,add_mul]; ring }
  H := fun x => C.free (A.lowerX x)
  J :=
    { toFun := fun y => C.free (A.lowerY y)
      map_zero' := by ext; simp [Coordinates.free,lowerY]
      map_add' := by intros; ext; simp [Coordinates.free,lowerY,mulVec_add,mul_add,add_pow_char] }
  Fx := A.pivX C f h
  Fy :=
    { toFun := A.pivY C f
      map_zero' := by ext; simp [pivY,lowerY]
      map_add' := by intros; ext; simp [pivY,lowerY,mulVec_add,mul_add,add_mul,add_pow_char]; ring }

theorem lower_equation (j : Fin b) (x y : Col K n) (u v : Col K b) :
    A.bottom (x,y,u,v) j ↔
      ((A.B *ᵥ x) j ≠ A.bx j ∨ (A.B *ᵥ y) j ≠ A.by' j) ∧
      u j * ((A.B *ᵥ y) j + A.by' j) + v j * ((A.B *ᵥ x) j + A.bx j) +
        A.lowerX x j + A.lowerY y j = 0 := by
  let p := (A.B *ᵥ x) j + A.bx j
  let q := (A.B *ᵥ y) j + A.by' j
  have h : localForm A.D (A.lower j) (u j) (v j) p q =
      u j * q + v j * p + A.lowerX x j + A.lowerY y j := by
    rw [localForm,quad A.D _ _ _ (u j) (v j) p q 0 0 rfl rfl
      (add_zero _).symm (add_zero _).symm]
    simp [A.lower_zero,A.lower_diag,sqpart,lowerX,lowerY,p,q,mul_add,add_pow_char]
    ring
  change (p ≠ 0 ∨ q ≠ 0) ∧ _ ↔ _
  rw [h]
  simp only [p,q,ne_eq,add_eq_zero_iff_eq_neg,CharTwo.neg_eq]

end Problem
end TwistCompatibility.Elliptic.Boundary.EqNine
