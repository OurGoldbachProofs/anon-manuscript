import ClassGroupRedeiLifting.Transition
import ClassGroupRedeiLifting.Artin
import ClassGroupRedeiLifting.Milnor
import ClassGroupRedeiLifting.Laurent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting

namespace Joint
open Matrix Artin Polynomial
variable {r h : ℕ} {G I : Type} [Group G] [LinearOrder I]

abbrev Edges (n : ℕ) := {e : Fin n × Fin n // e.1 ≤ e.2}

def orderPair (i j : Fin r) : Edges r := ⟨(min i j,max i j), min_le_max⟩

def fill (y : Edges r → F) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun i j => y (orderPair i j)

theorem fill_symmetric (y : Edges r → F) : (fill y).IsSymm := by
  apply Matrix.ext
  intro i j
  change y (orderPair j i) = y (orderPair i j)
  apply congrArg y
  apply Subtype.ext
  simp [orderPair,min_comm,max_comm]

theorem unfill (A : Matrix (Fin r) (Fin r) F) (s : A.IsSymm) :
    fill (fun e => A e.val.1 e.val.2) = A := by
  ext i j
  change A (min i j) (max i j) = A i j
  rcases le_total i j with e|e
  · rw [min_eq_left e,max_eq_right e]
  rw [min_eq_right e,max_eq_left e]
  exact s.apply i j

/-- A quadratic projection, the upper triangle of the central coordinates
and a rank factorization of the alternating discrepancy. -/
structure Chart (G I : Type) [Group G] [LinearOrder I] (r h : ℕ) where
  π : G → I → F
  γ : G → Edges r → F
  idx : Fin r ↪o I
  law : Milnor.Coordinates π γ (fun e => idx e.val.1) (fun e => idx e.val.2)
  B : Matrix (Fin r) (Fin r) F
  U : Matrix (Fin r) (Fin h) F
  V : Matrix (Fin h) (Fin r) F
  split : defect B = defect (U*V)
  width : (defect B).rank = 2*h

def matrix (C : Chart G I r h) (g : G) := C.B + fill (C.γ g)

theorem identical (C : Chart G I r h) (g : G) :
    defect (matrix C g) = defect C.B := by
  rw [defect,matrix,transpose_add,(fill_symmetric (C.γ g)).eq,add_add_add_comm]
  have e : fill (C.γ g) + fill (C.γ g) = 0 := by ext; exact CharTwo.add_self_eq_zero _
  rw [e,add_zero]; rfl

theorem complete (C : Chart G I r h) (x : I → F) (A : Matrix (Fin r) (Fin r) F)
    (d : defect A = defect C.B) : ∃ g, C.π g = x ∧ matrix C g = A := by
  have sym : (A - C.B).IsSymm := by
    rw [IsSymm,transpose_sub]
    unfold defect at d
    have eq : Aᵀ - C.Bᵀ = C.B - A := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm Aᵀ]
      exact d
    rw [eq]
    ext i j
    exact (show ∀ a b : F, a-b = b-a by decide) _ _
  let y : Edges r → F := fun e => (A - C.B) e.val.1 e.val.2
  have uniq : ∀ i j : Edges r, C.idx i.val.1 = C.idx j.val.1 →
      C.idx i.val.2 = C.idx j.val.2 → i = j := by
    intro i j a b
    exact Subtype.ext (Prod.ext (C.idx.injective a) (C.idx.injective b))
  obtain ⟨g,p,c⟩ := Milnor.prescribe C.law (fun e => C.idx.monotone e.property) uniq x y
  have f : fill y = A - C.B := unfill _ sym
  exact ⟨g,p,by rw [matrix,c,f,add_sub_cancel]⟩

theorem second_layer (C : Chart G I r h) (x : I → F) (s : ℕ) :
    (∃ g, C.π g = x ∧ (matrix C g).rank + s = r) ↔ s+h ≤ r := by
  constructor
  · rintro ⟨g,_,e⟩
    have b := wall (matrix C g)
    rw [identical,C.width] at b
    omega
  intro b
  have u : (defect (C.U*C.V)).rank = 2*h := by rw [← C.split,C.width]
  obtain ⟨A,d,ra⟩ := (range_of_defect C.U C.V u (r-s)).mpr
    ⟨by omega,by simp⟩
  obtain ⟨g,p,m⟩ := complete C x A (d.trans C.split.symm)
  exact ⟨g,p,by rw [m,ra];omega⟩

/-- The first pencil may move the chosen basis for the second pairing.
Only the discrepancy width must remain bounded on the surviving charts. -/
theorem coupled_laurent {J α : Type} [Fintype J] [DecidableEq J]
    (A : Matrix J J F[X]) (u v : α → J → F[X]) (S : Finset α) (z : α → F) (n s : ℕ)
    (nz : Laurent.read (Laurent.family A u v S z).det n ≠ 0)
    (charts : ∀ w : α → F, (∀ i, w i = 0 ∨ w i = 1) →
      Laurent.read (Laurent.family A u v S w).det n ≠ 0 → Chart G I r h)
    (x : (α → F) → I → F) (room : s+h ≤ r) :
    ∃ (w : α → F) (b : ∀ i, w i = 0 ∨ w i = 1)
      (a : Laurent.read (Laurent.family A u v S w).det n ≠ 0) (g : G),
      (charts w b a).π g = x w ∧ (matrix (charts w b a) g).rank + s = r := by
  obtain ⟨w,b,a⟩ := Laurent.binary A u v S z n nz
  exact ⟨w,b,a,(second_layer (charts w b a) (x w) s).mpr room⟩

theorem simultaneous {J : Type} [Fintype J] [DecidableEq J]
    (A : Matrix J J F) (f : J → F → F)
    (charts : ∀ z, Transition.result A f z = r → Chart G I r h)
    (x : (J → F) → I → F) (s : ℕ) :
    (∃ (z : J → F) (a : Transition.result A f z = r) (g : G),
      (charts z a).π g = x z ∧ (matrix (charts z a) g).rank + s = r) ↔
      (∃ w, (Borders.star A f w).rank + r ≤ Fintype.card J) ∧ s+h ≤ r := by
  rw [← Transition.controlled]
  constructor
  · rintro ⟨z,a,g,p,e⟩
    exact ⟨⟨z,a⟩,(second_layer (charts z a) (x z) s).mp ⟨g,p,e⟩⟩
  rintro ⟨⟨z,a⟩,b⟩
  exact ⟨z,a,(second_layer (charts z a) (x z) s).mpr b⟩

end Joint

end ClassGroupRedeiLifting
