import AlgebraicLifting.EffectiveNS.BiResultant

/-! The two coefficient rectangles of the affine Dixon quotient.
Order the columns so that the four-corner test is diagonal. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant.Dixon

open EffectiveNS.Biprojective Finset
variable {a b : ℕ} {R S : Type} [CommRing R] [CommRing S]

abbrev degs (a b : ℕ) : Degrees := fun _ => ![a,b]
abbrev Box (a b : ℕ) := Fin (a+1) × Fin (b+1)
abbrev Side (a b : ℕ) := Fin a × Fin b × Bool

theorem size (a b : ℕ) : Fintype.card (Side a b) = 2*a*b := by
  simp [Side]
  ring

def row (v : Side a b) : Fin a × Fin (2*b) :=
  (v.1,⟨(if v.2.2 then b else 2*b) - 1 - v.2.1.val,by split <;> omega⟩)

def col (v : Side a b) : Fin (2*a) × Fin b :=
  (⟨(if v.2.2 then 2*a else a) - 1 - v.1.val,by split <;> omega⟩,v.2.1)

theorem row_bijective (a b : ℕ) : Function.Bijective (row (a := a) (b := b)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; ring⟩
  rintro ⟨p,q,v⟩ ⟨s,t,w⟩ h
  cases v <;> cases w <;> simp [row,Fin.ext_iff] at h ⊢ <;> omega

theorem col_bijective (a b : ℕ) : Function.Bijective (col (a := a) (b := b)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; ring⟩
  rintro ⟨p,q,v⟩ ⟨s,t,w⟩ h
  cases v <;> cases w <;> simp [col,Fin.ext_iff] at h ⊢ <;> omega

def bit (p i : ℕ) : ℤ := if p < i then 1 else 0

/-- The signed incidence of the three monomials across the two cuts. -/
def flag (p q : ℕ) (u v w : Box a b) : ℤ :=
  bit p v.1 * bit q w.2 - bit p w.1 * bit q v.2 -
  bit p u.1 * bit q w.2 + bit p u.1 * bit q v.2 +
  bit p w.1 * bit q u.2 - bit p v.1 * bit q u.2

def sx (p : ℕ) (u v w : Box a b) := (u.1.val + v.1.val + w.1.val) - 1 - p
def sy (q : ℕ) (u v w : Box a b) := (u.2.val + v.2.val + w.2.val) - 1 - q

theorem flag_bounds (p : Fin a) (q : Fin b) (u v w : Box a b)
    (h : flag p q u v w ≠ 0) : sx p u v w < 2*a ∧ sy q u v w < 2*b := by
  constructor
  · by_contra! hg
    unfold sx at hg
    have hu : bit p u.1 = 1 := ite_eq_left (by omega)
    have hv : bit p v.1 = 1 := ite_eq_left (by omega)
    have hw : bit p w.1 = 1 := ite_eq_left (by omega)
    apply h
    rw [flag,hu,hv,hw]
    ring
  by_contra! hg
  unfold sy at hg
  have hu : bit q u.2 = 1 := ite_eq_left (by omega)
  have hv : bit q v.2 = 1 := ite_eq_left (by omega)
  have hw : bit q w.2 = 1 := ite_eq_left (by omega)
  apply h
  rw [flag,hu,hv,hw]
  ring

def entry (u v w : Box a b) (i j : Side a b) : ℤ :=
  let p := (row i).1.val
  let q := (col j).2.val
  if (row i).2.val = sy q u v w ∧ (col j).1.val = sx p u v w then flag p q u v w else 0

def matrix (c : Index (degs a b) → R) : Matrix (Side a b) (Side a b) R :=
  Matrix.of fun i j => ∑ u : Box a b, ∑ v : Box a b, ∑ w : Box a b,
    c ⟨0,u⟩ * c ⟨1,v⟩ * c ⟨2,w⟩ * (entry u v w i j : R)

theorem map_matrix (φ : R →+* S) (c : Index (degs a b) → R) :
    (matrix c).map φ = matrix (φ ∘ c) := by
  ext i j
  simp [matrix]

end AlgebraicLifting.MultiResultant.Dixon
