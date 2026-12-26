import AlgebraicLifting.Macaulay.Complex
import AlgebraicLifting.Macaulay.Cross

/-! Pair each unmarked set with the set obtained by adjoining the leading divisor. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R] {o : Order n} {b : Bool}

abbrev Free (d : Fin n → ℕ) (o : Order n) (b : Bool) :=
  {p : Flag d b // first o p.val.1 ∉ p.val.2}

abbrev row (p : Free d o b) := p.val.val.1
abbrev marks (p : Free d o b) := p.val.val.2

theorem free_ext {p q : Free d o b} (h : row p = row q) (e : marks p = marks q) : p = q :=
  Subtype.ext (Subtype.ext (Prod.ext h e))

def insertFirst (p : Free d o b) : Flag d (!b) :=
  ⟨(row p,insert (first o (row p)) (marks p)),by
    refine ⟨insert_subset (first_mem _ _) p.val.property.1,?_⟩
    dsimp only
    rw [card_insert_of_notMem p.property]
    have h := p.val.property.2
    cases b <;> simp at h ⊢ <;> omega⟩

def joinFlags (d : Fin n → ℕ) (o : Order n) (b c : Bool) (h : (!c) = b) :
    Free d o b ⊕ Free d o c ≃ Flag d b := by
  subst b
  refine Equiv.ofBijective (Sum.elim Subtype.val insertFirst) ⟨?_,?_⟩
  · rintro (p|p) (q|q) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · have hp := p.property
      rw [show p.val = insertFirst q from he] at hp
      simp [insertFirst] at hp
    · have hq := q.property
      rw [show q.val = insertFirst p from he.symm] at hq
      simp [insertFirst] at hq
    apply congrArg Sum.inr
    have hh := congrArg (fun x : Flag d (!c) => x.val.1) he
    apply free_ext hh
    have he' := congrArg (fun x : Flag d (!c) => x.val.2.erase (first o x.val.1)) he
    simpa only [Sum.elim_inr,insertFirst,erase_insert p.property,erase_insert q.property] using he'
  intro p
  by_cases hp : first o p.val.1 ∈ p.val.2
  · let q : Free d o c :=
      ⟨⟨(p.val.1,p.val.2.erase (first o p.val.1)),by
        refine ⟨(erase_subset _ _).trans p.property.1,?_⟩
        dsimp only
        have hh := p.property.2
        have he := card_erase_add_one hp
        cases c <;> simp at hh ⊢ <;> omega⟩,notMem_erase _ _⟩
    exact ⟨.inr q,Subtype.ext (Prod.ext rfl (insert_erase hp))⟩
  exact ⟨.inl ⟨p,hp⟩,rfl⟩

def changeOrder (o' : Order n) (p : Free d o b) : Free d o' b :=
  let i := first o (row p)
  let j := first o' (row p)
  let e := Equiv.swap i j
  ⟨⟨(row p, (marks p).image e), by
    refine ⟨?_,?_⟩
    · intro k hk
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
      by_cases hj : u = j
      · rw [hj,Equiv.swap_apply_right]
        exact first_mem _ _
      have hi : u ≠ i := by rintro rfl; exact p.property hu
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
      exact p.val.property.1 hu
    · dsimp only
      rw [card_image_of_injective _ e.injective]
      exact p.val.property.2⟩, by
        intro h
        obtain ⟨u,hu,he⟩ := mem_image.mp h
        have hu' : u = i := e.injective (he.trans (Equiv.swap_apply_left i j).symm)
        rw [hu'] at hu
        exact p.property hu⟩

theorem change_back (o' : Order n) (p : Free d o b) : changeOrder o (changeOrder o' p) = p := by
  refine free_ext rfl ?_
  dsimp only [marks,row,changeOrder]
  rw [Equiv.swap_comm (first o' _),Finset.image_image]
  rw [show _ ∘ _ = id from funext (fun i => Equiv.swap_apply_self _ _ i),image_id]

def orderEquiv (d : Fin n → ℕ) (o o' : Order n) (b : Bool) : Free d o b ≃ Free d o' b where
  toFun := changeOrder o'
  invFun := changeOrder o
  left_inv := change_back _
  right_inv := change_back _

def evenFrame (d : Fin n → ℕ) (o : Order n) :=
  joinFlags d o false true rfl
def oddFrame (d : Fin n → ℕ) (o : Order n) :=
  (Equiv.sumComm _ _).trans (joinFlags d o true false rfl)

def pivotMinor (d : Fin n → ℕ) (o : Order n) (b : Bool) (f : Fin n → Form n R) :=
  (differential d b (!b) f).submatrix (fun p : Free d o b => p.val)
    (fun q : Free d o b => insertFirst q)

end AlgebraicLifting.Macaulay
