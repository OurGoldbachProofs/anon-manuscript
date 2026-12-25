import TwistCompatibility.Genus2.Minors.Schur

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix
variable {ι κ R : Type} [CommRing R] {r : κ → ℕ}

/-- Rows of the selected blocks, retaining all rows of each selected block. -/
abbrev Rows (r : κ → ℕ) (I : Finset κ) := {x : (Σ i, Fin (r i)) // x.1 ∈ I}

def stack (P : ∀ i, Matrix (Fin (r i)) ι R) (I : Finset κ) : Matrix (Rows r I) ι R :=
  Matrix.of fun x j => P x.val.1 x.val.2 j

def border (A : Matrix ι ι R) (P : ∀ i, Matrix (Fin (r i)) ι R) (I : Finset κ) :=
  fromBlocks A (stack P I)ᵀ (stack P I) 0

theorem border_symm (A : Matrix ι ι R) (h : Aᵀ = A)
    (P : ∀ i, Matrix (Fin (r i)) ι R) (I : Finset κ) : (border A P I)ᵀ = border A P I := by
  rw [border, fromBlocks_transpose, h, transpose_transpose, transpose_zero]

def extend {a b : Type} (P : Matrix a ι R) : Matrix a (ι ⊕ b) R :=
  Matrix.of fun x => Sum.elim (P x) (fun _ => 0)

variable [DecidableEq κ]

def addRow {i : κ} {I : Finset κ} :
    Rows r I ⊕ Fin (r i) → Rows r (insert i I) :=
  Sum.elim (fun x => ⟨x.val, Finset.mem_insert_of_mem x.property⟩)
    (fun x => ⟨⟨i, x⟩, Finset.mem_insert_self _ _⟩)

theorem addRow_bijective {i : κ} {I : Finset κ} (hi : i ∉ I) :
    Function.Bijective (addRow (r := r) (i := i) (I := I)) := by
  constructor
  · rintro (⟨⟨a,x⟩,ha⟩|x) (⟨⟨b,y⟩,hb⟩|y) he
    · have hh := congrArg Subtype.val he
      exact congrArg Sum.inl (Subtype.ext hh)
    · have h : a = i := congrArg (fun z => z.val.1) he
      exact (hi (h ▸ ha : i ∈ I)).elim
    · have h : i = b := congrArg (fun z => z.val.1) he
      exact (hi (h.symm ▸ hb : i ∈ I)).elim
    · exact congrArg Sum.inr (by simpa [addRow] using he)
  · rintro ⟨⟨a,x⟩,ha⟩
    rcases Finset.mem_insert.mp ha with h | h
    · change a = i at h
      subst a
      exact ⟨Sum.inr x, rfl⟩
    · exact ⟨Sum.inl ⟨⟨a,x⟩,h⟩, rfl⟩

def addBlock {i : κ} {I : Finset κ} (hi : i ∉ I) :
    (ι ⊕ Rows r I) ⊕ Fin (r i) ≃ ι ⊕ Rows r (insert i I) :=
  (Equiv.sumAssoc _ _ _).trans
    (Equiv.sumCongr (Equiv.refl ι) (Equiv.ofBijective addRow (addRow_bijective hi)))

theorem nest (A : Matrix ι ι R) (P : ∀ i, Matrix (Fin (r i)) ι R)
    {I : Finset κ} {i : κ} (hi : i ∉ I) :
    (border A P (insert i I)).submatrix (addBlock hi) (addBlock hi) =
      fromBlocks (border A P I) (extend (P i))ᵀ (extend (P i)) 0 := by
  ext ((a|b)|c) ((d|e)|f) <;> rfl

omit [DecidableEq κ] in
theorem border_add (A : Matrix ι ι R) (P : ∀ i, Matrix (Fin (r i)) ι R)
    (I : Finset κ) (i : κ) (t : R) :
    border (A + t • pull (P i)) P I =
      border A P I + t • pull (extend (P i)) := by
  ext (a|b) (c|d) <;>
    simp [border, pull, extend, Matrix.mul_apply, Function.swap]

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem det_empty (A : Matrix ι ι R) (P : ∀ i, Matrix (Fin (r i)) ι R) :
    (border A P ∅).det = A.det := by
  let : IsEmpty (Rows r ∅) := ⟨fun x => Finset.notMem_empty _ x.property⟩
  have hp : stack P ∅ = 0 := by ext x; exact isEmptyElim x
  rw [border, hp, det_fromBlocks_zero₂₁, det_isEmpty (n := Rows r ∅), mul_one]

variable [IsDomain R] [CharP R 2]

theorem step (hr : ∀ i, r i = 1 ∨ r i = 2) (A : Matrix ι ι R)
    (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι R) {I : Finset κ} {i : κ} (hi : i ∉ I)
    (t : R) :
    (border (A + t • pull (P i)) P I).det =
      (border A P I).det + t ^ r i * (border A P (insert i I)).det := by
  rw [border_add, oneBlock (hr i) _ (border_symm A ha P I), ← nest A P hi,
    det_submatrix_equiv_self]

/-- Full determinant expansion, including repeated rows, rank drops, and the empty minor. -/
theorem expansion (hr : ∀ i, r i = 1 ∨ r i = 2) (A : Matrix ι ι R)
    (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι R) (t : κ → R) (S : Finset κ) :
    (A + ∑ i ∈ S, t i • pull (P i)).det =
      ∑ I ∈ S.powerset, (∏ i ∈ I, t i ^ r i) * (border A P I).det := by
  induction S using Finset.induction_on generalizing A with
  | empty => simp [det_empty]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, ← add_assoc, ih _ (by rw [transpose_add, ha, transpose_smul,
      pull_symm]), Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I hI => ?_
    have h : i ∉ I := fun h => hi (Finset.mem_powerset.mp hI h)
    rw [step hr A ha P h, Finset.prod_insert h]
    ring

end TwistCompatibility.Genus2.Minors
