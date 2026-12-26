import AlgebraicLifting.Macaulay.Layers

/-! The critical slice and the Macaulay partition for any ordering of the powers. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R]

def critical (d : Fin n → ℕ) : ℕ := (∑ i, (d i - 1)) + 1
abbrev Rows (d : Fin n → ℕ) := Layer n (critical d) 0
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

def hits (s : Rows d) := univ.filter fun i => d i ≤ s.val i

theorem hit {s : Rows d} {i : Fin n} : i ∈ hits s ↔ d i ≤ s.val i := by simp [hits]

theorem covered (s : Rows d) : (hits s).Nonempty := by
  by_contra he
  have hl : ∑ i, s.val i ≤ ∑ i, (d i - 1) := by
    apply sum_le_sum
    intro i _
    have h : ¬ d i ≤ s.val i := fun h => he ⟨i,hit.mpr h⟩
    omega
  have h : s.val.degree + 0 = critical d := layer_degree s
  rw [Finsupp.degree_eq_sum] at h
  change (∑ i, s.val i) + 0 = (∑ i, (d i - 1)) + 1 at h
  omega

def first (o : Order n) (s : Rows d) : Fin n :=
  o.symm (((hits s).image o).min' ((covered s).image _))

theorem first_mem (o : Order n) (s : Rows d) : first o s ∈ hits s := by
  obtain ⟨i,hi,he⟩ := mem_image.mp (min'_mem _ ((covered s).image o))
  unfold first
  rwa [← he,Equiv.symm_apply_apply]

theorem first_le (o : Order n) {s : Rows d} {i : Fin n} (h : i ∈ hits s) :
    o (first o s) ≤ o i := by
  rw [first,Equiv.apply_symm_apply]
  exact min'_le _ _ (mem_image_of_mem _ h)

def lastHit (o : Order n) (s : Rows d) : Fin n :=
  o.symm (((hits s).image o).max' ((covered s).image _))

theorem last_mem (o : Order n) (s : Rows d) : lastHit o s ∈ hits s := by
  obtain ⟨i,hi,he⟩ := mem_image.mp (max'_mem _ ((covered s).image o))
  unfold lastHit
  rwa [← he,Equiv.symm_apply_apply]

theorem le_last (o : Order n) {s : Rows d} {i : Fin n} (h : i ∈ hits s) :
    o i ≤ o (lastHit o s) := by
  rw [lastHit,Equiv.apply_symm_apply]
  exact le_max' _ _ (mem_image_of_mem _ h)

def block (d : Fin n → ℕ) (o : Order n) (i : Fin n) :=
  univ.filter fun s : Rows d => first o s = i

theorem partition (o : Order n) (s : Rows d) : ∃! i, s ∈ block d o i := by
  simp [block]

def nonreduced (s : Rows d) : Prop := 1 < (hits s).card

instance (s : Rows d) : Decidable (nonreduced s) := Nat.decLt _ _

theorem nonreduced_iff (s : Rows d) :
    nonreduced s ↔ ∃ i j : Fin n, i ≠ j ∧ d i ≤ s.val i ∧ d j ≤ s.val j := by
  simp only [nonreduced, Finset.one_lt_card,hit]
  grind

theorem first_ne_last (o : Order n) (s : Rows d) :
    first o s ≠ lastHit o s ↔ nonreduced s := by
  rw [nonreduced_iff]
  refine ⟨fun h => ⟨_,_,h,hit.mp (first_mem o s),hit.mp (last_mem o s)⟩,?_⟩
  rintro ⟨i,j,hn,hi,hj⟩ he
  apply hn
  apply o.injective
  exact le_antisymm ((le_last o (hit.mpr hi)).trans (he ▸ first_le o (hit.mpr hj)))
    ((le_last o (hit.mpr hj)).trans (he ▸ first_le o (hit.mpr hi)))

def entry (f : Fin n → Form n R) (i : Fin n) (s t : Rows d) : R :=
  (f i * monomial (t.val - Finsupp.single i (d i)) 1).coeff s.val

theorem preserves {f : Fin n → Form n R} {s t : Rows d} {i j : Fin n}
    (h : entry f i s t ≠ 0) (hj : j ∈ hits t) (hne : j ≠ i) : j ∈ hits s := by
  rw [entry,coeff_mul_monomial'] at h
  split_ifs at h with he
  · have hh := he j
    simp [Finsupp.single_eq_of_ne hne] at hh
    exact hit.mpr ((hit.mp hj).trans hh)
  contradiction

def matrixFor (d : Fin n → ℕ) (o : Order n) (f : Fin n → Form n R) : Matrix (Rows d) (Rows d) R :=
  Matrix.of fun s t => entry f (first o t) s t

def minorFor (d : Fin n → ℕ) (o : Order n) (f : Fin n → Form n R) :=
  (matrixFor d o f).submatrix (fun s : {s // nonreduced s} => s.val)
    (fun s : {s // nonreduced s} => s.val)

def macaulayMatrix (d : Fin n → ℕ) (f : Fin n → Form n R) := matrixFor d 1 f
def macaulayMinor (d : Fin n → ℕ) (f : Fin n → Form n R) := minorFor d 1 f
def powers (d : Fin n → ℕ) (i : Fin n) : Form n R := X i ^ d i

theorem powers_hom (d : Fin n → ℕ) (i : Fin n) :
    (powers d i : Form n R).IsHomogeneous (d i) := isHomogeneous_X_pow _ _

theorem matrix_powers (d : Fin n → ℕ) (o : Order n) :
    matrixFor d o (powers d : Fin n → Form n R) = 1 := by
  ext s t
  rw [matrixFor,of_apply,entry,powers,X_pow_eq_monomial,monomial_mul_monomial,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (hit.mp (first_mem o t)))]
  simp [coeff_monomial,Matrix.one_apply,eq_comm]

theorem minor_powers (d : Fin n → ℕ) (o : Order n) :
    minorFor d o (powers d : Fin n → Form n R) = 1 := by
  rw [minorFor,matrix_powers]
  ext i j
  simp only [submatrix_apply,Matrix.one_apply,Subtype.val_inj]

abbrev CoefIndex (d : Fin n → ℕ) := Σ i, Layer n (d i) 0
abbrev CoefRing (d : Fin n → ℕ) := MvPolynomial (CoefIndex d) ℤ

def genericForm (d : Fin n → ℕ) (i : Fin n) : Form n (CoefRing d) :=
  expandLayer (fun s : Layer n (d i) 0 => X ⟨i,s⟩)

theorem generic_hom (d : Fin n → ℕ) (i : Fin n) : (genericForm d i).IsHomogeneous (d i) :=
  expandLayer_hom _

def specialize (d : Fin n → ℕ) (f : Fin n → Form n R) : CoefRing d →+* R :=
  eval₂Hom (Int.castRingHom R) fun t => (f t.1).coeff t.2.val

theorem specialize_forms {f : Fin n → Form n R} (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    (fun i => MvPolynomial.map (specialize d f) (genericForm d i)) = f := by
  funext i
  simp only [genericForm,expandLayer,map_sum,map_monomial,specialize,eval₂Hom_X']
  change expandLayer (fun s : Layer n (d i) 0 => (f i).coeff s.val) = _
  rw [expandLayer_clip,clip_hom (hf i),ite_eq_left (add_zero _)]

variable {S : Type*} [CommRing S]

theorem map_matrix (φ : R →+* S) (d : Fin n → ℕ) (o : Order n) (f : Fin n → Form n R) :
    (matrixFor d o f).map φ = matrixFor d o (fun i => MvPolynomial.map φ (f i)) := by
  ext s t
  simp only [Matrix.map_apply,matrixFor,of_apply,entry,← coeff_map,map_mul,map_monomial,map_one]

theorem map_minor (φ : R →+* S) (d : Fin n → ℕ) (o : Order n) (f : Fin n → Form n R) :
    φ (minorFor d o f).det = (minorFor d o (fun i => MvPolynomial.map φ (f i))).det := by
  rw [minorFor,RingHom.map_det_submatrix,map_matrix]
  rfl

end AlgebraicLifting.Macaulay
