import AlgebraicLifting.Resultants.HomogeneousSlices

/-! The Macaulay matrix and the first two maps of the ternary Koszul complex. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Resultants

open MvPolynomial Finset Matrix

def critical (d : Fin 3 → ℕ) := d 0 + d 1 + d 2 - 2
abbrev Rows (d : Fin 3 → ℕ) := Layer (critical d) 0
abbrev Cols (d : Fin 3 → ℕ) :=
  Layer (critical d) (d 0) ⊕ Layer (critical d) (d 1) ⊕ Layer (critical d) (d 2)
abbrev Relations (d : Fin 3 → ℕ) :=
  Layer (critical d) (d 0 + d 1) ⊕ Layer (critical d) (d 0 + d 2) ⊕
    Layer (critical d) (d 1 + d 2)

variable {d : Fin 3 → ℕ}

theorem rows_card (d : Fin 3 → ℕ) : Fintype.card (Rows d) = (critical d + 2).choose 2 := by
  rw [card_layer, Nat.sub_zero]

theorem relations_card (hd : ∀ i, 0 < d i) :
    Fintype.card (Relations d) = (d 2).choose 2 + ((d 1).choose 2 + (d 0).choose 2) := by
  have := hd 0
  have := hd 1
  have := hd 2
  unfold Relations
  rw [Fintype.card_sum,Fintype.card_sum,card_layer,card_layer,card_layer]
  unfold critical
  congr 3 <;> omega

theorem choose_two_sum (a b : ℕ) :
    (a+b).choose 2 = a.choose 2 + a*b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_succ_succ b, ih]
    simp only [Nat.choose_one_right]
    ring

theorem columns_card (hd : ∀ i, 0 < d i) :
    Fintype.card (Cols d) = Fintype.card (Rows d) + Fintype.card (Relations d) := by
  have := hd 0
  have := hd 1
  have := hd 2
  rw [rows_card, relations_card hd,show critical d + 2 = d 0 + d 1 + d 2 by unfold critical; omega]
  simp only [Cols,Fintype.card_sum,card_layer,
    show critical d+2-d 0 = d 1+d 2 by unfold critical; omega,
    show critical d+2-d 1 = d 0+d 2 by unfold critical; omega,
    show critical d+2-d 2 = d 0+d 1 by unfold critical; omega,choose_two_sum]
  ring

/-- Tag a monomial by the first pure power dividing it. -/
def tag (s : Rows d) : Fin 3 :=
  if d 0 ≤ s.val 0 then 0 else if d 1 ≤ s.val 1 then 1 else 2

theorem tag_le (s : Rows d) : d (tag s) ≤ s.val (tag s) := by
  have h := layer_degree s
  simp only [Finsupp.degree_eq_sum,Fin.sum_univ_three,critical] at h
  unfold tag
  split_ifs <;> omega

theorem tags_cover (s : Rows d) :
    tag s = 0 ∨ tag s = 1 ∨ tag s = 2 := by
  generalize tag s = i
  fin_cases i <;> simp

/-- Nonreduced monomials are exactly the double overlaps. -/
def nonreduced (s : Rows d) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ d i ≤ s.val i ∧ d j ≤ s.val j

theorem no_triple (hd : ∀ i, 0 < d i) (s : Rows d) : ¬ ∀ i, d i ≤ s.val i := by
  have := hd 0
  have h := layer_degree s
  simp only [Finsupp.degree_eq_sum,Fin.sum_univ_three,critical] at h
  intro ht
  have := ht 0
  have := ht 1
  have := ht 2
  omega

def removePower (s : Rows d) (i : Fin 3) (h : d i ≤ s.val i) :
    Layer (critical d) (d i) :=
  ⟨s.val - Finsupp.single i (d i), by
    apply mem_layers.mpr
    have he := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h))
    rw [map_add,Finsupp.degree_single] at he
    simpa only [he,add_zero] using layer_degree s⟩

def place (d : Fin 3 → ℕ) : (i : Fin 3) → Layer (critical d) (d i) → Cols d :=
  Fin.cases Sum.inl (Fin.cases (fun s => .inr (.inl s)) (Fin.cases (fun s => .inr (.inr s))
    (fun i => Fin.elim0 i)))

def pivot (s : Rows d) : Cols d :=
  place d (tag s) (removePower s _ (tag_le s))

variable {R : Type*} [CommRing R]

def fullMatrix (d : Fin 3 → ℕ) (f : Fin 3 → Form R) : Matrix (Rows d) (Cols d) R :=
  fromCols (multBlock (critical d) 0 (d 0) (f 0)) (fromCols
    (multBlock (critical d) 0 (d 1) (f 1)) (multBlock (critical d) 0 (d 2) (f 2)))

def macaulayMatrix (d : Fin 3 → ℕ) (f : Fin 3 → Form R) : Matrix (Rows d) (Rows d) R :=
  (fullMatrix d f).submatrix id pivot

theorem fullMatrix_place (f : Fin 3 → Form R) (s : Rows d) (i : Fin 3)
    (t : Layer (critical d) (d i)) :
    fullMatrix d f s (place d i t) = (f i * monomial t.val 1).coeff s.val := by
  fin_cases i <;> rfl

theorem macaulay_powers (d : Fin 3 → ℕ) :
    macaulayMatrix d (fun i => (X i : Form R) ^ d i) = 1 := by
  apply Matrix.ext
  intro s t
  rw [macaulayMatrix,submatrix_apply,id_eq,pivot]
  rw [fullMatrix_place,X_pow_eq_monomial,monomial_mul_monomial,one_mul]
  simp only [removePower,add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (tag_le t)),
    coeff_monomial,Matrix.one_apply]
  simp [eq_comm]

def koszul (d : Fin 3 → ℕ) (f : Fin 3 → Form R) : Matrix (Cols d) (Relations d) R :=
  let D := critical d
  fromRows (fromCols (-multBlock D (d 0) (d 0+d 1) (f 1))
    (fromCols (-multBlock D (d 0) (d 0+d 2) (f 2)) 0))
    (fromRows (fromCols (multBlock D (d 1) (d 0+d 1) (f 0))
      (fromCols 0 (-multBlock D (d 1) (d 1+d 2) (f 2))))
    (fromCols 0 (fromCols (multBlock D (d 2) (d 0+d 2) (f 0))
      (multBlock D (d 2) (d 1+d 2) (f 1)))))

variable {f : Fin 3 → Form R}

theorem fullMatrix_apply (hf : ∀ i, (f i).IsHomogeneous (d i)) (v : Cols d → R) :
    expandLayer (fullMatrix d f *ᵥ v) =
      f 0 * expandLayer (v ∘ Sum.inl) + (f 1 * expandLayer (v ∘ Sum.inr ∘ Sum.inl) +
        f 2 * expandLayer (v ∘ Sum.inr ∘ Sum.inr)) := by
  rw [fullMatrix,fromCols_mulVec,fromCols_mulVec,expandLayer_add,expandLayer_add,
    multBlock_apply _ _ _ (hf 0) (zero_add _),multBlock_apply _ _ _ (hf 1) (zero_add _),
    multBlock_apply _ _ _ (hf 2) (zero_add _)]
  rfl

theorem koszul_apply (hf : ∀ i, (f i).IsHomogeneous (d i)) (u : Relations d → R) :
    let a := expandLayer (u ∘ Sum.inl)
    let b := expandLayer (u ∘ Sum.inr ∘ Sum.inl)
    let c := expandLayer (u ∘ Sum.inr ∘ Sum.inr)
    let v := koszul d f *ᵥ u
    expandLayer (v ∘ Sum.inl) = -(f 1 * a) + -(f 2 * b) ∧
    expandLayer (v ∘ Sum.inr ∘ Sum.inl) = f 0 * a + -(f 2 * c) ∧
    expandLayer (v ∘ Sum.inr ∘ Sum.inr) = f 0 * b + f 1 * c := by
  simp only [koszul,fromRows_mulVec,fromCols_mulVec,zero_mulVec,neg_mulVec,zero_add,add_zero]
  constructor
  · change expandLayer (-_ + -_) = _
    rw [expandLayer_add,expandLayer_neg,expandLayer_neg,multBlock_apply _ _ _ (hf 1) rfl,
      multBlock_apply _ _ _ (hf 2) rfl]
    rfl
  constructor
  · change expandLayer (_ + -_) = _
    rw [expandLayer_add,expandLayer_neg,multBlock_apply _ _ _ (hf 0) (add_comm _ _),
      multBlock_apply _ _ _ (hf 2) rfl]
    rfl
  · change expandLayer (_ + _) = _
    rw [expandLayer_add,multBlock_apply _ _ _ (hf 0) (add_comm _ _),
      multBlock_apply _ _ _ (hf 1) (add_comm _ _)]
    rfl

theorem fullMatrix_koszul (hf : ∀ i, (f i).IsHomogeneous (d i)) :
    fullMatrix d f * koszul d f = 0 := by
  apply ext_of_mulVec_single
  intro i
  let u : Relations d → R := Pi.single i 1
  obtain ⟨h₀,h₁,h₂⟩ := koszul_apply hf u
  apply expandLayer_injective
  rw [← mulVec_mulVec,fullMatrix_apply hf,zero_mulVec,expandLayer_zero]
  rw [show Pi.single i 1 = u from rfl,h₀,h₁,h₂]
  ring

end AlgebraicLifting.Resultants
