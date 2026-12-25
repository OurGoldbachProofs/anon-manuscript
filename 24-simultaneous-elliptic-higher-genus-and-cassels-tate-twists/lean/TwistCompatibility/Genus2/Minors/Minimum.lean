import TwistCompatibility.Genus2.Minors.Endpoint

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix
variable {ι κ K L : Type} [Field K] [Field L] {r : κ → ℕ}
variable [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem empty_nullity (A : Matrix ι ι K) (P : ∀ i, Matrix (Fin (r i)) ι K) :
    nullity (border A P ∅) = nullity A := by
  let : IsEmpty (Rows r ∅) := ⟨fun x => Finset.notMem_empty _ x.property⟩
  let e := (Equiv.sumEmpty ι (Rows r ∅)).symm
  have hr : (border A P ∅).rank = A.rank :=
    ((border A P ∅).rank_submatrix e e).symm
  have h := rank_nullity (border A P ∅)
  rw [hr, ← Fintype.card_congr e] at h
  exact Nat.add_left_cancel (h.trans (rank_nullity A).symm)

theorem nested_nullity (A : Matrix ι ι K) (P : ∀ i, Matrix (Fin (r i)) ι K)
    {I : Finset κ} {i : κ} (hi : i ∉ I) :
    nullity (border A P (insert i I)) =
      nullity (fromBlocks (border A P I) (extend (P i))ᵀ (extend (P i)) 0) := by
  rw [← nest A P hi]
  have h := rank_nullity ((border A P (insert i I)).submatrix (addBlock hi) (addBlock hi))
  rw [rank_submatrix, Fintype.card_congr (addBlock (ι := ι) (r := r) hi)] at h
  exact Nat.add_left_cancel ((rank_nullity _).trans h.symm)

omit [Fintype ι] in
theorem shift (A : Matrix ι ι K) (P : ∀ i, Matrix (Fin (r i)) ι K)
    (i : κ) (b : K) (t : κ → K) :
    affine (A + b • pull (P i)) P t =
      affine A P (fun j => (if i = j then b else 0) + t j) := by
  simp [affine, add_smul, Finset.sum_add_distrib, ite_smul, add_assoc]

variable [CharP K 2]

theorem remove_vertical (hr : ∀ i, r i = 1 ∨ r i = 2) (A : Matrix ι ι K)
    (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι K) (I : Finset κ) :
    ∃ t : κ → K, nullity (affine A P t) ≤ nullity (border A P I) := by
  induction I using Finset.induction_on generalizing A with
  | empty => exact ⟨0, by simp [affine, empty_nullity]⟩
  | @insert i I hi ih =>
    obtain ⟨b,_,hb⟩ := vertical (hr i) (border A P I) (border_symm A ha P I) (extend (P i))
    rw [← border_add, ← nested_nullity A P hi] at hb
    obtain ⟨t,ht⟩ := ih (A + b • pull (P i))
      (by rw [transpose_add, ha, transpose_smul, pull_symm])
    rw [shift] at ht
    exact ⟨_,ht.trans hb⟩

theorem attain_minor [DecidableEq ι] (hr : ∀ i, r i = 1 ∨ r i = 2)
    (A : Matrix ι ι K) (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι K) :
    ∃ I, nullity (border A P I) ≤ nullity (universal A P) := by
  obtain ⟨J,I,hJ,h⟩ := (borderedRank hr A ha P).1
  let e := (Subtype.val : ↥J → ι)
  let f := Sum.map e (id : Rows r I → Rows r I)
  have hM : (border A P I).submatrix f f = border (A.submatrix e e) (cut P e) I := by
    ext (i|i) (j|j) <;> rfl
  have hm := Transfer.minor_le (border A P I) f (by rw [hM]; exact h)
  rw [Fintype.card_sum, Fintype.card_coe] at hm
  have hn := rank_nullity (border A P I)
  rw [Fintype.card_sum] at hn
  have hu := rank_nullity (universal A P)
  exact ⟨I, by omega⟩

variable [DecidableEq ι]

omit [DecidableEq κ] [CharP K 2] in
theorem affine_lower (f : K →+* L) (A : Matrix ι ι K) (ha : Aᵀ = A)
    (P : ∀ i, Matrix (Fin (r i)) ι K) (t : κ → L) :
    nullity (universal A P) ≤ nullity (affine (A.map f) (fun i => (P i).map f) t) := by
  have h := affine_le_universal f A ha P t
  have h₀ := rank_nullity (universal A P)
  have h₁ := rank_nullity (affine (A.map f) (fun i => (P i).map f) t)
  omega

theorem binary_lower (hr : ∀ i, r i = 1 ∨ r i = 2) (A : Matrix ι ι K)
    (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι K) (I : Finset κ) :
    nullity (universal A P) ≤ nullity (border A P I) := by
  obtain ⟨t,ht⟩ := remove_vertical hr A ha P I
  exact (affine_lower (RingHom.id K) A ha P t).trans ht

/-- An arbitrary slope at each finite site and the vertical endpoint on I.
Vertical equations force the corresponding pullbacks to vanish. -/
def projective (A : Matrix ι ι K) (P : ∀ i, Matrix (Fin (r i)) ι K)
    (z : Finset κ × (κ → K)) := border (affine A P z.2) P z.1

omit [CharP K 2] in
theorem extension_lower [CharP L 2] (hr : ∀ i, r i = 1 ∨ r i = 2)
    (f : K →+* L) (A : Matrix ι ι K) (ha : Aᵀ = A)
    (P : ∀ i, Matrix (Fin (r i)) ι K) (z : Finset κ × (κ → L)) :
    nullity (universal A P) ≤ nullity (projective (A.map f) (fun i => (P i).map f) z) := by
  let Q := fun i => (P i).map f
  obtain ⟨t,ht⟩ := remove_vertical hr _ (affine_symm (A.map f)
    (by rw [← transpose_map, ha]) Q z.2) Q z.1
  have hh : affine (affine (A.map f) Q z.2) Q t = affine (A.map f) Q (z.2 + t) := by
    simp [affine, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_assoc]
  rw [hh] at ht
  exact (affine_lower f A ha P _).trans ht

/-- The two binary endpoints here are horizontal and vertical. -/
theorem binary_min (hr : ∀ i, r i = 1 ∨ r i = 2)
    (A : Matrix ι ι K) (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι K) :
    IsLeast (Set.range fun I => nullity (border A P I)) (nullity (universal A P)) := by
  obtain ⟨I,hI⟩ := attain_minor hr A ha P
  refine ⟨⟨I,hI.antisymm (binary_lower hr A ha P I)⟩, ?_⟩
  rintro _ ⟨J,rfl⟩
  exact binary_lower hr A ha P J

theorem extension_min [CharP L 2] (hr : ∀ i, r i = 1 ∨ r i = 2)
    (f : K →+* L) (A : Matrix ι ι K) (ha : Aᵀ = A)
    (P : ∀ i, Matrix (Fin (r i)) ι K) :
    IsLeast (Set.range fun z => nullity (projective (A.map f) (fun i => (P i).map f) z))
      (nullity (universal A P)) := by
  obtain ⟨I,hI⟩ := (binary_min hr A ha P).1
  refine ⟨⟨(I,0),?_⟩, ?_⟩
  · have hm := Transfer.map_rank f (border A P I) (border_symm A ha P I)
    change ((border A P I).map f).rank = _ at hm
    have h := rank_nullity ((border A P I).map f)
    rw [hm] at h
    have hu := Nat.add_left_cancel (h.trans (rank_nullity _).symm)
    simpa [projective, affine, border_map] using hu.trans hI
  · rintro _ ⟨z,rfl⟩
    exact extension_lower hr f A ha P z

/-- Branch minimum in the reduced coordinates. -/
theorem branch_minimum (c : ℕ) (hr : ∀ i, r i = 1 ∨ r i = 2)
    (A : Matrix ι ι K) (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι K) :
    IsLeast (Set.range fun I => c + nullity (border A P I))
      (c + Fintype.card ι - (universal A P).rank) := by
  have h := rank_nullity (universal A P)
  rw [show c + Fintype.card ι - (universal A P).rank =
    c + nullity (universal A P) by omega]
  obtain ⟨⟨I,hI⟩,hl⟩ := binary_min hr A ha P
  refine ⟨⟨I,congrArg (c + ·) hI⟩,?_⟩
  rintro _ ⟨J,rfl⟩
  exact Nat.add_le_add_left (hl (Set.mem_range_self J)) _

end TwistCompatibility.Genus2.Minors
