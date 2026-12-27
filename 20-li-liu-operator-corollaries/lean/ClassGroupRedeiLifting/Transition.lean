import ClassGroupRedeiLifting.Borders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting

open Matrix Finset Borders
namespace Transition
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

/-- The old vertices may include earlier additions. Use one final prime as root. -/
noncomputable def result (A : Matrix I I K) (f : I → K → K) (z : I → K) :=
  Fintype.card I - (close (Borders.star A f z)).rank

theorem controlled (A : Matrix I I K) (f : I → K → K) (r : ℕ) :
    (∃ z, result A f z = r) ↔ ∃ x, (Borders.star A f x).rank + r ≤ Fintype.card I := by
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨z,?_⟩
    rw [result,close_rank,Nat.add_sub_of_le (rank_le_card_width _)]
  rintro ⟨x,h⟩
  obtain ⟨z,hz⟩ := (spectrum A f (Fintype.card I-r)).mpr
    ⟨Nat.sub_le _ _,x,by omega⟩
  exact ⟨z,by rw [result,hz];omega⟩

/-- The lower end is automatic, including for twisted reciprocity. -/
theorem maximal (A : Matrix I I K) (f : I → K → K) :
    ∃ z, result A f z = 0 :=
  (controlled A f 0).mpr ⟨0,by simpa using rank_le_card_width (Borders.star A f 0)⟩

theorem directed (A : Matrix I I K) (r : ℕ) :
    (∃ (b z : I → K), result A (fun i _ => b i) z = r) ↔
    ∃ x, (A + diagonal x).rank + r ≤ Fintype.card I := by
  constructor
  · rintro ⟨b,z,h⟩
    obtain ⟨x,hx⟩ := (controlled A (fun i _ => b i) _).mp ⟨z,h⟩
    exact ⟨x,(Nat.add_le_add_right ((Borders.star A (fun i _ => b i) x).rank_submatrix_le some id) r).trans hx⟩
  rintro ⟨x,h⟩
  refine ⟨0,(controlled A _ _).mpr ⟨x,?_⟩⟩
  let C : Matrix (Option I) I K := Matrix.of fun i j =>
    match i with
    | none => 0
    | some k => (1 : Matrix I I K) k j
  have eq : Borders.star A (fun _ _ => (0:K)) x = C * (A + diagonal x) := by
    ext i j
    rw [Matrix.mul_apply]
    cases i <;> simp [Borders.star,C,Matrix.one_apply]
  change (Borders.star A (fun _ _ => (0:K)) x).rank + r ≤ _
  rw [eq]
  exact (Nat.add_le_add_right (rank_mul_le_right _ _) _).trans h

/-- Every old off-diagonal minor with disjoint index sets survives. -/
theorem old_wall (A : Matrix I I K) (f : I → K → K) (z : I → K)
    {J : Type} [Fintype J] (u v : J → I) (disjoint : ∀ j k, u j ≠ v k) :
    (A.submatrix u v).rank + result A f z ≤ Fintype.card I := by
  have eq : (Borders.star A f z).submatrix (some ∘ u) v = A.submatrix u v := by
    ext i j
    simp [Borders.star,diagonal_apply,disjoint i j]
  have b := (Borders.star A f z).rank_submatrix_le (some ∘ u) v
  rw [eq] at b
  rw [result,close_rank]
  have upper := (Borders.star A f z).rank_le_card_width
  omega

theorem gerth {p : ℕ} [Fact p.Prime] (A : Matrix I I (ZMod p)) (r : ℕ) :
    (∃ (b z : I → ZMod p), result A (fun i _ => b i) z = r) ↔
    ∃ x, (A + diagonal x).rank + r ≤ Fintype.card I := directed A r

/-- Delete the redundant last row whenever it is the sum of the old rows. -/
theorem redundant (B : Matrix I I K) (a : I → K) (C : Matrix (Option I) I K)
    (old : ∀ i j, C (some i) j = B i j)
    (last : ∀ j, C none j = ∑ i, a i * B i j) : C.rank = B.rank := by
  let P : Matrix (Option I) I K := Matrix.of fun i j =>
    match i with
    | none => a j
    | some k => (1 : Matrix I I K) k j
  have h : C = P*B := by
    ext i j
    rw [Matrix.mul_apply]
    cases i <;> simp [P,old,last,Matrix.one_apply]
  have b := C.rank_submatrix_le some id
  rw [show C.submatrix some id = B by ext; apply old] at b
  exact le_antisymm (h ▸ rank_mul_le_right _ _) b

theorem symmetric_rank (A : Matrix I I (ZMod 2)) (sym : A.IsSymm)
    (zero : ∀ i, ∑ j, A i j = 0) (z : I → ZMod 2) :
    (close (Borders.star A (fun _ v => v) z)).rank = (A + diagonal z).rank := by
  rw [close_rank]
  apply redundant _ (fun _ => 1) _ (fun _ _ => rfl)
  intro j
  have col : ∑ i, A i j = 0 := by
    rw [← zero j]
    exact sum_congr rfl (fun i _ => sym.apply j i)
  simp [Borders.star,sum_add_distrib,col,diagonal_apply]

theorem symmetric_interval (A : Matrix I I (ZMod 2)) (sym : A.IsSymm)
    (zero : ∀ i, ∑ j, A i j = 0) (r : ℕ) :
    (∃ z, result A (fun _ v => v) z = r) ↔
      ∃ z, (A + diagonal z).rank + r ≤ Fintype.card I := by
  rw [controlled]
  have eq (z : I → ZMod 2) := symmetric_rank A sym zero z
  simp only [close_rank] at eq
  simp only [eq]

end Transition

end ClassGroupRedeiLifting
