import ClassGroupRedeiLifting.Transition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting

namespace ManyPrimes
open Matrix Transition
variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

def keeps (A : Matrix I I K) (B : Matrix (I ⊕ J) (I ⊕ J) K) :=
  ∀ i j, i ≠ j → B (.inl i) (.inl j) = A i j

def pad (J : Type) (A : Matrix I I K) : Matrix (I ⊕ J) (I ⊕ J) K :=
  fromBlocks A 0 0 0

theorem lower (A : Matrix I I K) (B : Matrix (I ⊕ J) (I ⊕ J) K) (h : keeps A B)
    (x : I ⊕ J → K) : ∃ y, (A + diagonal y).rank ≤ (B + diagonal x).rank := by
  let y := fun i => B (.inl i) (.inl i) + x (.inl i) - A i i
  have e : (B + diagonal x).submatrix Sum.inl Sum.inl = A + diagonal y := by
    ext i j
    by_cases f : i = j
    · subst j; simp [y]
    simp [f,h i j f]
  exact ⟨y,e ▸ (B + diagonal x).rank_submatrix_le Sum.inl Sum.inl⟩

theorem attain (A : Matrix I I K) (x : I → K) :
    ∃ y, (pad J A + diagonal y).rank ≤ (A + diagonal x).rank := by
  let y : I ⊕ J → K := Sum.elim x (fun _ => 0)
  let U : Matrix (I ⊕ J) I K := Matrix.of (fun i j =>
    Sum.elim (fun a => (1 : Matrix I I K) a j) (fun _ => 0) i)
  have eq : pad J A + diagonal y = U * (A + diagonal x) * Uᵀ := by
    ext i j
    cases i <;> cases j <;>
      simp [pad,U,y,Function.swap,Matrix.mul_apply,Matrix.one_apply,diagonal_apply]
  refine ⟨y,?_⟩
  rw [eq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem directed_all (A : Matrix I I K) (r : ℕ) :
    (∃ B : Matrix (I ⊕ J) (I ⊕ J) K, keeps A B ∧
      ∃ (b z : I ⊕ J → K), result B (fun i _ => b i) z = r) ↔
    ∃ x, (A + diagonal x).rank + r ≤ Fintype.card I + Fintype.card J := by
  simp only [directed,Fintype.card_sum]
  constructor
  · rintro ⟨B,h,y,e⟩
    obtain ⟨x,t⟩ := lower A B h y
    exact ⟨x,(Nat.add_le_add_right t _).trans e⟩
  rintro ⟨x,h⟩
  obtain ⟨y,t⟩ := attain (J := J) A x
  exact ⟨pad J A,fun _ _ _ => rfl,y,(Nat.add_le_add_right t _).trans h⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem pad_sym (A : Matrix I I K) (s : A.IsSymm) : (pad J A).IsSymm := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [pad,s.apply]

omit [DecidableEq I] [DecidableEq J] in
theorem pad_zero (A : Matrix I I K) (z : ∀ i, ∑ j, A i j = 0) (i : I ⊕ J) :
    ∑ j, pad J A i j = 0 := by
  cases i <;> simp [pad,Fintype.sum_sum_type,z]

/-- J indexes all but the last new prime. The obstruction has the size of
the original block, independently of the number of additions. -/
theorem symmetric_all (A : Matrix I I (ZMod 2)) (s : A.IsSymm)
    (z : ∀ i, ∑ j, A i j = 0) (r : ℕ) :
    (∃ B : Matrix (I ⊕ J) (I ⊕ J) (ZMod 2), keeps A B ∧ B.IsSymm ∧
      (∀ i, ∑ j, B i j = 0) ∧ ∃ w, result B (fun _ v => v) w = r) ↔
    ∃ x, (A + diagonal x).rank + r ≤ Fintype.card I + Fintype.card J := by
  constructor
  · rintro ⟨B,h,g,d,e⟩
    obtain ⟨y,hy⟩ := (symmetric_interval B g d r).mp e
    obtain ⟨x,hx⟩ := lower A B h y
    rw [Fintype.card_sum] at hy
    exact ⟨x,(Nat.add_le_add_right hx _).trans hy⟩
  rintro ⟨x,h⟩
  obtain ⟨y,t⟩ := attain (J := J) A x
  refine ⟨pad J A,fun _ _ _ => rfl,pad_sym A s,pad_zero A z,?_⟩
  apply (symmetric_interval _ (pad_sym A s) (pad_zero A z) r).mpr
  rw [Fintype.card_sum]
  exact ⟨y,(Nat.add_le_add_right t _).trans h⟩

end ManyPrimes

end ClassGroupRedeiLifting
