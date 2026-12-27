module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

/-- Root strings and closure for a common Cartan, in additive notation.
Only the second variable of the chosen integral pairing needs additivity. -/
structure RootInclusion (L : Type) [AddCommGroup L] where
  small : Set L
  large : Set L
  sub : small ⊆ large
  neg : ∀ a ∈ small, -a ∈ small
  pairing : L → L →+ ℤ
  positive : ∀ a ∈ large, 0 < pairing a a
  string : ∀ a ∈ large, ∀ b ∈ large, a ≠ b → 0 < pairing a b → a - b ∈ large
  closed : ∀ a ∈ small, ∀ b ∈ small, a + b ∈ large → a + b ∈ small

variable {L : Type} [AddCommGroup L]

def Word (R : Set L) (x : L) : Prop :=
  ∃ l : List L, (∀ y ∈ l, y ∈ R) ∧ l.sum = x

theorem word_zero (R : Set L) : Word R 0 :=
  ⟨[], by simp, rfl⟩

theorem word_edge {R : Set L} {x y : L} (h : x ∈ R) (w : Word R y) : Word R (x + y) := by
  obtain ⟨l, hl, rfl⟩ := w
  refine ⟨x :: l, ?_, rfl⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hm
  · exact h
  · exact hl z hm

theorem take_positive (p : L →+ ℤ) (l : List L) (hp : 0 < p l.sum) :
    ∃ b ∈ l, ∃ t : List L, t ⊆ l ∧ t.length < l.length ∧ l.sum = b + t.sum ∧ 0 < p b := by
  induction l with
  | nil => simp at hp
  | cons x l ih =>
    by_cases h : 0 < p x
    · exact ⟨x, by simp, l, List.subset_cons_of_subset _ (List.Subset.refl _),
        by simp, rfl, h⟩
    rw [List.sum_cons, map_add] at hp
    obtain ⟨b, hb, t, ht, hn, he, hv⟩ := ih (by omega)
    refine ⟨b, List.mem_cons_of_mem _ hb, x :: t, List.cons_subset_cons _ ht, ?_, ?_, hv⟩
    · simpa using hn
    · rw [List.sum_cons, List.sum_cons, he, add_left_comm]

/-- A closed subsystem is saturated among ambient roots in its own lattice.
No irreducibility assumption, no diagram enumeration. -/
theorem root_saturation (a : RootInclusion L) {x : L} (hx : x ∈ a.large)
    (hw : Word a.small x) : x ∈ a.small := by
  obtain ⟨l, hl, he⟩ := hw
  subst x
  induction l using WellFounded.induction (measure (fun t : List L => t.length)).wf with
  | h l ih =>
    obtain ⟨b, hb, t, ht, hn, he, hp⟩ := take_positive _ l (a.positive _ hx)
    have hbs := hl b hb
    by_cases h : l.sum = b
    · exact h.symm ▸ hbs
    have hlarge := a.string _ hx _ (a.sub hbs) h hp
    rw [he, add_sub_cancel_left] at hlarge
    have hts := ih t hn (fun z hz => hl z (ht hz)) hlarge
    exact he.symm ▸ a.closed b hbs t.sum hts (he ▸ hx)

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

/-- The matrix support of a torus-stable Lie algebra, in a weight basis.
Weight spaces may be repeated. -/
def Supported (w : I → L) (R : Set L) (A : Set (Matrix I I K)) : Prop :=
  ∀ M ∈ A, ∀ i j, M i j ≠ 0 → w i = w j ∨ w i - w j ∈ R

def Detected (w : I → L) (R : Set L) (A : Set (Matrix I I K)) : Prop :=
  ∀ x ∈ R, ∃ M ∈ A, ∃ i j, M i j ≠ 0 ∧ w i - w j = x

def Centralizes (A : Set (Matrix I I K)) (D : Matrix I I K) : Prop :=
  ∀ M ∈ A, D * M = M * D

theorem diagonal_word (a : RootInclusion L) (w : I → L) (A : Set (Matrix I I K))
    (h : Supported w a.small A) (b : L) (d : I → K)
    (hd : ∀ i, d i = 1 ↔ Word a.small (w i - b))
    (hbit : ∀ i, d i = 0 ∨ d i = 1) :
    Centralizes A (Matrix.diagonal d) := by
  intro M hm
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  by_cases hz : M i j = 0
  · simp [hz]
  have he : d i = 1 ↔ d j = 1 := by
    rw [hd, hd]
    rcases h M hm i j hz with he | he
    · rw [he]
    · constructor
      · intro hw
        have hu := word_edge (a.neg _ he) hw
        rwa [show -(w i - w j) + (w i - b) = w j - b by abel] at hu
      · intro hw
        have hu := word_edge he hw
        rwa [show w i - w j + (w j - b) = w i - b by abel] at hu
  have eq : d i = d j := by
    rcases hbit i with hi | hi
    · rcases hbit j with hj | hj
      · exact hi.trans hj.symm
      · exact (zero_ne_one (hi.symm.trans (he.mpr hj))).elim
    · exact hi.trans (he.mp hi).symm
  rw [eq]

/-- Equal commutants force equality of root sets for a common Cartan.
The small matrix family need not span all root spaces. -/
theorem common_cartan_rigidity (a : RootInclusion L) (w : I → L)
    (A B : Set (Matrix I I K)) (hs : Supported w a.small A) (ht : Detected w a.large B)
    (hc : ∀ D, Centralizes A D → Centralizes B D) : a.small = a.large := by
  classical
  refine Set.Subset.antisymm a.sub ?_
  intro x hx
  obtain ⟨M, hm, i, j, hn, rfl⟩ := ht x hx
  let d : I → K := fun u => if Word a.small (w u - w j) then 1 else 0
  have hd : ∀ u, d u = 1 ↔ Word a.small (w u - w j) := by simp [d]
  have hb : ∀ u, d u = 0 ∨ d u = 1 := by
    intro u
    unfold d
    split <;> simp
  have he := congrArg (fun N : Matrix I I K => N i j)
    (hc _ (diagonal_word a w A hs (w j) d hd hb) M hm)
  have hj : d j = 1 := (hd j).mpr (by rw [sub_self]; exact word_zero _)
  change (Matrix.diagonal d * M) i j = (M * Matrix.diagonal d) i j at he
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hj, mul_comm] at he
  exact root_saturation a hx ((hd i).mp (mul_left_cancel₀ hn he))

end MumfordTateCycleLifting
