import LogRankSignedRectangleAndTensorSystems.LrsSCross

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y I : Type} {M : Matrix X Y ℝ} {n : ℕ}

def CoversOnes (M : Matrix X Y ℝ) (n : ℕ) : Prop :=
  ∃ a : Fin n → Set X, ∃ b : Fin n → Set Y,
    ∀ x y, M x y = 1 ↔ ∃ i, x ∈ a i ∧ y ∈ b i

noncomputable def coverNumber (M : Matrix X Y ℝ) : ℕ := sInf {n | CoversOnes M n}

theorem covers_of_partition (h : Binary M) (e : HasSumTiles M n) : CoversOnes M n := by
  obtain ⟨A,B,he⟩ := sumTiles_iff_cross.mp e
  refine ⟨fun i => {x | i ∈ A x},fun i => {y | i ∈ B y},fun x y => ?_⟩
  have eq : M x y = ((A x ∩ B y).card : ℝ) := by rw [he]; rfl
  have hp : M x y = 1 ↔ 0 < (A x ∩ B y).card := by
    rcases h x y with e|e <;> rw [e] at eq ⊢ <;> norm_cast at eq <;> simp [← eq]
  rw [hp, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_inter, Set.mem_ofPred_eq]

theorem cover_spec [Fintype X] (h : Binary M) : CoversOnes M (coverNumber M) :=
  Nat.sInf_mem (s := {k | CoversOnes M k}) ⟨_, covers_of_partition h (nrr_spec h)⟩

theorem cover_le_partition [Fintype X] (h : Binary M) : coverNumber M ≤ nrr M :=
  Nat.sInf_le (s := {k | CoversOnes M k}) (covers_of_partition h (nrr_spec h))

def Fooling (M : Matrix X Y ℝ) (x : I → X) (y : I → Y) : Prop :=
  (∀ i, M (x i) (y i) = 1) ∧ ∀ i j, i ≠ j → M (x i) (y j) = 0 ∨ M (x j) (y i) = 0

theorem fooling_bound [Fintype I] {x : I → X} {y : I → Y}
    (hf : Fooling M x y) (hc : CoversOnes M n) : Fintype.card I ≤ n := by
  obtain ⟨a,b,h⟩ := hc
  choose f hf' using fun i => (h (x i) (y i)).mp (hf.1 i)
  suffices Function.Injective f by
    simpa using Fintype.card_le_of_injective f this
  intro i j e
  by_contra ne
  have hi := hf' i
  have hj := hf' j
  rw [e] at hi
  rcases hf.2 i j ne with hz|hz
  · exact zero_ne_one (hz.symm.trans ((h _ _).mpr ⟨_,hi.1,hj.2⟩))
  · exact zero_ne_one (hz.symm.trans ((h _ _).mpr ⟨_,hj.1,hi.2⟩))

theorem fooling_nrr [Fintype I] [Fintype X] {x : I → X} {y : I → Y}
    (h : Binary M) (hf : Fooling M x y) : Fintype.card I ≤ nrr M :=
  (fooling_bound hf (cover_spec h)).trans (cover_le_partition h)

end LogRankSignedRectangleAndTensorSystems
