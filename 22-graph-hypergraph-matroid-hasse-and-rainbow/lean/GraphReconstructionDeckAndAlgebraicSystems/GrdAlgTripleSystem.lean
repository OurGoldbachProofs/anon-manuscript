import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgCardTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type}

-- Two adjacent transpositions generate every reordering of a triple.
def AlgUniformThree (T : V → V → V → Bool) : Prop :=
  ∀ x y z, (T x y z = true → x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
    T x y z = T y x z ∧ T x y z = T x z y

def AlgHyperIso (A B : V → V → V → Bool) : Prop :=
  ∃ p : Equiv.Perm V, ∀ x y z, A x y z = B (p x) (p y) (p z)

def AlgHyperDeck (A B : V → V → V → Bool) : Prop :=
  AlgDeckVia fun v p =>
    ∀ x y z, x ≠ v → y ≠ v → z ≠ v → A x y z = B (p x) (p y) (p z)

theorem algUncoveredPair (A B : V → V → V → Bool) (i j : V) (h : i ≠ j)
    (ha : ∀ z, A i j z = false) (hb : ∀ x y, x ≠ y → ∃ z, B x y z = true) :
    ¬ AlgHyperIso A B := by
  rintro ⟨p,hp⟩
  obtain ⟨z,hz⟩ := hb _ _ (p.injective.ne h)
  obtain ⟨w,rfl⟩ := p.surjective z
  rw [← hp, ha] at hz
  contradiction

def algTripleMask (bits : ℕ → Bool) (i j k : Fin 5) : Bool :=
  decide (i ≠ j ∧ i ≠ k ∧ j ≠ k) && bits (2^i.val + 2^j.val + 2^k.val)

theorem algMaskUniform (bits : ℕ → Bool) : AlgUniformThree (algTripleMask bits) := by
  intro x y z
  simp only [algTripleMask, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun e => e.1
  have a : (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ (y ≠ x ∧ y ≠ z ∧ x ≠ z) := by
    simp [ne_comm, and_comm]
  have b : (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ (x ≠ z ∧ x ≠ y ∧ z ≠ y) := by
    simp [ne_comm, and_left_comm]
  constructor
  · simp only [a, Nat.add_comm (2^x.val) (2^y.val)]
  · simp only [b, Nat.add_right_comm (2^x.val) (2^y.val) (2^z.val)]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

-- The complements of these four triples form P5 and K3 plus K2 respectively.
def algHyperA := algTripleMask fun s => decide (s = 28 ∨ s = 25 ∨ s = 19 ∨ s = 7)

def algHyperB := algTripleMask fun s => decide (s = 28 ∨ s = 25 ∨ s = 26 ∨ s = 7)

def algHyperRows : Fin 5 → Fin 5 → Fin 5 :=
  ![![3,4,0,1,2], ![0,1,2,3,4], ![3,0,2,1,4], ![3,4,1,0,2], ![0,1,2,3,4]]

theorem algHyperWall :
    AlgUniformThree algHyperA ∧ AlgUniformThree algHyperB ∧
    AlgHyperDeck algHyperA algHyperB ∧ ¬ AlgHyperIso algHyperA algHyperB := by
  refine ⟨algMaskUniform _, algMaskUniform _, algDeckFromRows _ algHyperRows ?_,
    algUncoveredPair _ _ 1 3 (by decide) (by decide) (by decide)⟩
  decide

end GraphReconstructionDeckAndAlgebraicSystems
