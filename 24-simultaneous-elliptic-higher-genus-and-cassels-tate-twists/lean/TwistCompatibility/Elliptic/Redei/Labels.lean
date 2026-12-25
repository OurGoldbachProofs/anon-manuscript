import TwistCompatibility.Elliptic.Redei.Columns

noncomputable section
namespace TwistCompatibility.Elliptic.Redei
open Matrix Module Submodule
variable {ι : Type} [Fintype ι]

/-- For the extra even-discriminant label the sum of the odd entries of
the column for −8 is fixed. Flipping sign toggles its q entry while
preserving the bottom diagonal. -/
def guaranteed (D : Fin 8) (a b : Bit) (l : Label) : Prop :=
  delta D l = 1 ∨ a + two (qResidue l) = 1 ∨
    (delta D l = -8 ∧
       atNew (-8) (qResidue l) + (a + two (qResidue l) + b) = 1)

instance decGuaranteed (D : Fin 8) (a b : Bit) (l : Label) : Decidable (guaranteed D a b l) := by
  unfold guaranteed
  infer_instance

def guaranteedLabels (D : Fin 8) (a b : Bit) :=
  Finset.univ.filter (guaranteed D a b)

set_option maxHeartbeats 1500000 in
theorem label_count : ∀ (D : Fin 8) (a b : Bit), D.val % 4 ≠ 0 →
    (if D.val % 2 = 1 then 6 else 5) ≤ (guaranteedLabels D a b).card := by
  decide +kernel

theorem not_four {D : ℤ} (hs : Squarefree D) : (residue D).val % 4 ≠ 0 := by
  have hh : ¬ 2 * 2 ∣ D.natAbs :=
    Nat.squarefree_iff_prime_squarefree.mp (Int.squarefree_natAbs.mpr hs) 2 Nat.prime_two
  change (D % 8).toNat % 4 ≠ 0
  omega

variable [DecidableEq ι]

open scoped Classical in
def possible (p : ι → ℕ) (D : Fin 8) : Finset Label :=
  Finset.univ.filter (fun l => ∃ z, full p D l z)

theorem mem_possible {p : ι → ℕ} {D : Fin 8} {l : Label} :
    l ∈ possible p D ↔ ∃ z, full p D l z := by
  simp [possible]

theorem guaranteed_possible (p : ι → ℕ) (D : Fin 8) :
    guaranteedLabels D (∑ i, two (p i)) (∑ i, symbol (-8) (p i)) ⊆ possible p D := by
  intro l hl
  rw [mem_possible]
  rcases (Finset.mem_filter.mp hl).2 with h | h | ⟨h,h'⟩
  · exact old_success p D l h
  · exact diagonal_success p D l h
  · apply total_success
    change (∑ i, dyadic p D l i) = 1
    rw [Fintype.sum_option,Fintype.sum_option]
    simpa only [dyadic,diagTwo,h] using h'

theorem many (p : ι → ℕ) (D : ℤ) (hs : Squarefree D) :
    (if D % 2 = 1 then 6 else 5) ≤ (possible p (residue D)).card := by
  have h := (label_count _ _ _ (not_four hs)).trans
    (Finset.card_le_card (guaranteed_possible p (residue D)))
  simpa only [show (residue D).val % 2 = 1 ↔ D % 2 = 1 by change (D % 8).toNat % 2 = 1 ↔ _; omega] using h

def oddPlaces (D : ℤ) := D.natAbs.primeFactors.erase 2

def labels (D : ℤ) := possible (Subtype.val : ↥(oddPlaces D) → ℕ) (residue D)

theorem five_labels {D : ℤ} (hs : Squarefree D) : 5 ≤ (labels D).card := by
  exact le_trans (by split <;> decide) (many (Subtype.val : ↥(oddPlaces D) → ℕ) D hs)

theorem six_odd {D : ℤ} (hs : Squarefree D) (h : D % 2 = 1) : 6 ≤ (labels D).card := by
  simpa [labels,h] using many (Subtype.val : ↥(oddPlaces D) → ℕ) D hs

theorem common {D : ℤ} (hs : Squarefree D) {M : Finset Label} (hm : 5 ≤ M.card) :
    2 ≤ (M ∩ labels D).card := two_curves hm (five_labels hs)

open scoped Classical in
def joint (P : Finset ℕ) (E : Label → (↥P → Bit) → Prop) (D : ℤ) :=
  Finset.univ.filter fun l => ∃ z : ℕ → Bit, E l (fun i => z i.val) ∧
    full (Subtype.val : ↥(oddPlaces D) → ℕ) (residue D) l (fun i => z i.val)

open scoped Classical in
theorem disjoint_common {P : Finset ℕ} (E : Label → (↥P → Bit) → Prop) {D : ℤ}
    (hs : Squarefree D) (hd : Disjoint P (oddPlaces D))
    (hm : 5 ≤ (Finset.univ.filter fun l => ∃ z, E l z).card) :
    2 ≤ (joint P E D).card := by
  refine le_trans (common hs hm) (Finset.card_le_card ?_)
  intro l hl
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hl
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp h₁).2
  obtain ⟨y,hy⟩ := mem_possible.mp h₂
  let z : ℕ → Bit := fun i =>
    if h : i ∈ P then x ⟨i,h⟩ else if h : i ∈ oddPlaces D then y ⟨i,h⟩ else 0
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,?_,?_⟩
  · rw [show (fun i : ↥P => z i.val) = x from funext fun i => by simp [z,i.property]]
    exact hx
  · rw [show (fun i : ↥(oddPlaces D) => z i.val) = y from funext fun i => by
      have h : i.val ∉ P := fun H => Finset.disjoint_left.mp hd H i.property
      simp [z,h,i.property]]
    exact hy

end TwistCompatibility.Elliptic.Redei
