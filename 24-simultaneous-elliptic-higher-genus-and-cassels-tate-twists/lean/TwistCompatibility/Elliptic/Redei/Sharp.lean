import TwistCompatibility.Elliptic.Redei.Criterion

noncomputable section
namespace TwistCompatibility.Elliptic.Redei
open Matrix Module Submodule
variable {ι : Type} [Fintype ι]


theorem empty_dyadic [IsEmpty ι] (p : ι → ℕ) (D : Fin 8) (l : Label) :
    dyadic p D l ≠ 0 ↔ atNew (delta D l) (qResidue l) ≠ 0 ∨ two (qResidue l) ≠ 0 := by
  rw [Function.ne_iff]
  constructor
  · rintro ⟨(_|_|i),h⟩
    · exact Or.inl h
    · exact Or.inr (by simpa [dyadic,diagTwo] using h)
    · exact isEmptyElim i
  rintro (h|h)
  · exact ⟨none,h⟩
  exact ⟨some none,by simpa [dyadic,diagTwo] using h⟩

def onlyTwo := Finset.univ.filter fun l : Label =>
  atNew (delta (residue 2) l) (qResidue l) ≠ 0 ∨ two (qResidue l) ≠ 0

theorem labels_two : labels 2 = onlyTwo := by
  have h : oddPlaces 2 = ∅ := by
    change (Nat.primeFactors 2).erase 2 = ∅
    rw [Nat.prime_two.primeFactors]
    simp
  let : IsEmpty (Place 2) := ⟨fun i => Finset.notMem_empty i.val ((congrArg (i.val ∈ ·) h).mp i.property)⟩
  let : Unique (Option (Place 2)) := ⟨⟨none⟩, fun
    | none => rfl
    | some i => isEmptyElim i⟩
  ext l
  have hd : delta (residue 2) l ≠ 1 := (show ∀ t, delta (residue 2) t ≠ 1 by decide) l
  rw [labels,mem_possible,onlyTwo,Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  simp only [full,hd,↓reduceIte,full_iff,linearIndependent_unique_iff]
  constructor
  · rintro ⟨z,hz⟩
    exact (empty_dyadic (oldPrime 2) _ _).mp hz
  · intro hz
    exact ⟨0,(empty_dyadic (oldPrime 2) _ _).mpr hz⟩

theorem sharp_even : (labels 2).card = 5 := by
  rw [labels_two]
  decide +kernel

end TwistCompatibility.Elliptic.Redei
