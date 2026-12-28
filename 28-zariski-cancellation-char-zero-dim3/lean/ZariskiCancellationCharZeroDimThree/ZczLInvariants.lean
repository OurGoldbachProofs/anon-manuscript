import ZariskiCancellationCharZeroDimThree.ZczLBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The ordinary derivation version of the Makar-Limanov invariant. -/
def ML (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] : Subalgebra k A where
  carrier := {a | ∀ D : Derivation k A A, IsLND D → D a = 0}
  mul_mem' := fun {_ _} ha hb D hD => (lndKer D).mul_mem (ha D hD) (hb D hD)
  add_mem' := fun {_ _} ha hb D hD => (lndKer D).add_mem (ha D hD) (hb D hD)
  algebraMap_mem' := fun r D _ => D.map_algebraMap r

/-- The generating set for the ordinary Derksen invariant. -/
def derksenSet (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] : Set A :=
  {a | ∃ D : Derivation k A A, D ≠ 0 ∧ IsLND D ∧ D a = 0}

/-- Derksen invariant. The zero derivation must be omitted. -/
def DK (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] : Subalgebra k A :=
  Algebra.adjoin k (derksenSet k A)

theorem mem_ML {a : A} :
    a ∈ ML k A ↔ ∀ D : Derivation k A A, IsLND D → D a = 0 := Iff.rfl

theorem ML_le_lndKer {D : Derivation k A A} (hD : IsLND D) :
    ML k A ≤ lndKer D := fun _ ha => mem_ML.mp ha D hD

theorem ML_eq_iInf : ML k A = ⨅ D : Derivation k A A, ⨅ _ : IsLND D, lndKer D := by
  apply le_antisymm
  · exact le_iInf fun _ => le_iInf fun h => ML_le_lndKer h
  · intro x hx
    apply mem_ML.mpr
    intro D hD
    exact (iInf₂_le D hD : (⨅ D : Derivation k A A, ⨅ _ : IsLND D, lndKer D) ≤ lndKer D) hx

theorem lndKer_le_DK {D : Derivation k A A} (hne : D ≠ 0) (hD : IsLND D) :
    lndKer D ≤ DK k A := fun _ ha => Algebra.subset_adjoin ⟨D, hne, hD, ha⟩

theorem ML_le_DK_of_action {D : Derivation k A A} (hne : D ≠ 0) (hD : IsLND D) :
    ML k A ≤ DK k A := (ML_le_lndKer hD).trans (lndKer_le_DK hne hD)

theorem DK_le_iff {S : Subalgebra k A} :
    DK k A ≤ S ↔ ∀ D : Derivation k A A, D ≠ 0 → IsLND D → lndKer D ≤ S := by
  constructor
  · exact fun h _ hn hd => (lndKer_le_DK hn hd).trans h
  · intro h
    apply Algebra.adjoin_le
    rintro a ⟨D, hn, hd, ha⟩
    exact h D hn hd ha

end ZariskiCancellationCharZeroDimThree
