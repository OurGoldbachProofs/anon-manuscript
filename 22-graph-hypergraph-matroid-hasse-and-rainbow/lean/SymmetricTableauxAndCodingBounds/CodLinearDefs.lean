module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Coding

open Finset

variable {ι K R : Type*} [Fintype ι] [Field K] [CommRing R]

/-- The Euclidean dual over the same field. -/
def dual (C : Submodule K (ι → K)) : Submodule K (ι → K) where
  carrier := {y | ∀ x ∈ C, dotProduct x y = 0}
  add_mem' := by
    intro y z hy hz x hx
    rw [dotProduct_add, hy x hx, hz x hx, add_zero]
  zero_mem' := fun x _ => dotProduct_zero x
  smul_mem' := by
    intro a y hy x hx
    rw [dotProduct_smul, hy x hx, smul_zero]

lemma mem_dual {C : Submodule K (ι → K)} {y : ι → K} :
    y ∈ dual C ↔ ∀ x ∈ C, dotProduct x y = 0 := Iff.rfl

variable [Fintype K]

open scoped Classical in
noncomputable def words (C : Submodule K (ι → K)) : Finset (ι → K) :=
  C.carrier.toFinset

@[simp] lemma mem_words {C : Submodule K (ι → K)} {x : ι → K} : x ∈ words C ↔ x ∈ C :=
  by classical exact Set.mem_toFinset

lemma card_words (C : Submodule K (ι → K)) [Fintype C] :
    (words C).card = Fintype.card C := by
  classical
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => mem_words (C := C) (x := x))

variable [DecidableEq K]

/-- Homogeneous weight enumerator, with the second variable marking support. -/
noncomputable def enumerator (C : Submodule K (ι → K)) (X Y : R) : R :=
  ∑ x ∈ words C, X ^ (Fintype.card ι - hammingNorm x) * Y ^ hammingNorm x

end SymmetricTableauxAndCodingBounds.Coding
