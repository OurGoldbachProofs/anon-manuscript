import UniversalTwoTorsion.Budget
import UniversalTwoTorsion.Diagonal
import UniversalTwoTorsion.FourierProof
import UniversalTwoTorsion.GraphReduce
import UniversalTwoTorsion.PointCountProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace UniversalTwoTorsion.Frequency

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {k C : ℕ}

theorem largeField (D : Graph.Data K k)
    (he : ∀ i, D.e i ^ 2 = D.e i) (hs : ∀ i, D.e i = 0 → D.s i = 0)
    (hW : ∀ i j, D.e i = 0 → D.e j = 0 → D.W i j = 0)
    (f : FourierEstimate D) (pc : PointCount K (2*k) C)
    (hsize : cutoff k C < Fintype.card K) : ∃ z, D.Good z := by
  by_contra h
  obtain ⟨S, ha, hlo⟩ := D.copyBound he hs hW h
  obtain ⟨n, m, hpos, heq, A, hfour⟩ := f S ha
  have hsk : S.card ≤ k := by simpa using S.card_le_univ
  have hhi := budgetBound pc hpos (by omega : n + m ≤ 2*k) A
  rw [heq] at hhi
  exact incompatible Fintype.one_lt_card hsize hsk (by omega) hlo (hfour.trans hhi)

theorem reducedBinary (pc : UniformPointCount) (f : UniformFourier)
    (D : Graph.Data (ZMod 2) k) (hs : ∀ i, D.e i = 0 → D.s i = 0)
    (hW : ∀ i j, D.e i = 0 → D.e j = 0 → D.W i j = 0) :
    ∃ z, D.Good z := by
  obtain ⟨c, hpc⟩ := pc (2*k)
  let a := cutoff k c + 1
  let F := GaloisField 2 a
  let : Fintype F := Fintype.ofFinite F
  have hp : cutoff k c < Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 a (Nat.succ_ne_zero _)]
    exact lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self)
  let g := ZMod.castHom (dvd_refl 2) F
  let U := D.lift F
  have hu (i : Fin k) : U.e i = 0 → D.e i = 0 := fun h =>
    g.injective (show g (D.e i) = g 0 by rw [map_zero]; exact h)
  have he' (i : Fin k) : U.e i ^ 2 = U.e i := by
    have ht : ∀ t : ZMod 2, t ^ 2 = t := by decide
    change (g (D.e i))^2 = g (D.e i)
    rw [← map_pow, ht]
  have hs' (i : Fin k) (hi : U.e i = 0) : U.s i = 0 := by
    change g (D.s i) = 0
    rw [hs i (hu i hi), map_zero]
  have hw' (i j : Fin k) (hi : U.e i = 0) (hj : U.e j = 0) : U.W i j = 0 := by
    change g (D.W i j) = 0
    rw [hW i j (hu i hi) (hu j hj), map_zero]
  exact Graph.binaryBaseDescent D F
    (largeField U he' hs' hw' (f F U he' hs' hw') (hpc F) hp)

theorem universalBinary (pc : UniformPointCount) (f : UniformFourier)
    (D : Graph.Data (ZMod 2) k) : ∃ z, D.Good z :=
  D.reduce fun _ _ A hs hw => reducedBinary pc f A hs hw

/-- Unconditional arbitrary-`k` binary graph theorem with both frequency inputs discharged. -/
theorem universalBinary_unconditional (D : Graph.Data (ZMod 2) k) : ∃ z, D.Good z :=
  universalBinary uniformPointCount_proved uniformFourier_proved D

/-- Explicit-dimension form of the unconditional arbitrary-`k` binary graph theorem. -/
theorem universalBinary_closed (k : ℕ) (D : Graph.Data (ZMod 2) k) : ∃ z, D.Good z :=
  universalBinary_unconditional D

#print axioms universalBinary
#print axioms universalBinary_unconditional
#print axioms universalBinary_closed
#print axioms largeField
#print axioms reducedBinary
end UniversalTwoTorsion.Frequency
