import NoetherCalogeroMoserAndBrauerObstructions.NcmSeparation
import Mathlib.RingTheory.Polynomial.Resultant.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix Polynomial
variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

noncomputable def separationTest (A : Matrix ι ι R) : R :=
  Polynomial.resultant A.charpoly (A-1).charpoly (Fintype.card ι) (Fintype.card ι)

theorem separation_map (A : Matrix ι ι R) (f : R →+* S) :
    f (separationTest A) = separationTest (A.map f) := by
  rw [separationTest, ← resultant_map_map, ← charpoly_map, ← charpoly_map,
    Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f), separationTest]

theorem separated_iff {K : Type*} [Field K] (A : Matrix ι ι K) :
    separationTest A ≠ 0 ↔ IsCoprime A.charpoly (A-1).charpoly := by
  have h := Polynomial.resultant_eq_zero_iff (f := A.charpoly) (g := (A-1).charpoly)
  simpa only [charpoly_natDegree_eq_dim, A.charpoly_monic.ne_zero, not_false_eq_true, true_or, true_and,
    not_not, separationTest, ne_eq] using not_congr h

end NoetherCalogeroMoserAndBrauerObstructions
