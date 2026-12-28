import NoetherCalogeroMoserAndBrauerObstructions.NcmLax
import NoetherCalogeroMoserAndBrauerObstructions.NcmPlaces
import NoetherCalogeroMoserAndBrauerObstructions.NcmRatios

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open MvPolynomial Matrix
variable (k : Type*) [Field k] (n : ℕ)

def limitMatrix : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => if j < i then -1 else 0

theorem regular_spectral (i j : Fin n) :
    (spectral (rootVar k n) i j, limitMatrix k n i j) ∈ regularPairs (stepRatio k n) k := by
  rw [spectral_entry, limitMatrix, of_apply]
  have hi := rootVar_ne_zero k n i
  have hj := rootVar_ne_zero k n j
  rcases lt_trichotomy i j with e|e|e
  · obtain ⟨p, hp, he⟩ := ratio_monomial k n i j e
    have hn := sub_ne_zero.mpr ((rootVar_injective k n).ne e.ne)
    refine ⟨p,1-p, by simp [hp], ?_, by simp [hp, not_lt.mpr e.le]⟩
    simp only [map_sub, map_one, he]
    field_simp
  · subst j
    simp
    exact (regularPairs ..).zero_mem
  · obtain ⟨p, hp, he⟩ := ratio_monomial k n j i e
    have hn := sub_ne_zero.mpr ((rootVar_injective k n).ne e.ne')
    refine ⟨1,p-1, by simp [hp], ?_, by simp [hp,e]⟩
    simp only [map_sub, map_one, he]
    field_simp

def familyMatrix : Matrix (Fin n) (Fin n) (regularPairs (stepRatio k n) k) :=
  Matrix.of fun i j => ⟨_, regular_spectral k n i j⟩

theorem generic_family : (familyMatrix k n).map (genericValue (stepRatio k n) (k := k)) =
    spectral (rootVar k n) := rfl

theorem special_family : (familyMatrix k n).map (specialValue (stepRatio k n) (k := k)) =
    limitMatrix k n := rfl

end

end NoetherCalogeroMoserAndBrauerObstructions
