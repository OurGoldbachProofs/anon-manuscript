import BostonMarkinMinimalRamificationLifting.BmrJetSize
import BostonMarkinMinimalRamificationLifting.BmrAffineSize
import BostonMarkinMinimalRamificationLifting.BmrTranslation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

-- none is tame inertia, some none is dyadic inertia.
abbrev Places (d : ℕ) := Option (Option (Fin d))

abbrev Markings (m d : ℕ) :=
  Multiplicative (Places d → ZMod 4) × Multiplicative (ZMod (2^m))

abbrev Ambient (c m d : ℕ) := Jet × Rotor c × Markings m d

def symbolAt {d : ℕ} : Places d → Jet
  | none => jetX
  | some none => jetY
  | some (some _) => 1

def motionAt (c : ℕ) {d : ℕ} : Places d → Rotor c
  | none => shift 1
  | some none => wheel c
  | some (some _) => 1

def letter (c m : ℕ) {d : ℕ} (i : Places d) : Ambient c m d :=
  (symbolAt i, motionAt c i, Multiplicative.ofAdd (Pi.single i 1),
    Multiplicative.ofAdd (if i = some none then 1 else 0))

def model (c m d : ℕ) : Subgroup (Ambient c m d) :=
  Subgroup.closure (Set.range (letter c m))

def inertia (c m : ℕ) {d : ℕ} (i : Places d) : model c m d :=
  ⟨letter c m i, Subgroup.subset_closure (Set.mem_range_self i)⟩

theorem places_card (d : ℕ) : Fintype.card (Places d) = d+2 := by
  simp [Places]

end BostonMarkinMinimalRamificationLifting

end
