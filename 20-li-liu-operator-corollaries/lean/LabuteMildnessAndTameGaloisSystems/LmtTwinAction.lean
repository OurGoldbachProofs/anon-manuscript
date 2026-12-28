import LabuteMildnessAndTameGaloisSystems.LmtCoordinates
import LabuteMildnessAndTameGaloisSystems.LmtTranslationP

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

abbrev Places (d : ℕ) := Option (Option (Fin d))

abbrev Marks (p m d : ℕ) :=
  Multiplicative (Places d → ZMod p) × Multiplicative (ZMod (p^m))

abbrev Ambient (p c m d : ℕ) := Rotor p 3 × Rotor p c × Marks p m d

def shortAt (p : ℕ) {d : ℕ} : Places d → Rotor p 3
  | none => wheel p 3
  | some none => shift 1
  | some (some _) => 1

def longAt (p c : ℕ) {d : ℕ} : Places d → Rotor p c
  | none => shift 1
  | some none => wheel p c
  | some (some _) => 1

def letter (p c m : ℕ) {d : ℕ} (i : Places d) : Ambient p c m d :=
  (shortAt p i, longAt p c i, Multiplicative.ofAdd (Pi.single i 1),
    Multiplicative.ofAdd (if i = some none then 1 else 0))

def twin (p c m d : ℕ) : Subgroup (Ambient p c m d) :=
  Subgroup.closure (Set.range (letter p c m))

def inertia (p c m : ℕ) {d : ℕ} (i : Places d) : twin p c m d :=
  ⟨letter p c m i, Subgroup.subset_closure (Set.mem_range_self i)⟩

theorem places_card (d : ℕ) : Fintype.card (Places d) = d+2 := by
  simp [Places]

end LabuteMildnessAndTameGaloisSystems

end
