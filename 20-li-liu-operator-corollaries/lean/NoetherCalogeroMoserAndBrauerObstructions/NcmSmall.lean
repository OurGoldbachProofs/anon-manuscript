import NoetherCalogeroMoserAndBrauerObstructions.NcmAlternating
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Matrix
variable (k : Type*) [Field k]

theorem explicit_basis_3 :
    ∃ p : ratField k 3, altField k 3 = IntermediateField.adjoin k (Set.range
      ![moment (rootVar k 3) 0,
      p,
      moment (rootVar k 3) 1]) := by
  obtain ⟨p,h⟩ := alternating_basis k 3 (by decide)
  refine ⟨p, h.trans ?_⟩
  congr 2
  funext i
  fin_cases i <;> norm_num [orientedTuple, spectralTuple, traceList, moment, Matrix.cons_val_succ]

theorem explicit_basis_4 :
    ∃ p : ratField k 4, altField k 4 = IntermediateField.adjoin k (Set.range
      ![moment (rootVar k 4) 0,
      p,
      moment (rootVar k 4) 1,
      (spectral (rootVar k 4)).charpoly.coeff 0]) := by
  obtain ⟨p,h⟩ := alternating_basis k 4 (by decide)
  refine ⟨p, h.trans ?_⟩
  congr 2
  funext i
  fin_cases i <;> norm_num [orientedTuple, spectralTuple, traceList, moment, Matrix.cons_val_succ]

theorem explicit_basis_5 :
    ∃ p : ratField k 5, altField k 5 = IntermediateField.adjoin k (Set.range
      ![moment (rootVar k 5) 0,
      p,
      moment (rootVar k 5) 1,
      (spectral (rootVar k 5)).charpoly.coeff 1,
      moment (rootVar k 5) 2]) := by
  obtain ⟨p,h⟩ := alternating_basis k 5 (by decide)
  refine ⟨p, h.trans ?_⟩
  congr 2
  funext i
  fin_cases i <;> norm_num [orientedTuple, spectralTuple, traceList, moment, Matrix.cons_val_succ]

theorem explicit_basis_6 :
    ∃ p : ratField k 6, altField k 6 = IntermediateField.adjoin k (Set.range
      ![moment (rootVar k 6) 0,
      p,
      moment (rootVar k 6) 1,
      (spectral (rootVar k 6)).charpoly.coeff 2,
      moment (rootVar k 6) 2,
      (spectral (rootVar k 6)).charpoly.coeff 0]) := by
  obtain ⟨p,h⟩ := alternating_basis k 6 (by decide)
  refine ⟨p, h.trans ?_⟩
  congr 2
  funext i
  fin_cases i <;> norm_num [orientedTuple, spectralTuple, traceList, moment, Matrix.cons_val_succ]

theorem explicit_basis_7 :
    ∃ p : ratField k 7, altField k 7 = IntermediateField.adjoin k (Set.range
      ![moment (rootVar k 7) 0,
      p,
      moment (rootVar k 7) 1,
      (spectral (rootVar k 7)).charpoly.coeff 3,
      moment (rootVar k 7) 2,
      (spectral (rootVar k 7)).charpoly.coeff 1,
      moment (rootVar k 7) 3]) := by
  obtain ⟨p,h⟩ := alternating_basis k 7 (by decide)
  refine ⟨p, h.trans ?_⟩
  congr 2
  funext i
  fin_cases i <;> norm_num [orientedTuple, spectralTuple, traceList, moment, Matrix.cons_val_succ]

end

end NoetherCalogeroMoserAndBrauerObstructions
