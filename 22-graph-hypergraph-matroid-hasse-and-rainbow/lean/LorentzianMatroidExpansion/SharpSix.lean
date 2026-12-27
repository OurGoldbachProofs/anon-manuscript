module
public import LorentzianMatroidExpansion.SharpRayleigh

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LorentzianMatroidExpansion.Sharp

noncomputable section

/-- All triples on two classes of size three. Monochromatic triples weigh 15. -/
def six (i j k : Fin 6) : ℕ :=
  if i = j ∨ i = k ∨ j = k then 0
  else if i.val / 3 = j.val / 3 ∧ i.val / 3 = k.val / 3 then 15 else 1

def sixGraph (i j : Fin 6) : ℕ :=
  if i = j then 0 else if i.val / 3 = j.val / 3 then 18 else 4

def fiveGraph (i j : Fin 5) : ℕ :=
  if i = j then 0 else if i.val < 2 ∧ j.val < 2 then 15 else 1

def fiveDegree (i : Fin 5) : ℕ := if i.val < 2 then 18 else 4

def sixOrder (i : Fin 6) (j : Fin 5) : Fin 6 :=
  if j.val < 2 then ⟨(i.val / 3 * 3 + (i.val + j.val + 1) % 3) % 6, by omega⟩
  else ⟨((1 - i.val / 3) * 3 + j.val - 2) % 6, by omega⟩

theorem sixPure : TriangleWeights six := by
  unfold TriangleWeights
  decide +kernel

theorem sixEdges : edge six = sixGraph := by
  funext i j
  exact (by decide +kernel : ∀ a b, edge six a b = sixGraph a b) i j

theorem sixCharts (x : Fin 6) : LinkChart six x fiveGraph (sixOrder x) := by
  unfold LinkChart
  rw [sixEdges]
  revert x
  decide +kernel

theorem sixConnected (x y : Fin 6) (h : x ≠ y) : 0 < edge six x y := by
  rw [sixEdges]
  revert x y
  decide

set_option maxHeartbeats 1500000 in
theorem sixResidual (f : Fin 6 → ℝ) :
    (1/2 : ℝ) * volume (fun _ => 48) f - form sixGraph f +
        (mass (fun _ => 48) f)^2 / 576 =
      14 * (scatter (f 0) (f 1) (f 2) + scatter (f 3) (f 4) (f 5)) := by
  norm_num [form, act, mass, volume, sixGraph, scatter, Fin.sum_univ_succ]
  ring

theorem sixSecond : ExactSecond sixGraph (fun _ => 48) (1/2) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro f hf
    have h := sixResidual f
    rw [hf] at h
    linarith only [h, scatter_nonneg (f 0) (f 1) (f 2),
      scatter_nonneg (f 3) (f 4) (f 5)]
  · refine ⟨fun i => if i.val < 3 then 1 else -1, ⟨0, ?_⟩, ?_, ?_⟩
    · norm_num
    · norm_num [mass, Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> norm_num [act, sixGraph, Fin.sum_univ_succ]

set_option maxHeartbeats 1500000 in
theorem fiveResidual (f : Fin 5 → ℝ) :
    (1/3 : ℝ) * volume fiveDegree f - form fiveGraph f +
        (mass fiveDegree f)^2 / 72 =
      21/2 * (f 0 - f 1)^2 + 7/9 * scatter (f 2) (f 3) (f 4) := by
  norm_num [form, act, mass, volume, fiveGraph, fiveDegree, scatter, Fin.sum_univ_succ]
  ring

theorem fiveSecond : ExactSecond fiveGraph fiveDegree (1/3) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro f hf
    have h := fiveResidual f
    rw [hf] at h
    linarith only [h, sq_nonneg (f 0 - f 1), scatter_nonneg (f 2) (f 3) (f 4)]
  · refine ⟨fun i => if i.val < 2 then 1 else -3, ⟨0, ?_⟩, ?_, ?_⟩
    · norm_num
    · norm_num [mass, fiveDegree, Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> norm_num [act, fiveGraph, fiveDegree, Fin.sum_univ_succ]

theorem positiveEquality :
    TriangleWeights six ∧ (∀ x y, x ≠ y → 0 < edge six x y) ∧
    (∀ x, LinkChart six x fiveGraph (sixOrder x)) ∧
    ExactSecond fiveGraph fiveDegree (1/3) ∧
    ExactSecond (edge six) (fun _ => 48) ((1/3)/(1-1/3)) := by
  refine ⟨sixPure, sixConnected, sixCharts, fiveSecond, ?_⟩
  rw [sixEdges, show ((1/3)/(1-1/3) : ℝ) = 1/2 by norm_num]
  exact sixSecond

end

end LorentzianMatroidExpansion.Sharp
