module
public import LorentzianMatroidExpansion.SharpRayleigh

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LorentzianMatroidExpansion.Sharp

noncomputable section

/-- Nearest neighbours on a cycle of length six. -/
def hexagon (i j : Fin 6) : ℕ :=
  if (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val then 1 else 0

def alternating (f : Fin 6 → ℝ) : ℝ := f 0 - f 1 + f 2 - f 3 + f 4 - f 5

def hexVector (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => 2
  | 1 => 1
  | 2 => -1
  | 3 => -2
  | 4 => -1
  | _ => 1

set_option maxHeartbeats 1500000 in
theorem hexResidual (f : Fin 6 → ℝ) :
    (1/2 : ℝ) * volume (fun _ => 2) f - form hexagon f +
      (mass (fun _ => 2) f)^2 / 24 =
      scatter (f 0 + f 3) (f 1 + f 4) (f 2 + f 5) / 3 + (alternating f)^2 / 2 := by
  norm_num [form, act, mass, volume, hexagon, scatter, alternating, Fin.sum_univ_succ]
  ring

theorem hexSecond : ExactSecond hexagon (fun _ => 2) (1/2) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro f hf
    have h := hexResidual f
    rw [hf] at h
    linarith only [h, scatter_nonneg (f 0 + f 3) (f 1 + f 4) (f 2 + f 5),
      sq_nonneg (alternating f)]
  · refine ⟨hexVector, ⟨0, ?_⟩, ?_, ?_⟩
    · norm_num [hexVector]
    · norm_num [mass, hexVector, Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> norm_num [act, hexagon, hexVector, Fin.sum_univ_succ]

/-- Positive paths joining any two vertices use at most three edges. -/
theorem hexConnected : ∀ i j : Fin 6,
    i = j ∨ 0 < hexagon i j ∨ (∃ u, 0 < hexagon i u ∧ 0 < hexagon u j) ∨
    ∃ u v, 0 < hexagon i u ∧ 0 < hexagon u v ∧ 0 < hexagon v j := by
  decide +kernel

def distSeven (x y : Fin 7) : ℕ := (y.val + 7 - x.val) % 7

/-- The two oriented triples with anchor x have offsets (1,3) or (-1,-3). -/
def anchored (x y z : Fin 7) : Bool :=
  (distSeven x y == 1 && distSeven x z == 3) ||
  (distSeven x y == 6 && distSeven x z == 4)

def torus (x y z : Fin 7) : ℕ :=
  if anchored x y z || anchored x z y || anchored y x z || anchored y z x ||
      anchored z x y || anchored z y x then 1 else 0

def neighbourOffset (j : Fin 6) : ℕ :=
  match j.val with
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 => 6
  | 4 => 4
  | _ => 5

def around (x : Fin 7) (j : Fin 6) : Fin 7 :=
  ⟨(x.val + neighbourOffset j) % 7, by omega⟩

theorem torusPure : TriangleWeights torus := by
  unfold TriangleWeights
  decide +kernel

theorem torusEdges : ∀ x y : Fin 7, edge torus x y = if x = y then 0 else 2 := by
  decide +kernel

theorem torusCharts (x : Fin 7) : LinkChart torus x hexagon (around x) := by
  unfold LinkChart
  simp_rw [torusEdges]
  revert x
  decide +kernel

end

end LorentzianMatroidExpansion.Sharp
