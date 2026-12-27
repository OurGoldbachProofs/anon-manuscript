module
public import LorentzianMatroidExpansion.SharpSix
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LorentzianMatroidExpansion.Sharp

noncomputable section

/-- Change the weight of each monochromatic triple to n+3. -/
def recolour (n t : ℕ) : ℕ := if t = 15 then n + 3 else t

def family (n : ℕ) (i j k : Fin 6) : ℕ := recolour n (six i j k)

def full (n : ℕ) (i j : Fin 6) : ℕ :=
  if i = j then 0 else if i.val / 3 = j.val / 3 then n + 6 else 4

def localGraph (n : ℕ) (i j : Fin 5) : ℕ := recolour n (fiveGraph i j)

def localDegree (n : ℕ) (i : Fin 5) : ℕ := if i.val < 2 then n + 6 else 4

theorem familyPure (n : ℕ) : TriangleWeights (family n) := by
  obtain ⟨p, q, d, pos⟩ := sixPure
  refine ⟨fun i j k => congrArg _ (p i j k), fun i j k => congrArg _ (q i j k),
    fun i j => ?_, fun i => ?_⟩
  · simp [family, d, recolour]
  · obtain ⟨j,k,h⟩ := pos i
    refine ⟨j,k,?_⟩
    unfold family recolour
    split
    · omega
    · exact h

set_option maxHeartbeats 2000000 in
theorem familyEdges (n : ℕ) : edge (family n) = full n := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [edge, family, six, recolour, full,
    Fin.sum_univ_succ] <;> ring

theorem familyConnected (n : ℕ) (x y : Fin 6) :
    0 < edge (family n) x y ↔ x ≠ y := by
  rw [familyEdges]
  unfold full
  split_ifs <;> simp_all

theorem familyChart (n : ℕ) (x : Fin 6) :
    LinkChart (family n) x (localGraph n) (sixOrder x) := by
  obtain ⟨inj, surj, adj⟩ := sixCharts x
  refine ⟨inj, fun y => ?_, fun i j => congrArg (recolour n) (adj i j)⟩
  rw [familyConnected, ← surj y]
  refine ⟨sixConnected x y, ?_⟩
  rintro h rfl
  simp [sixEdges, sixGraph] at h

set_option maxHeartbeats 2000000 in
theorem fullResidual (n : ℕ) (f : Fin 6 → ℝ) :
    n * volume (fun _ => 2*(n+12)) f - ((n:ℝ)+12) * form (full n) f +
        ((n:ℝ)+12) * 4 * (∑ i, f i)^2 =
      ((n:ℝ)+12) * (n+2) * (scatter (f 0) (f 1) (f 2) + scatter (f 3) (f 4) (f 5)) := by
  norm_num [form, act, volume, full, scatter, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 2000000 in
theorem localResidual (n : ℕ) (f : Fin 5 → ℝ) :
    2 * n * volume (localDegree n) f - 4 * (n+6 : ℝ) * form (localGraph n) f +
        (mass (localDegree n) f)^2 =
      3 * (n+6:ℝ) * (n+2) * (f 0 - f 1)^2 +
      4 * (n+2:ℝ) * scatter (f 2) (f 3) (f 4) := by
  norm_num [form, act, mass, volume, localGraph, localDegree, fiveGraph, recolour,
    scatter, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 1500000 in
theorem fullSecond (n : ℕ) : ExactSecond (full n) (fun _ => 2*(n+12)) (n/(n+12 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [full, eq_comm]
  · intro i
    constructor
    · change 0 < 2*(n+12)
      positivity
    · fin_cases i <;> norm_num [full, Fin.sum_univ_succ] <;> ring
  · intro f hf
    unfold mass at hf
    rw [← Finset.mul_sum] at hf
    have hz := (mul_eq_zero.mp hf).resolve_left (by positivity)
    have h := fullResidual n f
    rw [hz] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hn := mul_nonneg (show 0 ≤ (n+12:ℝ)*(n+2) by positivity)
      (add_nonneg (scatter_nonneg (f 0) (f 1) (f 2)) (scatter_nonneg (f 3) (f 4) (f 5)))
    linarith only [h, hn]
  · refine ⟨fun i => if i.val < 3 then 1 else -1, ⟨0, ?_⟩, ?_, ?_⟩
    · norm_num
    · norm_num [mass, Fin.sum_univ_succ]

    · intro i
      fin_cases i <;> norm_num [act, full, Fin.sum_univ_succ] <;> field_simp <;> ring

set_option maxHeartbeats 1500000 in
theorem localSecond (n : ℕ) :
    ExactSecond (localGraph n) (localDegree n) (n/(2*(n+6) : ℝ)) := by
  refine ⟨fun i j => congrArg (recolour n) (fiveSecond.1 i j), ?_, ?_, ?_⟩
  · intro i
    constructor
    · unfold localDegree
      split <;> omega
    · fin_cases i <;> norm_num [localGraph, localDegree, fiveGraph, recolour,
        Fin.sum_univ_succ]
  · intro f hf
    have h := localResidual n f
    rw [hf] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hn := mul_nonneg (show 0 ≤ 4*(n+2:ℝ) by positivity)
      (scatter_nonneg (f 2) (f 3) (f 4))
    have hm : 0 ≤ 3*(n+6:ℝ)*(n+2)*(f 0-f 1)^2 := by positivity
    linarith only [hn, hm, h]
  · refine ⟨fun i => if i.val < 2 then 6 else -((n:ℝ)+6), ⟨0, ?_⟩, ?_, ?_⟩
    · norm_num
    · norm_num [mass, localDegree, Fin.sum_univ_succ]
      ring
    · intro i
      fin_cases i <;> norm_num [act, localGraph, fiveGraph, recolour, localDegree,
        Fin.sum_univ_succ] <;> field_simp <;> ring

/-- Equality holds for the whole connected family. -/
theorem familySharp (n : ℕ) :
    let q := (n:ℝ)/(2*(n+6))
    TriangleWeights (family n) ∧
    (∀ x y, 0 < edge (family n) x y ↔ x ≠ y) ∧
    (∀ x, LinkChart (family n) x (localGraph n) (sixOrder x)) ∧
    q < 1/2 ∧ ExactSecond (localGraph n) (localDegree n) q ∧
    ExactSecond (edge (family n)) (fun _ => 2*(n+12)) (q/(1-q)) := by
  dsimp only
  refine ⟨familyPure n, familyConnected n, familyChart n, ?_, localSecond n, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · have hd : 1 - (n:ℝ)/(2*(n+6)) = (n+12:ℝ)/(2*(n+6)) := by
      field_simp
      ring
    rw [familyEdges, hd, div_div_div_cancel_right₀ (by positivity)]
    exact fullSecond n

/-- The gap is strictly smaller than 1/m at a finite connected example. -/
theorem familySmallGap (m : ℕ) (hm : 0 < m) :
    ExactSecond (edge (family (12*m))) (fun _ => 2*(12*m+12))
      ((12*m:ℝ)/(12*m+12)) ∧
    1 - (12*m:ℝ)/(12*m+12) < 1/(m:ℝ) := by
  constructor
  · rw [familyEdges]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using fullSecond (12*m)
  · have : 0 < (m:ℝ) := by positivity
    field_simp
    linarith

end

end LorentzianMatroidExpansion.Sharp
