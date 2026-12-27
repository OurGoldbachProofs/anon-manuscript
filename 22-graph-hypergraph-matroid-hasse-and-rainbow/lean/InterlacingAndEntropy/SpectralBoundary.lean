module

public import InterlacingAndEntropy.SpectralLayers

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Spectral
open Matrix Module Finset WithLp

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {A : Matrix V V ℝ}

/-! Each edge crossing between distinct levels contributes once to the
Dirichlet energy. The terminal level costs 2r-1 more per vertex. -/

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem outward_energy {d : ℕ} (hg : G.IsRegularOfDegree d) (u : V) (r : ℝ) (m : ℕ) :
    let f := radial G u r m
    d * (f ⬝ᵥ f) - f ⬝ᵥ (G.adjMatrix ℝ) *ᵥ f =
      ∑ x, ∑ y ∈ outward G u x, (f x - f y)^2 := by
  intro f
  have h := G.lapMatrix_toLinearMap₂' ℝ f
  rw [Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix, sub_mulVec, dotProduct_sub,
    G.dotProduct_mulVec_degMatrix] at h
  simp only [hg.degree_eq, mul_assoc, ← mul_sum] at h
  refine h.trans ?_
  let E : V → V → ℝ := fun x y => if y ∈ outward G u x then (f x - f y)^2 else 0
  have he (x y : V) : (if G.Adj x y then (f x - f y)^2 else 0) = E x y + E y x := by
    unfold E
    simp only [mem_outward, G.adj_comm y x]
    by_cases ha : G.Adj x y
    · rcases lt_trichotomy (level G u x) (level G u y) with hxy | hxy | hxy
      · simp [ha, hxy, hxy.not_gt]
      · have heq : f x = f y := by simp [f, radial, hxy]
        simp [heq]
      · simp [ha, hxy, hxy.not_gt, sub_sq_comm (f y) (f x)]
    · simp [ha]
  simp only [he, sum_add_distrib]
  rw [sum_comm (f := fun x y => E y x), add_self_div_two]
  simp only [E, Fintype.sum_ite_mem]

omit [DecidableEq V] in
theorem radial_edge (u : V) (r : ℝ) (m : ℕ) {x y : V} (hy : y ∈ outward G u x) :
    let f := radial G u r m
    r^2 * (f x - f y)^2 =
      (r-1)^2 * (f x * f x) + (if level G u x = m then 2*r-1 else 0) := by
  obtain ⟨hxy, hl⟩ := (mem_outward G).mp hy
  have hh := level_step G u hxy
  dsimp only [radial]
  rcases lt_trichotomy (level G u x) m with hx | hx | hx
  · rw [ite_eq_left hx.le, ite_eq_left (by omega : level G u y ≤ m),
      ite_eq_right hx.ne, show m - level G u x = m - level G u y + 1 by omega,
      pow_succ r (m - level G u y)]
    ring
  · simp only [hx, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, ite_eq_right
      (by omega : ¬level G u y ≤ m)]
    ring
  · simp [hx.not_ge, hx.ne', show ¬ level G u y ≤ m by omega]

omit [DecidableEq V] in
theorem vertex_energy (hc : G.Connected) {d : ℕ} (hg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) (u : V) {r : ℝ} (hr : r^2 = (d:ℝ) - 1) (m : ℕ) (x : V) :
    let f := radial G u r m
    ∑ y ∈ outward G u x, (f x - f y)^2 ≤
      (r-1)^2 * (f x * f x) + (if level G u x = m then 2*r-1 else 0) := by
  intro f
  let c := (r-1)^2 * (f x * f x) + (if level G u x = m then 2*r-1 else 0)
  have hp : 0 < r^2 := by
    rw [hr]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb : (#(outward G u x) : ℝ) ≤ r^2 := by
    rw [hr, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast outward_card G hc hg hd u x
  by_cases h : (outward G u x).Nonempty
  · obtain ⟨y, hy⟩ := h
    have hc0 : 0 ≤ c := (mul_nonneg hp.le (sq_nonneg _)).trans_eq (radial_edge G u r m hy)
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sum]
    calc
      _ = ∑ _ ∈ outward G u x, c := sum_congr rfl fun z hz => radial_edge G u r m hz
      _ ≤ r^2 * c := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hb hc0
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    by_cases hx : level G u x = m
    · simp only [f, radial, hx, le_refl, ↓reduceIte, Nat.sub_self, pow_zero]
      nlinarith
    · rw [ite_eq_right hx, add_zero]
      exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)

/-- Rayleigh estimate on one ball, with k=m+1 and r=√(d-1). -/
theorem radial_estimate (hc : G.Connected) {d : ℕ} (hg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) (u : V) {r : ℝ} (hr : r^2 = (d:ℝ) - 1) (hr1 : 1 ≤ r) (m : ℕ) :
    let f := radial G u r m
    (2*r - (2*r-1) / (m+1 : ℝ)) * (f ⬝ᵥ f) ≤ f ⬝ᵥ (G.adjMatrix ℝ) *ᵥ f := by
  intro f
  have hub : d * (f ⬝ᵥ f) - f ⬝ᵥ (G.adjMatrix ℝ) *ᵥ f ≤
      (r-1)^2 * (f ⬝ᵥ f) + #(layer G u m) * (2*r-1) := by
    rw [outward_energy G hg u r m]
    refine (sum_le_sum fun x _ => vertex_energy G hc hg hd u hr m x).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  have hb : (#(layer G u m) : ℝ) * (2*r-1) ≤ (2*r-1) / (m+1 : ℝ) * (f ⬝ᵥ f) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hp : 0 ≤ 2*r-1 := by linarith
    convert mul_le_mul_of_nonneg_left (layer_lower G hc hg hd u hr m) hp using 1
    ring
  linarith only [hub, hb, congrArg (fun t => t * (f ⬝ᵥ f)) hr]

end InterlacingAndEntropy.Spectral
