module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Hooks

open Finset YoungDiagram

variable {D : YoungDiagram} {i j u v : ℕ}

def moves (D : YoungDiagram) (i j : ℕ) : ℕ :=
  D.colLen j - (i+1) + (D.rowLen i - (j+1))

def corners (D : YoungDiagram) :=
  D.cells.filter fun x => moves D x.1 x.2 = 0

lemma corner_iff :
    (u,v) ∈ corners D ↔ (u,v) ∈ D ∧ D.colLen v = u+1 ∧ D.rowLen u = v+1 := by
  rw [corners, Finset.mem_filter, mem_cells]
  simp only [moves]
  refine and_congr_right fun h => ?_
  have := mem_iff_lt_colLen.mp h
  have := mem_iff_lt_rowLen.mp h
  omega

lemma corner_max (hc : (u,v) ∈ corners D) (h : (i,j) ∈ D) (a : u ≤ i) (b : v ≤ j) :
    i = u ∧ j = v := by
  obtain ⟨_, c, r⟩ := corner_iff.mp hc
  have g := mem_iff_lt_colLen.mp (D.up_left_mem le_rfl b h)
  have f := mem_iff_lt_rowLen.mp (D.up_left_mem a le_rfl h)
  omega

def ratio (n : ℕ) : ℚ := 1 + 1 / (n : ℚ)

/-- Factor in one coordinate of the conditional probability of reaching the corner. -/
def axis (f : ℕ → ℕ) (u i : ℕ) : ℚ :=
  if i < u then (∏ t ∈ Ico (i+1) u, ratio (f t)) / f i
  else if i = u then 1 else 0

lemma axis_last (f : ℕ → ℕ) (u : ℕ) : axis f u u = 1 := by simp [axis]

lemma axis_zero (f : ℕ → ℕ) (h : u < i) : axis f u i = 0 := by
  simp [axis, not_lt.mpr h.le, h.ne']

lemma axis_total (f : ℕ → ℕ) (h : i ≤ u) :
    ∑ t ∈ Ico i (u+1), axis f u t = ∏ t ∈ Ico i u, ratio (f t) := by
  induction h using Nat.decreasingInduction with
  | self => simp [axis_last]
  | of_succ i hi ih =>
    rw [sum_eq_sum_Ico_succ_bot (by omega : i < u+1), ih, prod_eq_prod_Ico_succ_bot hi,
      axis, ite_eq_left hi, ratio]
    ring

lemma axis_step (f : ℕ → ℕ) (hp : ∀ t < u, 0 < f t) (hz : f u = 0)
    {l : ℕ} (h : u < l) :
    ∑ t ∈ Ico (i+1) l, axis f u t = f i * axis f u i := by
  have sub : Ico (i+1) (u+1) ⊆ Ico (i+1) l := Ico_subset_Ico le_rfl h
  rw [← sum_subset sub (f := axis f u) (by
    intro t ht hn
    simp only [mem_Ico] at ht hn
    exact axis_zero _ (by omega))]
  rcases lt_trichotomy i u with g|rfl|g
  · rw [axis_total f (show i+1 ≤ u from g), axis, ite_eq_left g]
    have hne : (f i : ℚ) ≠ 0 := by exact_mod_cast (hp i g).ne'
    field_simp
  · simp [hz]
  · simp [Ico_eq_empty_of_le (by omega : u+1 ≤ i+1), axis_zero f g]

def vert (D : YoungDiagram) (v i : ℕ) := moves D i v
def horiz (D : YoungDiagram) (u j : ℕ) := moves D u j

def probability (D : YoungDiagram) (i j : ℕ) (c : ℕ × ℕ) : ℚ :=
  axis (vert D c.2) c.1 i * axis (horiz D c.1) c.2 j

lemma split_moves (hc : (u,v) ∈ corners D) (hi : i ≤ u) (hj : j ≤ v) :
    moves D i j = vert D v i + horiz D u j := by
  obtain ⟨h,c,r⟩ := corner_iff.mp hc
  have := mem_iff_lt_colLen.mp (D.up_left_mem le_rfl hj h)
  have := mem_iff_lt_rowLen.mp (D.up_left_mem hi le_rfl h)
  unfold vert horiz moves
  omega

lemma vert_step (hc : (u,v) ∈ corners D) (hj : j ≤ v) :
    ∑ t ∈ Ico (i+1) (D.colLen j), axis (vert D v) u t =
      vert D v i * axis (vert D v) u i := by
  obtain ⟨h,c,_⟩ := corner_iff.mp hc
  exact axis_step (vert D v) (u := u) (fun t ht => by unfold vert moves; omega)
    (mem_filter.mp hc).2 (mem_iff_lt_colLen.mp (D.up_left_mem le_rfl hj h))

lemma horiz_step (hc : (u,v) ∈ corners D) (hi : i ≤ u) :
    ∑ t ∈ Ico (j+1) (D.rowLen i), axis (horiz D u) v t =
      horiz D u j * axis (horiz D u) v j := by
  obtain ⟨h,_,r⟩ := corner_iff.mp hc
  exact axis_step (horiz D u) (u := v) (fun t ht => by unfold horiz moves; omega)
    (mem_filter.mp hc).2 (mem_iff_lt_rowLen.mp (D.up_left_mem hi le_rfl h))

theorem walk_recursion (hc : (u,v) ∈ corners D) (i j : ℕ) :
    (moves D i j : ℚ) * probability D i j (u,v) =
      (∑ t ∈ Ico (i+1) (D.colLen j), probability D t j (u,v)) +
      (∑ t ∈ Ico (j+1) (D.rowLen i), probability D i t (u,v)) := by
  simp only [probability, ← sum_mul, ← mul_sum]
  by_cases hi : i ≤ u
  · by_cases hj : j ≤ v
    · rw [vert_step hc hj, horiz_step hc hi, split_moves hc hi hj, Nat.cast_add]
      ring
    · rw [horiz_step hc hi, axis_zero _ (lt_of_not_ge hj)]
      ring
  · by_cases hj : j ≤ v
    · rw [vert_step hc hj, axis_zero _ (lt_of_not_ge hi)]
      ring
    · rw [axis_zero _ (lt_of_not_ge hi), axis_zero _ (lt_of_not_ge hj)]
      ring

lemma terminal (h : (i,j) ∈ corners D) (hc : (u,v) ∈ corners D) :
    probability D i j (u,v) = if (i,j) = (u,v) then 1 else 0 := by
  by_cases hi : i ≤ u
  · by_cases hj : j ≤ v
    · obtain ⟨rfl,rfl⟩ := corner_max h (corner_iff.mp hc).1 hi hj
      simp [probability, axis_last]
    · simp [probability, axis_zero _ (lt_of_not_ge hj), ne_of_not_le hj]
  · simp [probability, axis_zero _ (lt_of_not_ge hi), ne_of_not_le hi]

end SymmetricTableauxAndCodingBounds.Hooks
