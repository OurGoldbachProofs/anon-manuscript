module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion.MinorWall

open Finset

variable {α : Type*} [DecidableEq α]

/-- M-convex exchange on squarefree exponent vectors, represented by their supports. -/
def Exchange (B : Finset (Finset α)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ i ∈ x \ y, ∃ j ∈ y \ x,
    insert j (x.erase i) ∈ B ∧ insert i (y.erase j) ∈ B

/-- No equal-rank family on three or fewer elements can witness this failure. -/
theorem minimal [Fintype α] (hn : Fintype.card α ≤ 3) (B : Finset (Finset α))
    (h : ∀ x ∈ B, ∀ y ∈ B, x.card = y.card) : Exchange B := by
  intro x hx y hy i hi
  have hc := h x hx y hy
  have h₁ := card_union_add_card_inter x y
  have h₂ := card_sdiff_add_card_inter x y
  have h₃ := (x ∪ y).card_le_univ
  have h₅ : 1 ≤ (x \ y).card := one_le_card.mpr ⟨i, hi⟩
  have h₆ : (x \ y).card = 1 := by omega
  have h₇ : (y \ x).card = 1 := (card_sdiff_comm hc).symm.trans h₆
  obtain ⟨j, hj⟩ := card_eq_one.mp h₇
  obtain ⟨u, hu⟩ := card_eq_one.mp h₆
  have hiu : i = u := mem_singleton.mp (hu ▸ hi)
  subst u
  have hxy : ∀ a, (a ∈ x ∧ a ∉ y) ↔ a = i := fun a => by
    rw [← mem_sdiff, hu, mem_singleton]
  have hyx : ∀ a, (a ∈ y ∧ a ∉ x) ↔ a = j := fun a => by
    rw [← mem_sdiff, hj, mem_singleton]
  have hleft : insert j (x.erase i) = y := by
    ext a
    rw [mem_insert, mem_erase, ne_eq, ← hxy, ← hyx]
    tauto
  have hright : insert i (y.erase j) = x := by
    ext a
    rw [mem_insert, mem_erase, ne_eq, ← hxy, ← hyx]
    tauto
  exact ⟨j, by rw [hj]; simp, hleft.symm ▸ hy, hright.symm ▸ hx⟩

/-- The four edges are ordered 00, 01, 10, 11. In the multigraph
0—1—2 the row selects the cut and the column selects the color. -/
def rows : Finset (Finset (Fin 4)) := {{0,2}, {0,3}, {1,2}, {1,3}}

def columns : Finset (Finset (Fin 4)) := {{0,1}, {0,3}, {1,2}, {2,3}}

theorem row_partition : ∀ i j : Fin 4, {i,j} ∈ rows ↔ i.val / 2 ≠ j.val / 2 := by
  decide

theorem color_partition : ∀ i j : Fin 4, {i,j} ∈ columns ↔ i.val % 2 ≠ j.val % 2 := by
  decide

set_option synthInstance.maxSize 2048 in
theorem two_matroids :
    (rows.Nonempty ∧ (∀ x ∈ rows, x.card = 2) ∧ Exchange rows) ∧
    (columns.Nonempty ∧ (∀ x ∈ columns, x.card = 2) ∧ Exchange columns) := by
  rw [nonempty_iff_ne_empty, nonempty_iff_ne_empty]
  unfold Exchange
  constructor <;> decide

theorem common_bases : rows ∩ columns = {{0,3}, {1,2}} := by decide

theorem rainbow_obstruction : ¬Exchange (rows ∩ columns) := by
  rw [common_bases]
  intro h
  obtain ⟨j, hj, hleft, _⟩ := h {0,3} (by decide) {1,2} (by decide) 0 (by decide)
  have bad : ∀ i ∈ ({1,2} : Finset (Fin 4)) \ {0,3},
      insert i (({0,3} : Finset (Fin 4)).erase 0) ∉ ({{0,3}, {1,2}} : Finset (Finset (Fin 4))) := by
    decide
  exact bad j hj hleft

/-- Hessian of the common-basis polynomial evaluated on two vectors. -/
def crossing (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 3 + x 3 * y 0 + x 1 * y 2 + x 2 * y 1

def plus (i : Fin 4) : ℝ := if i = 0 ∨ i = 3 then 1 else 0

def minus (i : Fin 4) : ℝ := if i = 1 ∨ i = 2 then 1 else 0

theorem positive_plane (a b : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) :
    0 < crossing (fun i => a * plus i + b * minus i) (fun i => a * plus i + b * minus i) := by
  norm_num [crossing, plus, minus]
  rcases hne with ha | hb
  · nlinarith only [sq_pos_of_ne_zero ha, sq_nonneg b]
  · nlinarith only [sq_pos_of_ne_zero hb, sq_nonneg a]

theorem reverse_cauchy_fails :
    crossing (fun _ => 1) plus ^ 2 <
      crossing (fun _ => 1) (fun _ => 1) * crossing plus plus := by
  norm_num [crossing, plus]

def grid (x : Fin 4 → ℝ) : ℝ := x 0 * x 3 + x 1 * x 2

theorem grid_polarization (x y : Fin 4 → ℝ) :
    grid (x+y) - grid x - grid y = crossing x y := by
  simp only [grid, crossing, Pi.add_apply]
  ring

end LorentzianMatroidExpansion.MinorWall
