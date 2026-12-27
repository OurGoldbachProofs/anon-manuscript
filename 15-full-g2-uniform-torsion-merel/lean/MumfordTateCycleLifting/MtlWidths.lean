module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

/-- Bourbaki nodes numbered from one. Small-rank coincidences may instead
be read using A1, B2 = C2 and A3 = D3. -/
inductive Diagram where
  | A | B | C | D | E6 | E7 | E8 | F4 | G2
  deriving DecidableEq

def GoodRank (t : Diagram) (r : ℕ) : Prop :=
  match t with
  | .A => 1 ≤ r
  | .B | .C => 2 ≤ r
  | .D => 4 ≤ r
  | .E6 => r = 6
  | .E7 => r = 7
  | .E8 => r = 8
  | .F4 => r = 4
  | .G2 => r = 2

def exceptionalWidths (t : Diagram) : List (List ℕ) :=
  match t with
  | .G2 => [[4,2],[6,4]]
  | .F4 => [[4,6,8,4],[6,12,16,8],[4,8,12,6],[2,4,6,4]]
  | .E6 => [[2,2,3,4,3,2],[2,4,4,6,4,2],[3,4,6,8,6,3],
    [4,6,8,12,8,4],[3,4,6,8,6,3],[2,2,3,4,3,2]]
  | .E7 => [[4,4,6,8,6,4,2],[4,7,8,12,9,6,3],[6,8,12,16,12,8,4],
    [8,12,16,24,18,12,6],[6,9,12,18,15,10,5],[4,6,8,12,10,8,4],[2,3,4,6,5,4,3]]
  | .E8 => [[8,10,14,20,16,12,8,4],[10,16,20,30,24,18,12,6],
    [14,20,28,40,32,24,16,8],[20,30,40,60,48,36,24,12],[16,24,32,48,40,30,20,10],
    [12,18,24,36,30,24,16,8],[8,12,16,24,20,16,12,6],[4,6,8,12,10,8,6,4]]
  | _ => []

/-- Pairing of the highest minus lowest weight with the fundamental
coweight. The input formula is the inverse Cartan table with opposition. -/
def width (t : Diagram) (r i j : ℕ) : ℕ :=
  match t with
  | .A => min (min i j) (min (r + 1 - i) (r + 1 - j))
  | .B => if i = r then j else 2 * min i j
  | .C => if j = r then i else 2 * min i j
  | .D => if i + 1 < r then (if j + 1 < r then 2 * min i j else i)
          else if j + 1 < r then j
          else if r % 2 = 0 ∧ i ≠ j then r / 2 - 1 else r / 2
  | t => (((exceptionalWidths t)[i-1]?.getD [])[j-1]?).getD 0

def Allowed (t : Diagram) (r i j : ℕ) : Prop :=
  match t with
  | .A => i = 1 ∨ i = r ∨ j = 1 ∨ j = r
  | .B => i = r ∧ j = 1
  | .C => i = 1 ∧ j = r
  | .D => (i = 1 ∧ r ≤ j+1) ∨ (j = 1 ∧ r ≤ i+1) ∨
      (r = 4 ∧ 3 ≤ i ∧ 3 ≤ j ∧ i ≠ j)
  | _ => False

/-- Classified pairs of fundamental nodes, including both orientations
of triality at D4. -/
theorem fundamental_width (t : Diagram) {r i j : ℕ} (hr : GoodRank t r)
    (hi : i ∈ Set.Icc 1 r) (hj : j ∈ Set.Icc 1 r) :
    0 < width t r i j ∧ (width t r i j = 1 ↔ Allowed t r i j) := by
  rw [Set.mem_Icc] at hi hj
  cases t <;> simp only [GoodRank, width, Allowed] at *
  · omega
  · split <;> omega
  · split <;> omega
  · split_ifs <;> omega
  all_goals
    subst r
    obtain ⟨_, _⟩ := hi
    obtain ⟨_, _⟩ := hj
    interval_cases i <;> interval_cases j <;> decide

/-- Repeated entries in either list are Dynkin coefficients. -/
def totalWidth (t : Diagram) (r : ℕ) (u v : List ℕ) : ℕ :=
  (u.map fun i => (v.map (width t r i)).sum).sum

theorem rows_lower (t : Diagram) {r i : ℕ} (hr : GoodRank t r)
    (hi : i ∈ Set.Icc 1 r) (v : List ℕ) (hv : ∀ j ∈ v, j ∈ Set.Icc 1 r) :
    v.length ≤ (v.map (width t r i)).sum := by
  induction v with
  | nil => simp
  | cons j v ih =>
    have hp := (fundamental_width t hr hi (hv j (by simp))).1
    have h := ih fun k hk => hv k (List.mem_cons_of_mem _ hk)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem rectangle_lower (t : Diagram) {r : ℕ} (hr : GoodRank t r)
    (u v : List ℕ) (hu : ∀ i ∈ u, i ∈ Set.Icc 1 r) (hv : ∀ j ∈ v, j ∈ Set.Icc 1 r) :
    u.length * v.length ≤ totalWidth t r u v := by
  induction u with
  | nil => simp
  | cons i u ih =>
    have hp := rows_lower t hr (hu i (by simp)) v hv
    have h := ih fun k hk => hu k (List.mem_cons_of_mem _ hk)
    simp only [List.length_cons, Nat.add_mul, one_mul, totalWidth, List.map_cons,
      List.sum_cons] at h ⊢
    omega

theorem singleton_of_length {u : List ℕ} (h : u.length = 1) : ∃ i, u = [i] := by
  cases u with
  | nil => simp at h
  | cons i u =>
    have : u = [] := by simpa using h
    exact ⟨i, by rw [this]⟩

theorem classify_width_one (t : Diagram) {r : ℕ} (hr : GoodRank t r)
    (u v : List ℕ) (hu : ∀ i ∈ u, i ∈ Set.Icc 1 r) (hv : ∀ j ∈ v, j ∈ Set.Icc 1 r)
    (hu0 : u ≠ []) (hv0 : v ≠ []) :
    totalWidth t r u v ≤ 1 ↔ ∃ i j, u = [i] ∧ v = [j] ∧ Allowed t r i j := by
  constructor
  · intro h
    have hb := (rectangle_lower t hr u v hu hv).trans h
    have hp := List.length_pos_iff.mpr hu0
    have hq := List.length_pos_iff.mpr hv0
    have ha := Nat.le_mul_of_pos_right u.length hq
    have hc := Nat.le_mul_of_pos_left v.length hp
    obtain ⟨i, rfl⟩ := singleton_of_length (u := u) (by omega)
    obtain ⟨j, rfl⟩ := singleton_of_length (u := v) (by omega)
    obtain ⟨hl, he⟩ := fundamental_width t hr (hu i (by simp)) (hv j (by simp))
    simp [totalWidth] at h
    exact ⟨i, j, rfl, rfl, he.mp (by omega)⟩
  · rintro ⟨i, j, rfl, rfl, h⟩
    have h1 := (fundamental_width t hr (hu i (by simp)) (hv j (by simp))).2.mpr h
    simp [totalWidth, h1]

/-- A cocharacter cannot have positive width on two tensor factors. -/
theorem tensor_exclusive {a b c d : ℤ} (ha : a < b) (hc : c < d)
    (lo : 0 ≤ a + c) (hi : b + d ≤ 1) : False := by omega

end MumfordTateCycleLifting
