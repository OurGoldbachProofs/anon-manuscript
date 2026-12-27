import ListEdgeColoringPfaffianAndBurnsideSystems.LecOffline

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Noel



abbrev Tile := Bool × Bool
abbrev Vertex := Bool ⊕ (Tile × Option Bool)
abbrev Color := Bool × Bool

def adj : Vertex → Vertex → Prop
  | .inl _, .inl _ => False
  | .inl _, .inr (_, x) => x ≠ none
  | .inr (_, x), .inl _ => x ≠ none
  | .inr (i, x), .inr (j, y) => i = j ∧ x ≠ y

instance : DecidableRel adj := by
  rintro (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) <;> unfold adj <;> infer_instance

def graph : SimpleGraph Vertex where
  Adj := adj
  symm := ⟨by
    rintro (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) h <;> first | exact h | exact ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨_, _⟩) h
    · exact h
    exact h.2 rfl⟩

theorem card_vertex : Fintype.card Vertex = 14 := by simp [Vertex, Tile]

def two : Vertex → Finset Color
  | .inl b => {(b, false), (b, true)}
  | .inr (i, _) => {(false, i.1), (true, i.2)}

theorem list_size (v : Vertex) : (two v).card = 2 := by
  rcases v with b | ⟨i, x⟩ <;> exact Finset.card_pair (by simp)

def Legal (s : Finset Vertex) (c : Vertex → Color) : Prop :=
  (∀ x ∈ s, c x ∈ two x) ∧ ∀ x ∈ s, ∀ y ∈ s, adj x y → c x ≠ c y

def tag : Vertex → Option Tile
  | .inl _ => none
  | .inr (i, _) => some i

def part (s : Finset Vertex) (t : Option Tile) : Finset Vertex :=
  s.filter (fun v => tag v = t)

theorem nine_of_part (s : Finset Vertex) (t : Option Tile)
    (h : (part s t).card ≤ 1) (hs : ∀ i, (part s i).card ≤ 2) : s.card ≤ 9 := by
  have he : ∑ i, (part s i).card = s.card := by
    unfold part
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  have hu := Finset.sum_le_sum (s := Finset.univ.erase t) (fun i _ => hs i)
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_option, show Fintype.card Tile = 4 by simp [Tile]] at hu
  rw [← he, ← Finset.sum_erase_add _ _ (Finset.mem_univ t)]
  omega

end Lec.Noel
