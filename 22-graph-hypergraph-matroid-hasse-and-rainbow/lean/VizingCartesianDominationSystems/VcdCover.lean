import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V : Type*} (G : SimpleGraph V)

def Near (x y : V) : Prop := x = y ∨ G.Adj x y

theorem near_self (x : V) : Near G x x := Or.inl rfl

theorem turn {x y : V} (h : Near G x y) : Near G y x :=
  h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

def Hits (D : Finset V) (x : V) : Prop := ∃ y ∈ D, Near G x y

def Covers (S D : Finset V) : Prop := ∀ x ∈ S, Hits G D x

theorem hits_self {S : Finset V} {x : V} (hx : x ∈ S) : Hits G S x :=
  ⟨x, hx, near_self G x⟩

theorem enlarge {S T : Finset V} (hst : S ⊆ T) {x : V} (h : Hits G S x) :
    Hits G T x := by
  obtain ⟨y, hy, he⟩ := h
  exact ⟨y, hst hy, he⟩

theorem cover_exists (S : Finset V) : ∃ n, ∃ D : Finset V, D.card = n ∧ Covers G S D :=
  ⟨S.card, S, rfl, fun _ hx => hits_self G hx⟩

noncomputable def cost (S : Finset V) : ℕ := by
  classical
  exact Nat.find (cover_exists G S)

theorem optimal (S : Finset V) : ∃ D : Finset V, D.card = cost G S ∧ Covers G S D := by
  classical
  exact Nat.find_spec (cover_exists G S)

theorem cost_le {S D : Finset V} (h : Covers G S D) : cost G S ≤ D.card := by
  classical
  exact Nat.find_min' (cover_exists G S) ⟨D, rfl, h⟩

theorem cost_card (S : Finset V) : cost G S ≤ S.card :=
  cost_le G fun _ hx => hits_self G hx

theorem cost_mono {S T : Finset V} (hst : S ⊆ T) : cost G S ≤ cost G T := by
  obtain ⟨D, hd, hc⟩ := optimal G T
  exact hd ▸ cost_le G (D := D) (S := S) (fun x hx => hc x (hst hx))

theorem supplement {S T D : Finset V}
    (h : ∀ x ∈ S, Hits G D x ∨ x ∈ T) : cost G S ≤ D.card + cost G T := by
  classical
  obtain ⟨A, ha, hc⟩ := optimal G T
  rw [← ha]
  refine (cost_le G (D := D ∪ A) ?_).trans (Finset.card_union_le D A)
  intro x hx
  exact (h x hx).elim (enlarge G Finset.subset_union_left)
    (fun ht => enlarge G Finset.subset_union_right (hc x ht))

variable [Fintype V]

noncomputable def gamma : ℕ := cost G Finset.univ

def Dominates (D : Finset V) : Prop := ∀ x, Hits G D x

theorem minimumSet : ∃ D : Finset V, D.card = gamma G ∧ Dominates G D := by
  obtain ⟨D, hd, hc⟩ := optimal G Finset.univ
  exact ⟨D, hd, fun x => hc x (Finset.mem_univ x)⟩

theorem gamma_le {D : Finset V} (h : Dominates G D) : gamma G ≤ D.card :=
  cost_le G fun x _ => h x

theorem gamma_pos [Nonempty V] : 0 < gamma G := by
  obtain ⟨D, he, hD⟩ := minimumSet G
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨z, hz, _⟩ := hD x
  exact he ▸ Finset.card_pos.mpr ⟨z, hz⟩

end VizingCartesianDominationSystems
