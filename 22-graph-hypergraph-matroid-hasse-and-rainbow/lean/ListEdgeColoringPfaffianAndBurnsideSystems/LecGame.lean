import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Choose

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

variable {V : Type} [DecidableEq V]

def Independent (G : V → V → Prop) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ G x y

def debit (f : V → ℕ) (m : Finset V) : V → ℕ :=
  fun v => if v ∈ m then f v - 1 else f v

inductive Win (G : V → V → Prop) : Finset V → (V → ℕ) → Prop where
  | play {s : Finset V} {f : V → ℕ}
      (pos : ∀ v ∈ s, 0 < f v)
      (reply : Finset V → Finset V)
      (legal : ∀ m : Finset V, m ⊆ s → m.Nonempty →
        reply m ⊆ m ∧ Independent G (reply m))
      (step : ∀ m : Finset V, m ⊆ s → m.Nonempty →
        Win G (s \ reply m) (debit f m)) : Win G s f

theorem Win.intro {G : V → V → Prop} {s : Finset V} {f : V → ℕ}
    (pos : ∀ v ∈ s, 0 < f v)
    (step : ∀ m : Finset V, m ⊆ s → m.Nonempty →
      ∃ t ⊆ m, Independent G t ∧ Win G (s \ t) (debit f m)) : Win G s f := by
  classical
  have aux (m : Finset V) : ∃ t, m ⊆ s → m.Nonempty →
      t ⊆ m ∧ Independent G t ∧ Win G (s \ t) (debit f m) := by
    by_cases h : m ⊆ s ∧ m.Nonempty
    · obtain ⟨t, ht⟩ := step m h.1 h.2
      exact ⟨t, fun _ _ => ht⟩
    exact ⟨∅, fun a b => (h ⟨a, b⟩).elim⟩
  choose reply hr using aux
  exact .play pos reply (fun m a b => ⟨(hr m a b).1, (hr m a b).2.1⟩)
    (fun m a b => (hr m a b).2.2)

def Paintable [Fintype V] (G : V → V → Prop) (f : V → ℕ) : Prop :=
  Win G Finset.univ f

end Lec
