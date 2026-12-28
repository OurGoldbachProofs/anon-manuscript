import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V : Type}

/-- Neighbors inside a specified reservoir. -/
noncomputable def rowIn (F : SimpleGraph V) (x : V) (B : Finset V) : Finset V := by
  classical
  exact B.filter (F.Adj x)

theorem rowIn_spec {F : SimpleGraph V} {x y : V} {B : Finset V} :
    y ∈ rowIn F x B ↔ y ∈ B ∧ F.Adj x y := by
  classical
  exact Finset.mem_filter

theorem rowIn_mono (F : SimpleGraph V) (x : V) {A B : Finset V} (h : A ⊆ B) :
    rowIn F x A ⊆ rowIn F x B := by
  intro y hy
  exact rowIn_spec.mpr ⟨h (rowIn_spec.mp hy).1, (rowIn_spec.mp hy).2⟩

/-- The common bound is relative to the actual size of the right hand set. -/
def SparseRows (F : SimpleGraph V) (A B : Finset V) (r : ℕ) : Prop :=
  ∀ x ∈ A, r * (rowIn F x B).card < B.card

noncomputable def badRows (F : SimpleGraph V) (S B : Finset V) (r : ℕ) : Finset V :=
  S.filter (fun x => r * (rowIn F x B).card < B.card)

theorem badRows_spec {F : SimpleGraph V} {S B : Finset V} {r : ℕ} {x : V} :
    x ∈ badRows F S B r ↔ x ∈ S ∧ r * (rowIn F x B).card < B.card :=
  Finset.mem_filter

/-- A partial labelled embedding, with independent reservoir choices per label. -/
def Respects (H : SimpleGraph U) (G : SimpleGraph V) (I : Finset U)
    (T : U → Finset V) (f : U → V) : Prop :=
  (∀ i ∈ I, f i ∈ T i) ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ H.Adj i j)

/-- A label prescribes adjacency in one of the two colors. -/
noncomputable def demand (H : SimpleGraph U) (G : SimpleGraph V) (i j : U) :
    SimpleGraph V := by
  classical
  exact if H.Adj i j then G else Gᶜ

theorem demand_cases (H : SimpleGraph U) (G : SimpleGraph V) (i j : U) :
    demand H G i j = G ∨ demand H G i j = Gᶜ := by
  classical
  unfold demand
  split <;> simp

theorem demand_spec {H : SimpleGraph U} {G : SimpleGraph V} {i j : U} {x y : V}
    (h : (demand H G i j).Adj x y) : x ≠ y ∧ (G.Adj x y ↔ H.Adj i j) := by
  classical
  unfold demand at h
  split at h
  · exact ⟨h.ne, iff_of_true h (by assumption)⟩
  · obtain ⟨hne, hn⟩ := (SimpleGraph.compl_adj _ _ _).mp h
    exact ⟨hne, iff_of_false hn (by assumption)⟩

theorem respects_insert {H : SimpleGraph U} {G : SimpleGraph V} {I : Finset U}
    {i : U} {T : U → Finset V} {x : V} {f : U → V} [DecidableEq U]
    (hi : i ∉ I) (hx : x ∈ T i)
    (hf : Respects H G I (fun j => rowIn (demand H G i j) x (T j)) f) :
    Respects H G (insert i I) T (Function.update f i x) := by
  have off : ∀ j ∈ I, j ≠ i := fun _ hj e => hi (e ▸ hj)
  constructor
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj₁
    · simpa using hx
    · rw [Function.update_of_ne (off j hj₁)]
      exact (rowIn_spec.mp (hf.1 _ hj₁)).1
  · intro j hj k hk hne
    rcases Finset.mem_insert.mp hj with rfl | hj₁ <;>
      rcases Finset.mem_insert.mp hk with rfl | hk
    · exact (hne rfl).elim
    · rw [Function.update_self, Function.update_of_ne (off k hk)]
      exact demand_spec (rowIn_spec.mp (hf.1 _ hk)).2
    · rw [Function.update_self, Function.update_of_ne (off j hj₁)]
      obtain ⟨h, e⟩ := demand_spec (rowIn_spec.mp (hf.1 _ hj₁)).2
      exact ⟨h.symm, fun t => (e.mp t.symm).symm, fun t => (e.mpr t.symm).symm⟩
    · rw [Function.update_of_ne (off j hj₁), Function.update_of_ne (off k hk)]
      exact hf.2 _ hj₁ _ hk hne

end Ehb
