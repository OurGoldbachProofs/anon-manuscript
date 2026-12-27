import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Maz

/-!
An edge has its own identifier, including in the presence of parallel edges.
A star records an arbitrary ordering of the three incident edges.
Cuts are binary vertex labellings. No connectedness convention is imposed.
-/

variable {V E : Type}

/-- The local degree of a nonnegative integer edge weighting at an ordered star. -/
def degree (x : E → ℕ) (s : E × E × E) : ℕ := x s.1 + x s.2.1 + x s.2.2

def occurs (e : E) (s : E × E × E) : Prop := e = s.1 ∨ e = s.2.1 ∨ e = s.2.2

def distinct (s : E × E × E) : Prop := s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2

/-- A loopless cubic multigraph in incidence coordinates. -/
structure Graph (V E : Type) where
  left : E → V
  right : E → V
  star : V → E × E × E
  proper : ∀ e, left e ≠ right e
  distinctAt : ∀ v, distinct (star v)
  incident : ∀ v e, occurs e (star v) ↔ left e = v ∨ right e = v

/-- There is no cut whose edge set is a singleton. -/
def Bridgeless (G : Graph V E) : Prop :=
  ∀ (e : E) (f : V → Bool), (∀ k, k ≠ e → f (G.left k) = f (G.right k)) →
    f (G.left e) = f (G.right e)

/-- An unordered pair of vertices supports at most one edge. -/
def Simple (G : Graph V E) : Prop :=
  ∀ e k, (G.left e = G.left k ∧ G.right e = G.right k) ∨
    (G.left e = G.right k ∧ G.right e = G.left k) → e = k

def PM (G : Graph V E) (x : E → ℕ) : Prop := ∀ v, degree x (G.star v) = 1

theorem pm_binary {G : Graph V E} {x : E → ℕ} (h : PM G x) (e : E) : x e ≤ 1 := by
  have ht := h (G.left e)
  unfold degree at ht
  have he := (G.incident (G.left e) e).mpr (Or.inl rfl)
  rcases he with he | he | he <;> rw [he] <;> omega

/-- The support characterization also rules out a mismatch with set-valued matchings. -/
theorem pm_unique {G : Graph V E} {x : E → ℕ} (h : PM G x) (v : V) :
    ∃! e, (G.left e = v ∨ G.right e = v) ∧ x e = 1 := by
  simp only [← G.incident, occurs]
  have hs := h v
  unfold degree at hs
  generalize (G.star v) = s at *
  rcases s with ⟨a, b, c⟩
  change x a + x b + x c = 1 at hs
  have hor : x a = 1 ∨ x b = 1 ∨ x c = 1 := by omega
  rcases hor with h₁ | h₂ | h₃
  · refine ⟨a, ⟨Or.inl rfl, h₁⟩, ?_⟩
    rintro e ⟨(rfl | rfl | rfl), he⟩ <;> first | rfl | omega
  · refine ⟨b, ⟨Or.inr (Or.inl rfl), h₂⟩, ?_⟩
    rintro e ⟨(rfl | rfl | rfl), he⟩ <;> first | rfl | omega
  · refine ⟨c, ⟨Or.inr (Or.inr rfl), h₃⟩, ?_⟩
    rintro e ⟨(rfl | rfl | rfl), he⟩ <;> first | rfl | omega

def four (m : Fin 4 → E → ℕ) (e : E) : ℕ := m 0 e + m 1 e + m 2 e + m 3 e

def five (m : Fin 5 → E → ℕ) (e : E) : ℕ :=
  m 0 e + m 1 e + m 2 e + m 3 e + m 4 e

def six (m : Fin 6 → E → ℕ) (e : E) : ℕ :=
  m 0 e + m 1 e + m 2 e + m 3 e + m 4 e + m 5 e

def FourCover (G : Graph V E) : Prop :=
  ∃ m, (∀ i, PM G (m i)) ∧ ∀ e, 1 ≤ four m e

def FiveCover (G : Graph V E) : Prop :=
  ∃ m, (∀ i, PM G (m i)) ∧ ∀ e, 1 ≤ five m e

def BF (G : Graph V E) : Prop :=
  ∃ m, (∀ i, PM G (m i)) ∧ ∀ e, six m e = 2

theorem degree_five (m : Fin 5 → E → ℕ) (s : E × E × E) :
    degree (five m) s = five (fun i => degree (m i)) s := by
  simp only [degree, five]
  omega

theorem bf_to_five {G : Graph V E} (h : BF G) : FiveCover G := by
  obtain ⟨m, hm, ht⟩ := h
  refine ⟨fun i => m i.castSucc, fun i => hm i.castSucc, fun e => ?_⟩
  change 1 ≤ m 0 e + m 1 e + m 2 e + m 3 e + m 4 e
  have he := ht e
  unfold six at he
  have hb := pm_binary (hm 5) e
  omega

/-- A five-cover extends without changing any member exactly in the absence
of a triply covered edge. -/
theorem complete_five {G : Graph V E} (m : Fin 5 → E → ℕ)
    (hm : ∀ i, PM G (m i)) (h₂ : ∀ e, five m e ≤ 2) :
    BF G := by
  let x := fun e => 2 - five m e
  have hx : PM G x := by
    intro v
    have hv := degree_five m (G.star v)
    have hs : degree (five m) (G.star v) = 5 := by
      rw [hv]
      unfold five
      simp only [show ∀ i, degree (m i) (G.star v) = 1 from fun i => hm i v]
    have ha := h₂ (G.star v).1
    have hb := h₂ (G.star v).2.1
    have hc := h₂ (G.star v).2.2
    unfold degree at hs ⊢
    unfold x
    omega
  refine ⟨![m 0, m 1, m 2, m 3, m 4, x], ?_, fun e => ?_⟩
  · intro i
    fin_cases i
    · exact hm 0
    · exact hm 1
    · exact hm 2
    · exact hm 3
    · exact hm 4
    · exact hx
  · change five m e + (2 - five m e) = 2
    exact Nat.add_sub_of_le (h₂ e)

end Bfm.Maz
