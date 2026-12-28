import CaccettaHaggkvistFlagAlgebraSystems.ChcIndReturn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

variable {V : Type} (A : V → V → Prop)

/-- A simple directed cycle. Positions are distinct up to but excluding the return. -/
def Cycle (k : ℕ) : Prop :=
  0 < k ∧ ∃ f : ℕ → V, f k = f 0 ∧
    (∀ i < k, A (f i) (f (i+1))) ∧ (∀ i j, i < j → j < k → f i ≠ f j)

/-- The zero convention is reserved for acyclic graphs. -/
noncomputable def girth : ℕ := by
  classical
  exact if h : ∃ k, Cycle A k then Nat.find h else 0

variable {A} {r k : ℕ}

theorem Cycle.short (h : Cycle A k) (hk : k ≤ r) : Short A r := by
  obtain ⟨hp,f,hf,he,_⟩ := h
  exact ⟨k,hp,hk,f,hf,he⟩

theorem Short.cycle (h : Short A r) : ∃ k ≤ r, Cycle A k := by
  classical
  let P := fun k => 0 < k ∧ k ≤ r ∧ ∃ f : ℕ → V, f k = f 0 ∧ ∀ i < k, A (f i) (f (i+1))
  have hex : ∃ k, P k := h
  obtain ⟨hp,hk,f,hf,he⟩ := Nat.find_spec hex
  refine ⟨_,hk,hp,f,hf,he,?_⟩
  intro i j hij hj eq
  apply Nat.find_min hex (show j-i < Nat.find hex by omega)
  refine ⟨by omega,by omega,fun a => f (i+a),?_,fun a ha => he (i+a) (by omega)⟩
  dsimp
  rw [Nat.add_sub_of_le hij.le,eq]

theorem girth_spec (h : ∃ k, Cycle A k) :
    Cycle A (girth A) ∧ ∀ k, Cycle A k → girth A ≤ k := by
  classical
  unfold girth
  split
  case isFalse h' => exact (h' h).elim
  exact ⟨Nat.find_spec h,fun _ => Nat.find_min' h⟩

theorem short_iff_girth : Short A r ↔ 0 < girth A ∧ girth A ≤ r := by
  classical
  constructor
  · intro h
    obtain ⟨k,hk,hc⟩ := h.cycle
    have hg := girth_spec (A := A) ⟨k,hc⟩
    exact ⟨hg.1.1,(hg.2 _ hc).trans hk⟩
  · rintro ⟨hp,hr⟩
    by_cases h : ∃ k, Cycle A k
    · exact (girth_spec h).1.short hr
    · simp [girth,h] at hp

theorem short_three_iff (ho : Oriented A) : Short A 3 ↔ Triangle A := by
  refine ⟨?_,IndTwo.triple_return le_rfl⟩
  rintro ⟨k,hk,hk',f,hf,ha⟩
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · have h : A (f 0) (f 1) := ha 0 (by decide)
    rw [hf] at h
    exact (ho.loopless _ h).elim
  · have h : A (f 1) (f 2) := ha 1 (by decide)
    rw [hf] at h
    exact (ho (ha 0 (by decide)) h).elim
  · have h : A (f 2) (f 3) := ha 2 (by decide)
    rw [hf] at h
    exact ⟨f 0, f 1, f 2, ha 0 (by decide), ha 1 (by decide),h⟩

end Chc
