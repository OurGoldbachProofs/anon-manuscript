import CaccettaHaggkvistFlagAlgebraSystems.ChcTransBoundary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Directed closed balls and the positive-length return obstruction. -/

namespace Moser

variable {V : Type} (A : V → V → Prop)

/-- A directed walk of exact length k. Repetitions are allowed. -/
def Joined (x y : V) (k : ℕ) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f k = y ∧ ∀ i < k, A (f i) (f (i+1))

/-- All closed walks through x of positive length are longer than r. -/
def NoReturn (x : V) (r : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ r → ¬ Joined A x x k

variable {A} {x y z : V} {k r : ℕ}

@[simp] theorem joined_zero : Joined A x y 0 ↔ x = y := by
  constructor
  · rintro ⟨_, h, h', _⟩
    exact h.symm.trans h'
  · rintro rfl
    exact ⟨fun _ => x, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Joined.snoc (h : Joined A x y k) (he : A y z) : Joined A x z (k+1) := by
  obtain ⟨f, h0, hk, hf⟩ := h
  refine ⟨fun i => if i ≤ k then f i else z, ?_, ?_, ?_⟩
  · simp [h0]
  · simp
  · intro i hi
    by_cases h' : i < k
    · simp only [ite_eq_left h'.le, ite_eq_left (Nat.succ_le_of_lt h')]
      exact hf i h'
    · have : i = k := by omega
      subst i
      simpa [hk] using he

theorem joined_succ : Joined A x z (k+1) ↔ ∃ y, Joined A x y k ∧ A y z := by
  constructor
  · rintro ⟨f, h0, hk, hf⟩
    refine ⟨f k, ⟨f, h0, rfl, fun i hi => hf i (by omega)⟩, ?_⟩
    rw [← hk]
    exact hf k (Nat.lt_succ_self _)
  · rintro ⟨y, h, a⟩
    exact h.snoc a

theorem noReturn_iff : (∀ x, NoReturn A x r) ↔ ¬ Short A r := by
  constructor
  · rintro h ⟨k, hk, hr, f, hf, he⟩
    exact h (f 0) k hk hr ⟨f, rfl, hf, he⟩
  · rintro h x k hk hr ⟨f, hf, hf', he⟩
    exact h ⟨k, hk, hr, f, hf'.trans hf.symm, he⟩

variable [Fintype V]

noncomputable def ball (A : V → V → Prop) (x : V) : ℕ → Finset V
  | 0 => {x}
  | k + 1 => step A (ball A x k)

theorem center_mem (A : V → V → Prop) (x : V) (k : ℕ) : x ∈ ball A x k := by
  induction k with
  | zero => exact Finset.mem_singleton_self x
  | succ k ih => exact subset_step ih

theorem mem_ball : y ∈ ball A x r ↔ ∃ k ≤ r, Joined A x y k := by
  induction r generalizing y with
  | zero => simp [ball, eq_comm]
  | succ r ih =>
    rw [ball, mem_step]
    constructor
    · rintro (h | ⟨z, hz, a⟩)
      · obtain ⟨k, hk, hj⟩ := (ih (y := y)).mp h
        exact ⟨k, by omega, hj⟩
      · obtain ⟨k, hk, hj⟩ := (ih (y := z)).mp hz
        exact ⟨k + 1, by omega, hj.snoc a⟩
    · rintro ⟨k, hk, hj⟩
      by_cases h : k ≤ r
      · exact Or.inl ((ih (y := y)).mpr ⟨k, h, hj⟩)
      · have : k = r + 1 := by omega
        subst k
        obtain ⟨z, h', a⟩ := joined_succ.mp hj
        exact Or.inr ⟨z, (ih (y := z)).mpr ⟨r, le_rfl, h'⟩, a⟩

theorem ball_mono (h : k ≤ r) : ball A x k ⊆ ball A x r := by
  intro y hy
  obtain ⟨i, hi, hj⟩ := mem_ball.mp hy
  exact mem_ball.mpr ⟨i, hi.trans h, hj⟩

end Moser

end Chc
