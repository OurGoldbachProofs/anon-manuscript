import Char2Symplectic.OddActivation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Layers

def flips (x y : ℕ) : List ℕ :=
  [1,2,4,8,16,32,64].filter fun a => (x ^^^ y) &&& a != 0

def moves (even : Bool) (x y i : ℕ) : List ℕ :=
  ((flips x y).filter fun j => !even || j != i).map fun j => x ^^^ (i ||| j)

def Exchange (even : Bool) (R : ℕ → Prop) : Prop :=
  ∀ x y i, R x → R y → i ∈ flips x y → ∃ z ∈ moves even x y i, R z

abbrev source (x : ℕ) : Prop :=
  Nat.testBit 0x289e8a4594f9e59fb6796d1461928429 x = true

def pool : List ℕ := [1,2,11,35,70,82,91,103,110,122]

def need : List ℕ := [5,17,43,60,66]

def forbidden : List ℕ := [9,27,33,39,89,101,108,120,126]

/-- Five compulsory values cannot coexist in an even exchange table
avoiding the nine indicated values. -/
theorem excluded (E : ℕ → Prop) (law : Exchange true E)
    (keep : ∀ x ∈ need, E x) (block : ∀ x ∈ forbidden, ¬E x) : False := by
  have h := law 43 66 64 (keep 43 (by decide)) (keep 66 (by decide)) (by decide)
  rw [show moves true 43 66 64 = [106,99,75] by decide] at h
  obtain ⟨z,hz,ez⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · obtain ⟨a,ha,ea⟩ := law 60 106 64 (keep 60 (by decide)) ez (by decide)
    have sub : moves true 60 106 64 ⊆ forbidden := by decide
    exact block _ (sub ha) ea
  · obtain ⟨a,ha,ea⟩ := law 5 99 32 (keep 5 (by decide)) ez (by decide)
    have sub : moves true 5 99 32 ⊆ forbidden := by decide
    exact block _ (sub ha) ea
  · obtain ⟨a,ha,ea⟩ := law 17 75 8 (keep 17 (by decide)) ez (by decide)
    have sub : moves true 17 75 8 ⊆ forbidden := by decide
    exact block _ (sub ha) ea

/-- One deletion is sound even for a larger initial pool. -/
theorem prune (S : ℕ → Prop) (law : Exchange false S) (live : ∀ z, source z → S z)
    (xs : List ℕ) (x y i : ℕ) (upper : ∀ z, S z → source z ∨ z ∈ x :: xs)
    (atY : source y) (atI : i ∈ flips x y)
    (gap : (moves false x y i).all (fun z =>
       !(Nat.testBit 0x289e8a4594f9e59fb6796d1461928429 z) && !(x :: xs).contains z)) :
    ∀ z, S z → source z ∨ z ∈ xs := by
  intro z hz
  rcases upper _ hz with h|h
  · exact Or.inl h
  rcases List.mem_cons.mp h with rfl|h
  · obtain ⟨a,ha,sa⟩ := law z y i hz (live _ atY) atI
    have no := List.all_eq_true.mp gap a ha
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem] at no
    rcases upper _ sa with h|h
    · unfold source at h
      simp [h] at no
    · simp [h] at no
  exact Or.inr h

/-- Given the exterior checks for anchors outside the pool, no proper
last enlargement can exist. Thus no number of these stages suffices. -/
theorem noLastLayer (S : ℕ → Prop) (law : Exchange false S)
    (live : ∀ z, source z → S z)
    (test : ∀ z, S z → ¬source z → z ∉ pool →
        ∃ E, Exchange true E ∧ (∀ x ∈ need, E x) ∧ (∀ x ∈ forbidden, ¬E x)) :
    ∀ z, S z → source z := by
  have h₀ : ∀ z, S z → source z ∨ z ∈ pool := by
    intro z hz
    by_cases old : source z
    · exact Or.inl old
    refine Or.inr (by_contra fun bad => ?_)
    obtain ⟨E,l,k,b⟩ := test z hz old bad
    exact excluded E l k b
  unfold pool at h₀
  have h₁ := prune S law live _ _ 24 8 h₀ (by decide) (by decide) (by decide)
  have h₂ := prune S law live _ _ 5 4 h₁ (by decide) (by decide) (by decide)
  have h₃ := prune S law live _ _ 0 2 h₂ (by decide) (by decide) (by decide)
  have h₄ := prune S law live _ _ 0 2 h₃ (by decide) (by decide) (by decide)
  have h₅ := prune S law live _ _ 0 64 h₄ (by decide) (by decide) (by decide)
  have h₆ := prune S law live _ _ 0 64 h₅ (by decide) (by decide) (by decide)
  have h₇ := prune S law live _ _ 0 2 h₆ (by decide) (by decide) (by decide)
  have h₈ := prune S law live _ _ 0 2 h₇ (by decide) (by decide) (by decide)
  have h₉ := prune S law live _ _ 0 2 h₈ (by decide) (by decide) (by decide)
  have hₐ := prune S law live _ _ 0 2 h₉ (by decide) (by decide) (by decide)
  simpa using hₐ

end Char2Symplectic.Layers
