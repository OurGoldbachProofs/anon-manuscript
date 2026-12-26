import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.ThreeCuts

lemma even_length (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    ∃ m : ℕ, 0 < m ∧ (2*m = d ∨ 2*m = e ∨ 2*m = d+e) := by
  by_cases h : d%2 = 0
  · exact ⟨d/2, by omega, .inl (by omega)⟩
  by_cases k : e%2 = 0
  · exact ⟨e/2, by omega, .inr (.inl (by omega))⟩
  exact ⟨(d+e)/2, by omega, .inr (.inr (by omega))⟩

def Cut (S : Set ℚ) (p j : ℕ) :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, c ≠ 0 ∧ a + b = c * (p:ℚ)^j

lemma square (S : Set ℚ) (closed : ∀ a ∈ S, ∀ c ∈ S, a/c ∈ S)
    (p m : ℕ) (h : Cut S p (2*m)) :
    ∃ x ∈ S, ∃ y ∈ S, x + y = (↑(p^m) : ℚ)^2 := by
  obtain ⟨a,ha,b,hb,c,hc,ne,eq⟩ := h
  refine ⟨a/c,closed a ha c hc,b/c,closed b hb c hc,?_⟩
  rw [← add_div,eq,mul_div_cancel_left₀ _ ne,Nat.cast_pow,← pow_mul,mul_comm m]

theorem adjacent (S : Set ℚ) (closed : ∀ a ∈ S, ∀ c ∈ S, a/c ∈ S)
    (B : ℕ) (table : ∀ x ∈ S, ∀ y ∈ S, ∀ n : ℕ, Nat.Coprime n 30 →
      x + y = (n:ℚ)^2 → n ≤ B)
    (p d e : ℕ) (cp : Nat.Coprime p 30) (hp : 0 < p)
    (hd : 0 < d) (he : 0 < e)
    (a : Cut S p d) (b : Cut S p e) (c : Cut S p (d+e)) : p ≤ B := by
  obtain ⟨m,hm,h⟩ := even_length d e hd he
  have cut : Cut S p (2*m) := by
    rcases h with h|h|h
    · rwa [h]
    · rwa [h]
    · rwa [h]
  obtain ⟨x,hx,y,hy,eq⟩ := square S closed p m cut
  have bound := table x hx y hy _ (cp.pow_left m) eq
  have step : p^1 ≤ p^m := Nat.pow_le_pow_right hp hm
  rw [pow_one] at step
  exact step.trans bound

end SelmerDescent.ThreeCuts
