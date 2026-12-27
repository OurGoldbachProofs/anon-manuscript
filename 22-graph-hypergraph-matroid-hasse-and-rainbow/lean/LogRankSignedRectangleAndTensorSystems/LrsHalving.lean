import LogRankSignedRectangleAndTensorSystems.LrsResidual

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y : Type} {M : Matrix X Y ℝ} {A : Finset X} {B : Finset Y} {c P t : ℕ}

theorem double_steps (hp : 0 < P)
    (h : ∀ a ⊆ A, ∀ b ⊆ B, Shrinks M a b (P+1) P c) (k : ℕ) :
    ∀ a ⊆ A, ∀ b ⊆ B, Shrinks M a b (P+2^k) P (c+2*k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro a ha b hb
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_succ]
    have u := (ih a ha b hb).twice (fun i hi j hj => ih i (hi.trans ha) j (hj.trans hb))
    apply u.relax (by positivity)
    nlinarith only [Nat.zero_le (P * (2^k)^2)]

theorem halve_area (h : ∀ a ⊆ A, ∀ b ⊆ B, Shrinks M a b (2^t+1) (2^t) c) :
    ∀ a ⊆ A, ∀ b ⊆ B, Shrinks M a b 2 1 (c+2*t) := by
  intro a ha b hb
  exact (double_steps (by positivity) h t a ha b hb).relax (by positivity) (by omega)

theorem square_savings (h : ∀ a ⊆ A, ∀ b ⊆ B, Shrinks M a b 2 1 c) (k : ℕ) :
    ∀ a ⊆ A, ∀ b ⊆ B, Shrinks M a b (2^(2^k)) 1 (c+2*k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro a ha b hb
    have u := (ih a ha b hb).twice (fun i hi j hj => ih i (hi.trans ha) j (hj.trans hb))
    rwa [← pow_add, ← mul_two, ← pow_succ, one_mul, Nat.add_assoc, ← Nat.mul_succ] at u

theorem balanced_phase {k : ℕ}
    (size : A.card * B.card < 2^(2^k))
    (h : ∀ a ⊆ A, ∀ b ⊆ B, Shrinks M a b (2^t+1) (2^t) c) :
    Can M A B (c+2*t+2*k) := by
  obtain ⟨a,_,b,_,v,e⟩ :=
    square_savings (halve_area h) k A (Finset.Subset.refl _) B (Finset.Subset.refl _)
  have hz : a.card*b.card = 0 := by
    by_contra! hp
    have hle := Nat.mul_le_mul_left (2^(2^k)) (show 1 ≤ a.card*b.card by omega)
    rw [mul_one] at hle
    rw [one_mul] at v
    exact (not_lt.mpr (hle.trans v)) size
  apply e _ (Finset.Subset.refl _) _ (Finset.Subset.refl _)
  simp only [mul_eq_zero, Finset.card_eq_zero] at hz
  rcases hz with rfl|rfl <;> simp

end LogRankSignedRectangleAndTensorSystems
