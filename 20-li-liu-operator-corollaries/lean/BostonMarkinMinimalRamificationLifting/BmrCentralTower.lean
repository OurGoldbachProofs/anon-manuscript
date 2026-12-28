import BostonMarkinMinimalRamificationLifting.BmrCentralStep

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

-- A product group packages coupled rows. Corrections need only preserve the lower equations.
variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

theorem tower_solve (G : ℕ → Type) [∀ k, Group (G k)]
    (π : ∀ k, G (k+1) →* G k) (surj : ∀ k, Function.Surjective (π k))
    (hc : ∀ k, (π k).ker ≤ Subgroup.center (G (k+1)))
    (x t : ∀ k, G k) (hx : ∀ k, π k (x (k+1)) = x k) (ht : ∀ k, π k (t (k+1)) = t k)
    (d z : ∀ k, (I → ZMod p) → G (k+1)) (hd : ∀ k, gradedAction (t (k+1)) (d k))
    (hz : ∀ k a b, z k (a+b) = z k a * z k b)
    (hcover : ∀ k a, a ∈ (π k).ker → ∃ b, a = z k b)
    (A : ℕ → Matrix I I (ZMod p)) (hn : ∀ k, (A k).det ≠ 0)
    (cols : ∀ k (i : I), ⁅d k (Pi.single i 1),t (k+1)⁆ =
      z k ((A k).mulVec (Pi.single i 1)))
    (h₀ : ∃ y : G 0, y * x 0 * y⁻¹ = t 0) (n : ℕ) :
    ∃ y : G n, y * x n * y⁻¹ = t n := by
  induction n with
  | zero => exact h₀
  | succ k ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨w,hw⟩ := surj k y
    have hprev : π k w * π k (x (k+1)) * (π k w)⁻¹ = π k (t (k+1)) := by
      rw [hw,hx,ht,hy]
    obtain ⟨u,hu,_⟩ := step_central (π k) (hc k) _ _ _ hprev (d k) (z k)
      (hd k) (hz k) (hcover k) (A k) (hn k) (cols k)
    exact ⟨_,hu⟩

end BostonMarkinMinimalRamificationLifting

end
