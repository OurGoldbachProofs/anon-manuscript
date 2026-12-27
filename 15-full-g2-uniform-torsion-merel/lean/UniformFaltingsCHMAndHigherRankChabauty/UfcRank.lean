import UniformFaltingsCHMAndHigherRankChabauty.UfcCorrelation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

def analyticBudget (A B g d N Δ : ℕ) := A * (g*d) + B * Nat.log 2 (N * Δ ^ (2*g))

theorem viaBSD {I : Invariants} {A B : ℕ} (bsd : StrongBSD I)
    (analytic : AnalyticOrderBound I A B) : ConductorRankBound I (analyticBudget A B) := by
  intro C hg
  rw [bsd C]
  exact analytic C hg

theorem conductorCeiling {I : Invariants} {c : ℕ → ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ → ℕ}
    (dgh : DimitrovGaoHabegger I c) (hr : ConductorRankBound I R) (C : Curve)
    (hg : 2 ≤ I.genus C) (hc : 1 ≤ c (I.genus C) C.degree) :
    Finite C.Point ∧ Nat.card C.Point ≤
      c (I.genus C) C.degree ^ (1 + R (I.genus C) C.degree (I.conductor C) C.delta) := by
  exact honestCard (atMostMono (dgh C hg)
    (Nat.pow_le_pow_right hc (Nat.add_le_add_left (hr C hg) _)))

theorem explicitCeiling {I : Invariants} {c : ℕ → ℕ → ℕ} {A B : ℕ}
    (dgh : DimitrovGaoHabegger I c) (bsd : StrongBSD I) (analytic : AnalyticOrderBound I A B)
    (C : Curve) (hg : 2 ≤ I.genus C) (hc : 1 ≤ c (I.genus C) C.degree) :
    Finite C.Point ∧ Nat.card C.Point ≤ c (I.genus C) C.degree ^
      (1 + A*(I.genus C*C.degree) + B*Nat.log 2 (I.conductor C*C.delta^(2*I.genus C))) := by
  rw [add_assoc]
  exact conductorCeiling dgh (viaBSD bsd analytic) C hg hc

theorem lowRankCeiling {I : Invariants} {c : ℕ → ℕ → ℕ} (dgh : DimitrovGaoHabegger I c)
    (C : Curve) (hg : 2 ≤ I.genus C) (hc : 1 ≤ c (I.genus C) C.degree)
    {r : ℕ} (hr : I.rank C ≤ r) (hl : r < I.genus C) :
    AtMost C (c (I.genus C) C.degree ^ (1+r)) ∧
      c (I.genus C) C.degree ^ (1+r) ≤ c (I.genus C) C.degree ^ I.genus C := by
  exact ⟨atMostMono (dgh C hg) (Nat.pow_le_pow_right hc (by omega)),
    Nat.pow_le_pow_right hc (by omega)⟩

theorem threshold {c N r : ℕ} (hc : 1 < c) (hn : 1 < N) :
    c ^ (1+r) < N ↔ r < Nat.log c (N-1) := by
  change _ ↔ r + 1 ≤ Nat.log c (N-1)
  rw [Nat.le_log_iff_pow_le hc (by omega), add_comm 1 r]
  omega

theorem sharper {c R r : ℕ} (hc : 1 < c) :
    c ^ (1+r) < c ^ (1+R) ↔ r < R := by
  rw [pow_lt_pow_iff_right₀ hc]
  omega

theorem budgetMono (A B g d : ℕ) {N M Δ Γ : ℕ} (hN : N ≤ M) (hΔ : Δ ≤ Γ) :
    analyticBudget A B g d N Δ ≤ analyticBudget A B g d M Γ :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.log_mono_right
    (Nat.mul_le_mul hN (Nat.pow_le_pow_left hΔ _)))) _

end Ufc
