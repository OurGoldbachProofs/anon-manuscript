import OddPrimeSelmerLifting.GenusZero.Ratio
import OddPrimeSelmerLifting.PrimeTwist

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

variable {G : Type} [Group G] {F : ℕ → G} {good : ℕ → Prop}
  {c d U C R full rank sha phiSha : ℕ → ℕ} {sign : ℕ → ℤ}
  {ζ : ℂ → ℂ} {N X H s : ℝ} {r : ℕ} {τ : ℤ} {g : G}

/-- A uniform statement about a prescribed class. Its analytic input does
not bound the moving class groups or the rank of their localization. -/
def OnClass (good : ℕ → Prop) (F : ℕ → G) (g : G) (P : ℕ → Prop) :=
  ∀ p, Nat.Prime p → primeClass good F g p → P p

theorem moving_class_iff
    (k : OnClass good F g (fun p => d p + R p = U p + C p))
    (ratio : OnClass good F g (fun p => (c p : ℤ) - d p = τ)) :
    OnClass good F g (fun p => c p + d p = r) ↔
    OnClass good F g (fun p => 2*((U p : ℤ) + C p - R p) + τ = r) := by
  unfold OnClass
  exact forall_congr' fun p => forall_congr' fun pp =>
    forall_congr' fun hp => rank_criterion (k p pp hp) (ratio p pp hp)

/-- The order of the source kernel character may exceed two.
A valuation-free upper bound and the sign of the index squeeze the dual. -/
theorem squeeze {a b m : ℕ} {v : ℤ} (bound : b ≤ m) (ratio : (a : ℤ)-b = v)
    (tight : m = 0 ∨ v = -(m : ℤ)) :
    b = m ∧ (a : ℤ) = v+m := by omega

theorem moving_short
    (k : OnClass good F g (fun p => d p + R p = U p + C p))
    (ratio : OnClass good F g (fun p => (c p : ℤ) - d p = τ))
    (bound : OnClass good F g (fun p => U p + C p ≤ R p + (if τ < 0 then r else 0)))
    (index : τ = r ∨ τ = -(r : ℤ)) (hr : r ≤ 1)
    (ct : ∀ p, Nat.Prime p → good p → CasselsTate (c p) (d p) 0 0 0 (full p))
    (kum : ∀ p, Nat.Prime p → good p → Kummer 0 (full p) (rank p) (sha p) (phiSha p))
    (par : ∀ p, Nat.Prime p → good p → r = 1 → FiniteShaParity (sha p))
    (sgn : ∀ p, Nat.Prime p → good p → SignLaw 0 0 (c p) (d p) (sign p))
    (rh : GRH ζ) (est : ChebotarevShortWindow ζ (primeClass good F g) s N X H)
    (hX : 0 < X) (size : (4*H)^2 * Real.log (2*N*X)^4 < X) :
    (∃ p : ℕ, p.Prime ∧ primeClass good F g p ∧ X/2 < p ∧ (p : ℝ) ≤ X) ∧
    OnClass good F g (fun p => c p+d p = r ∧ full p = r ∧ rank p = r ∧
      sha p = 0 ∧ phiSha p = 0 ∧ sign p = (-1 : ℤ)^r) := by
  refine ⟨short_prime rh est hX size, fun p pp hp => ?_⟩
  have eq : c p + d p = r := by
    have := bound p pp hp
    have := k p pp hp
    have := ratio p pp hp
    split_ifs at * <;> omega
  refine ⟨eq, ?_⟩
  simpa using minimal_rank (ct p pp hp.1) (kum p pp hp.1) (par p pp hp.1)
    (sgn p pp hp.1) hr (by simpa using eq)

/-- A genuinely mixed window need only avoid a small exceptional set. -/
theorem avoid {I : Type} (P bad : Finset I) (ok : I → Prop)
    (fail : ∀ p ∈ P, ¬ok p → p ∈ bad) (count : bad.card < P.card) :
    ∃ p ∈ P, ok p := by
  by_contra! e
  exact (not_le.mpr count) (Finset.card_le_card (fun p h => fail p h (e p h)))

end OddPrimeSelmerLifting.GenusZero
