import OddPrimeSelmerLifting.GenusZero.MovingWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

/-- The two restriction maps have a common strict kernel.
At the new prime only the quotient dimensions can change. -/
def CommonStrict (old new width : ℕ) :=
  ∃ a b c : ℕ, old = a+b ∧ new = a+c ∧ b ≤ width ∧ c ≤ width

theorem transverse_bound {a b w : ℕ} (h : CommonStrict a b w) :
    b ≤ a+w ∧ a ≤ b+w := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  omega

theorem zero_by_parity {s : ℕ} (bound : s ≤ 1) (even : ∃ k, s = 2*k) :
    s = 0 := by obtain ⟨_,_⟩ := even; omega

/-- The cubic algebra has unit rank u. The norm costs one binary
dimension and the archimedean condition removes an additional row if
all embeddings are real and the signatures are independent. -/
theorem cubic_bound {u s units classes extra loss : ℕ}
    (virtual : s+loss+1 ≤ units+classes+extra)
    (ordinary : classes = 0) (valuations : extra = 0)
    (dirichlet : units = u+1) (signature : u ≤ loss+1) :
    s ≤ 1 := by omega

theorem parity_rank {r f rank sha : ℕ}
    (hr : r ≤ 1) (sel : f ≤ 1) (kum : f = rank+sha)
    (parity : f % 2 = r) (alt : r = 1 → FiniteShaParity sha) :
    f = r ∧ rank = r ∧ sha = 0 := by
  by_cases h : r = 1
  · obtain ⟨_,_⟩ := alt h
    omega
  · omega

/-- A separate window for Mordell--Weil rank using the twist-invariant
two-torsion. No odd primary vanishing is inferred. -/
theorem rank_window {G : Type} [Group G] {F : ℕ → G} {g : G} {good : ℕ → Prop}
    {f rank sha : ℕ → ℕ} {N X H s : ℝ} {ζ : ℂ → ℂ} {a w r : ℕ}
    (hr : r ≤ 1) (small : a+w ≤ 1)
    (change : OnClass good F g (fun p => CommonStrict a (f p) w))
    (parity : OnClass good F g (fun p => f p % 2 = r))
    (kum : ∀ p, Nat.Prime p → good p → f p = rank p+sha p)
    (alt : ∀ p, Nat.Prime p → good p → r = 1 → FiniteShaParity (sha p))
    (rh : GRH ζ) (est : ChebotarevShortWindow ζ (primeClass good F g) s N X H)
    (hX : 0 < X) (size : (4*H)^2 * Real.log (2*N*X)^4 < X) :
    (∃ p : ℕ, p.Prime ∧ primeClass good F g p ∧ X/2 < p ∧ (p : ℝ) ≤ X) ∧
    OnClass good F g (fun p => f p = r ∧ rank p = r ∧ sha p = 0) := by
  refine ⟨short_prime rh est hX size, fun p pp hp => ?_⟩
  have hi := (transverse_bound (change p pp hp)).1.trans small
  exact parity_rank hr hi (kum p pp hp.1) (parity p pp hp) (alt p pp hp.1)

theorem inert_transfer {a b : ℕ} (same : CommonStrict a b 0) : a = b := by
  have := transverse_bound same
  omega

end OddPrimeSelmerLifting.GenusZero
