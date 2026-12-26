import NonSplitAllGenusTwist.Coset
import NonSplitAllGenusTwist.Construction
import NonSplitAllGenusTwist.Cycles
import NonSplitAllGenusTwist.DyadicSamples
import NonSplitAllGenusTwist.Padding
import NonSplitAllGenusTwist.Descent
import NonSplitAllGenusTwist.Fiber
import NonSplitAllGenusTwist.ShortWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Old localization, the transverse local transition and a prime interval. -/
namespace NonSplitAllGenusTwist
open Module LinearMap Block Window
abbrev Coord (m : ℕ) := Fin m → F

/-- Coordinates of the two actual kernels on a common relaxed space. -/
def AtPrime (s t w : ℕ) : Prop :=
  ∃ m : ℕ, ∃ a b : Coord m →ₗ[F] Coord w, Nonempty (PT.Chart a b w) ∧
    finrank F (ker b) = s ∧ finrank F (ker a) = t

theorem small_width {s t w : ℕ} (h : AtPrime s t w) (sm : s+w ≤ 1) :
    t = s+w := by
  obtain ⟨m,a,b,⟨C⟩,rfl,rfl⟩ := h
  have law := PT.transition C
  have := PT.bounds law
  omega

theorem kummer {r rank sha : ℕ} (hr : r ≤ 1) (h : r = rank + sha)
    (even : r = 1 → Even sha) : rank = r ∧ sha = 0 := by
  simp only [Nat.even_iff] at even
  omega

variable {P I V : Type} [DecidableEq P] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module F V] [DecidableEq V]

/-- A genuine converse for the whole compatible width-zero stratum. -/
theorem width_zero_iff (L : (P → F) →ₗ[F] V) (b : V)
    (M : Finset P → Matrix I I F) (memberOf : Finset P → ℕ → Prop)
    (sel : ℕ → ℕ) (r : ℕ) (hr : r ≤ 1)
    (tags : ∀ a, (∃ q, memberOf a q) ↔ L (bits a) = b)
    (loc : ∀ a q, memberOf a q → AtPrime (nullity (M a)) (sel q) 0) :
    certified L b M r ↔ ∃ a q, memberOf a q ∧ sel q = r := by
  have eq (a : Finset P) (q : ℕ) (h : memberOf a q) : sel q = nullity (M a) := by
    obtain ⟨m,u,v,⟨C⟩,hs,ht⟩ := loc a q h
    rw [← ht,← hs]
    exact PT.zero (PT.transition C)
  rw [exact_coset L b M r hr]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨q,hq⟩ := (tags a).mpr ha
    exact ⟨a,q,hq,(eq a q hq).trans he⟩
  rintro ⟨a,q,hq,he⟩
  exact ⟨a,(tags a).mp ⟨q,hq⟩,(eq a q hq).symm.trans he⟩

/-- The class selector includes the old tags and the root conjugacy class.
Here rational two-torsion has dimension zero. The counting hypothesis
is evaluated at the selected class only. -/
theorem nonSplit_all_genus_prime_twist
    (L : (P → F) →ₗ[F] V) (b : V) (M : Finset P → Matrix I I F)
    (s w : ℕ) (small : s+w ≤ 1) (test : certified L b M s)
    (N n : ℕ) (δ : ℝ) (hd : 0 < δ) (C : Finset P → ℕ → Prop)
    (sel rank sha : ℕ → ℕ)
    (loc : ∀ a, L (bits a) = b → ∀ q, C a q → AtPrime (nullity (M a)) (sel q) w)
    (kum : ∀ q, sel q = rank q + sha q) :
    ∃ a, L (bits a) = b ∧
      (∀ q, C a q → sel q = s+w ∧ ((s+w = 1 → Even (sha q)) →
        rank q = s+w ∧ sha q = 0)) ∧
      ∀ X : ℕ, 2 ≤ X → (1000*(n:ℝ))^2 * height N X ^ 4 ≤ (X:ℝ) →
        Endpoints N n X δ (C a) →
        δ * X / (2 * Real.log (2*X:ℝ)) ≤ (interval N (C a) X).card ∧
        ∃ q ∈ interval N (C a) X, sel q = s+w := by
  obtain ⟨a,ha,hs⟩ := (exact_coset L b M s (by omega)).mp test
  have he (q : ℕ) (hq : C a q) : sel q = s+w := by
    have h := loc a ha q hq
    rw [hs] at h
    exact small_width h small
  refine ⟨a,ha,fun q hq => ⟨he q hq,kummer small ((he q hq).symm.trans (kum q))⟩,?_⟩
  intro X hx large ends
  obtain ⟨q,hq,hc⟩ := witness N n X δ (C a) hx hd large ends
  exact ⟨lower N n X δ (C a) hx hd large ends,q,hq,he q hc⟩

end NonSplitAllGenusTwist
