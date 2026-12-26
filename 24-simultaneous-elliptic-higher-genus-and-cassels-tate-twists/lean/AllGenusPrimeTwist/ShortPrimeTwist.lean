import AllGenusPrimeTwist.ShortWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Arithmetic interface and finite-window theorem. All geometric inputs are
local conditions on a subspace of old and new square classes. -/
namespace AllGenusPrimeTwist.Twist
open AllGenusPrimeTwist.Local AllGenusPrimeTwist.Window AllGenusPrimeTwist.Block
open Module
variable {m g : ℕ}

abbrev Old (g m : ℕ) := Index g m → F
abbrev Fresh (g : ℕ) := Fin (2*g) → F

/-- Local conditions after all good unramified primes have been removed.
The rank formula uses the dimension of the subgroup killed by two. -/
structure Arithmetic (M : Model g m) (N : ℕ) (p : Fin m → ℕ) where
  sel : Tag m → ℕ → Submodule F (Old g m × Fresh g)
  rank : ℤ → ℕ
  sha : ℤ → ℕ
  residue : Tag m → ℕ → Old g m → Fresh g
  pairing : Fresh g → Fresh g → F
  perfect : ∀ u, (∀ v, pairing u v = 0) → u = 0
  localTest : ∀ a q, inClass N p a q → ∀ x,
    (x,0) ∈ sel a q ↔ (matrix M a).mulVec x = 0 ∧ residue a q x = 0
  reciprocity : ∀ a q, inClass N p a q → ∀ x, (matrix M a).mulVec x = 0 →
    ∀ v, pairing (residue a q x) v = 0
  torsion : ∀ a q, inClass N p a q → ∀ y, ∃ x, (x,y) ∈ sel a q
  kummer : ∀ a q, inClass N p a q →
    finrank F (sel a q) = 2*g + rank (signed a q) + sha (signed a q)

variable {M : Model g m} {N : ℕ} {p : Fin m → ℕ}

theorem dimension (A : Arithmetic M N p) (a : Tag m) (q : ℕ) (hq : inClass N p a q) :
    finrank F (A.sel a q) = 2*g + nullity (matrix M a) := by
  simpa using Bridge.from_local A.pairing A.perfect (A.sel a q) (matrix M a)
    (A.residue a q) (A.localTest a q hq) (A.reciprocity a q hq) (A.torsion a q hq)

theorem accounting (A : Arithmetic M N p) (a : Tag m) (q : ℕ) (hq : inClass N p a q) :
    A.rank (signed a q) + A.sha (signed a q) = nullity (matrix M a) := by
  have h := A.kummer a q hq
  rw [dimension A _ _ hq] at h
  omega

theorem rank_zero (A : Arithmetic M N p) (a : Tag m) (q : ℕ) (hq : inClass N p a q)
    (h : finrank F (A.sel a q) = 2*g) :
    A.rank (signed a q) = 0 ∧ A.sha (signed a q) = 0 := by
  have := A.kummer a q hq
  omega

theorem rank_one (A : Arithmetic M N p) (a : Tag m) (q : ℕ) (hq : inClass N p a q)
    (h : finrank F (A.sel a q) = 2*g+1) (he : Even (A.sha (signed a q))) :
    A.rank (signed a q) = 1 ∧ A.sha (signed a q) = 0 := by
  obtain ⟨n,hn⟩ := he
  have := A.kummer a q hq
  omega

theorem master (A : Arithmetic M N p) (r : ℕ) (hr : r ≤ 1)
    (hc : certified M r) :
    ∃ a : Tag m,
      (∀ q, inClass N p a q → finrank F (A.sel a q) = 2*g+r ∧
        ((r = 1 → Even (A.sha (signed a q))) →
          A.rank (signed a q) = r ∧ A.sha (signed a q) = 0)) ∧
      ∀ X : ℕ, 1 ≤ N → 2 ≤ X →
        576 * (4:ℝ)^m * height N X ^ 4 ≤ (X:ℝ) → Chebotarev N p X →
        (X:ℝ) / (8 * 2^m * Real.log (2*X : ℝ)) ≤ (interval N p a X).card := by
  obtain ⟨a,ha⟩ := (exact_test M r hr).mp hc
  refine ⟨a, fun q hq => ?_, fun X hn hx ht h => estimate N p X hn hx ht h a⟩
  have h := dimension A a q hq
  rw [ha] at h
  refine ⟨h, fun he => ?_⟩
  interval_cases r
  · exact rank_zero A a q hq h
  exact rank_one A a q hq h (he rfl)

theorem necessity (A : Arithmetic M N p) (r : ℕ) (hr : r ≤ 1)
    (a : Tag m) (q : ℕ) (hq : inClass N p a q)
    (hs : finrank F (A.sel a q) = 2*g+r) : certified M r := by
  rw [dimension A a q hq] at hs
  exact (exact_test M r hr).mpr ⟨a,Nat.add_left_cancel hs⟩

end AllGenusPrimeTwist.Twist
