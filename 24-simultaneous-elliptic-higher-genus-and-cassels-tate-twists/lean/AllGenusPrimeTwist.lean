import AllGenusPrimeTwist.PrimeClasses
import AllGenusPrimeTwist.HilbertSymbols
import AllGenusPrimeTwist.CommonCoordinates
import AllGenusPrimeTwist.OddEndpoints
import AllGenusPrimeTwist.SampleAssembly
import AllGenusPrimeTwist.Dyadic
import AllGenusPrimeTwist.GlobalLocalization
import AllGenusPrimeTwist.Metabolic
import AllGenusPrimeTwist.SeedBlocks
import AllGenusPrimeTwist.SwitchCoordinates
import AllGenusPrimeTwist.RamifiedPadding
import AllGenusPrimeTwist.AssemblyFamily
import AllGenusPrimeTwist.SingleFlip
import AllGenusPrimeTwist.SymplecticSpace
import AllGenusPrimeTwist.Quadric
import AllGenusPrimeTwist.DiagonalCancellation
import AllGenusPrimeTwist.Restriction
import AllGenusPrimeTwist.OddCluster
import AllGenusPrimeTwist.BaseDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Minimal Selmer surplus in the old-place model, with a marked single switch.
See also Twist.master for the exact determinant criterion at arbitrary ranks. -/
namespace AllGenusPrimeTwist
open Local Block Twist Window Module

theorem marked_family {m g k N : ℕ} {p : Fin m → ℕ} {M : Model g m}
    (A : Arithmetic M N p) (C : Construction.Simple M k)
    (flip : ∀ a, ∃ b i, Exchange (matrix M a) (matrix M b) i)
    (r : ℕ) (hr : r ≤ 1) :
    ∃ a : Tag m,
      (∀ q, inClass N p a q → finrank F (A.sel a q) = 2*g+r ∧
        ((r = 1 → Even (A.sha (signed a q))) →
          A.rank (signed a q) = r ∧ A.sha (signed a q) = 0)) ∧
      ∀ X : ℕ, 1 ≤ N → 2 ≤ X →
        576 * (4:ℝ)^m * height N X ^ 4 ≤ (X:ℝ) → Chebotarev N p X →
        (X:ℝ) / (8 * 2^m * Real.log (2*X : ℝ)) ≤ (interval N p a X).card := by
  apply Twist.master A r hr
  have hc := Construction.simple C
  interval_cases r
  · exact hc
  obtain ⟨a,ha⟩ := (exact_test _ 0 (by decide)).mp hc
  obtain ⟨b,i,hi⟩ := flip a
  exact (exact_test _ 1 (by decide)).mpr ⟨b,single_flip _ _ _ hi ha⟩

/-- General place matrices. All local data enter through an isotropic
localization in adapted bases and a family of ramified branch columns.
The interval hypothesis is only used for the quantitative conclusion. -/
theorem all_genus_prime_twist {m g N : ℕ} {p : Fin m → ℕ} {M : Model g m}
    (L : ∀ a : Tag m, ℕ → Localization.Chart M a)
    (iso : ∀ a q, inClass N p a q → Localization.Isotropic (L a q))
    (ram : ∀ a q, inClass N p a q → Localization.Ramified (L a q))
    (rank sha : ℤ → ℕ)
    (kummer : ∀ a q, inClass N p a q →
      finrank F (Localization.kernel (L a q)) = 2*g + rank (signed a q) + sha (signed a q))
    (r : ℕ) (hr : r ≤ 1) (hc : certified M r) :
    ∃ a : Tag m,
      (∀ q, inClass N p a q → finrank F (Localization.kernel (L a q)) = 2*g+r ∧
        ((r = 1 → Even (sha (signed a q))) →
          rank (signed a q) = r ∧ sha (signed a q) = 0)) ∧
      ∀ X : ℕ, 1 ≤ N → 2 ≤ X →
        576 * (4:ℝ)^m * height N X ^ 4 ≤ (X:ℝ) → Chebotarev N p X →
        (X:ℝ) / (8 * 2^m * Real.log (2*X : ℝ)) ≤ (interval N p a X).card :=
  Twist.master (Localization.arithmetic L iso ram rank sha kummer) r hr hc


/-- The nested family has arbitrarily large prime twists in each certified
branch. The quantitative bound uses only the two analytic endpoint estimates. -/
theorem nested_prime_twist {m g k N : ℕ} {p : Fin m → ℕ} {M : Model g m}
    (hp : ∀ i, (p i).Prime) (ho : ∀ i, p i ≠ 2)
    (hi : Function.Injective p) (hn : 1 ≤ N)
    {f : ℕ → ℕ} (h : Sample.pattern g f) (C : Construction.Nested M k f)
    (flip : ∀ a, ∃ b i, Exchange (matrix M a) (matrix M b) i)
    (A : Arithmetic M N p) (r : ℕ) (hr : r ≤ 1) :
    ∃ a : Tag m, (∀ B : ℕ, ∃ q > B, inClass N p a q) ∧
      (∀ q, inClass N p a q → finrank F (A.sel a q) = 2*g+r ∧
        ((r = 1 → Even (A.sha (signed a q))) →
          A.rank (signed a q) = r ∧ A.sha (signed a q) = 0)) ∧
      ∀ X : ℕ, 2 ≤ X →
        576 * (4:ℝ)^m * height N X ^ 4 ≤ (X:ℝ) → Chebotarev N p X →
        (X:ℝ) / (8 * 2^m * Real.log (2*X : ℝ)) ≤ (interval N p a X).card := by
  obtain ⟨a,all,short⟩ := Twist.master A r hr (Construction.nested_certificate h C flip r hr)
  exact ⟨a,PrimeClasses.arbitrary_height hp ho hi hn a,all,fun X => short X hn⟩

end AllGenusPrimeTwist
