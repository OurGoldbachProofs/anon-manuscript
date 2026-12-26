import AllGenusPrimeTwist.FamilyImage
import AllGenusPrimeTwist.AssemblyFamily
import AllGenusPrimeTwist.SingleFlip

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! The family certificate consumes the local descent rule on points
and the adapted old rows. The dyadic subspace is computed from the roots. -/
namespace AllGenusPrimeTwist.Construction
open AllGenusPrimeTwist.Local AllGenusPrimeTwist.Twist AllGenusPrimeTwist.Family
open AllGenusPrimeTwist.Sample
variable {g m k : ℕ} {M : Model g m}

structure Nested (M : Model g m) (k : ℕ) (f : ℕ → ℕ) where
  L : Submodule F (Fin g → Six)
  dim : Module.finrank F L = 3*g
  points : pointRule f L
  label : (Fin k → Bool) → Tag m
  H : Old g m → Prop
  x : Fin k → Old g m → F
  y : Fin k → Old g m → F
  z : Old g m → Fin g → Six
  test : ∀ b a, (matrix M (label b)).mulVec a = 0 ↔
    H a ∧ ∀ i, if b i then x i a = 0 else y i a = 0
  total : ∀ a c, H a → H c →
    ∑ i, (x i a * y i c + y i a * x i c) = 0
  inject : ∀ a, H a → (∀ i, x i a = 0) → (∀ i, y i a = 0) → z a = 0 → a = 0
  real : ∀ a, H a → ∀ j, z a j 0 = 0
  dyadic : ∀ a, H a → z a ∈ L
  support : ∀ a, H a → (∀ i, x i a = 0) → (∀ i, y i a = 0) →
    ∀ j, z a j 2 = 0 ∧ z a j 3 = 0

def from_points {f : ℕ → ℕ} (h : pattern g f) (C : Nested M k f) : Simple M k where
  label := C.label
  H := C.H
  x := C.x
  y := C.y
  z := C.z
  test := C.test
  total := C.total
  inject := C.inject
  localSeed a ha hx hy j := by
    have hz := C.dyadic a ha
    rw [Sample.image f h _ C.dim C.points] at hz
    refine ⟨?_,C.real a ha j,C.support a ha hx hy j⟩
    obtain ⟨t,ht⟩ := hz
    rw [← ht]
    exact triple_seed _

theorem nested_certificate {f : ℕ → ℕ} (h : pattern g f) (C : Nested M k f)
    (flip : ∀ a, ∃ b i, Block.Exchange (matrix M a) (matrix M b) i)
    (r : ℕ) (hr : r ≤ 1) : certified M r := by
  have hc := simple (from_points h C)
  interval_cases r
  · exact hc
  obtain ⟨a,ha⟩ := (exact_test _ 0 (by decide)).mp hc
  obtain ⟨b,i,hi⟩ := flip a
  exact (exact_test _ 1 (by decide)).mpr ⟨b,Block.single_flip _ _ _ hi ha⟩

end AllGenusPrimeTwist.Construction
