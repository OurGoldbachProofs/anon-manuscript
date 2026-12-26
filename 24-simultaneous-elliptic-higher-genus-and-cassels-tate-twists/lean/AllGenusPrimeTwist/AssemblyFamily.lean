import AllGenusPrimeTwist.FamilyCertificate
import AllGenusPrimeTwist.Coupled
import AllGenusPrimeTwist.ShortPrimeTwist

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! From local coordinates to the same Boolean test used by the arithmetic interface. -/
namespace AllGenusPrimeTwist.Construction
open AllGenusPrimeTwist.Local AllGenusPrimeTwist.Block AllGenusPrimeTwist.Twist
open AllGenusPrimeTwist.Family
variable {g m k : ℕ}
variable {M : Model g m}

/-- After removing good and fixed places, the pair of axes at a simple
collision is read by x and y. z records the nested dyadic triples. -/
structure Simple (M : Model g m) (k : ℕ) where
  label : (Fin k → Bool) → Tag m
  H : Old g m → Prop
  x : Fin k → Old g m → ZMod 2
  y : Fin k → Old g m → ZMod 2
  z : Old g m → Fin g → Six
  test : ∀ b a, (matrix M (label b)).mulVec a = 0 ↔
    H a ∧ ∀ i, if b i then x i a = 0 else y i a = 0
  total : ∀ a c, H a → H c →
    ∑ i, (x i a * y i c + y i a * x i c) = 0
  inject : ∀ a, H a → (∀ i, x i a = 0) → (∀ i, y i a = 0) → z a = 0 → a = 0
  localSeed : ∀ a, H a → (∀ i, x i a = 0) → (∀ i, y i a = 0) →
    ∀ j, seed (z a j) ∧ z a j 0 = 0 ∧ z a j 2 = 0 ∧ z a j 3 = 0

theorem simple (C : Simple M k) : certified M 0 := by
  let L := fun i (b : Bool) a => if b then C.x i a = 0 else C.y i a = 0
  let B := fun i a c => C.x i a * C.y i c + C.y i a * C.x i c
  have same : ∀ i b a c, L i b a → L i b c → B i a c = 0 := by
    intro i b a c
    cases b <;> simp [L,B] <;> intro ha hc <;> simp [ha,hc]
  have cross : ∀ i a c, L i false a → L i true c → B i a c = 0 →
      L i true a ∨ L i false c := by
    intro i a c ha hc h
    exact Greedy.axes (C.x i a,C.y i a) (C.x i c,C.y i c) ha hc h
  have h0 : ∀ a, C.H a → (∀ i, Greedy.intersection L i a) → a = 0 := by
    intro a ha h
    have hx : ∀ i, C.x i a = 0 := fun i => (h i).2
    have hy : ∀ i, C.y i a = 0 := fun i => (h i).1
    have hz := C.localSeed a ha hx hy
    exact C.inject a ha hx hy (all_blocks _ (fun i => (hz i).1)
      (fun i => (hz i).2.1) (fun i => (hz i).2.2.1) (fun i => (hz i).2.2.2))
  obtain ⟨b,hb⟩ := (Greedy.zero_iff C.H L B C.total same cross).mpr h0
  apply (exact_test M 0 (by decide)).mpr
  refine ⟨C.label b,(nullity_zero _).mpr (fun he => ?_)⟩
  obtain ⟨a,ha,ha'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  obtain ⟨hh,ht⟩ := (C.test b a).mp ha'
  exact ha (hb a hh ht)

/-- Scalar graph equations can be coupled by an arbitrary isotropic boundary. -/
theorem coupled {I : Type} [Fintype I] [DecidableEq I] {size : I → ℕ}
    (D : ∀ i, Graph.Data (ZMod 2) (size i))
    (L : Set (I → Graph.V (ZMod 2))) (hL : Coupled.isotropic L)
    (label : Coupled.Labels size → Tag m)
    (loc : Old g m → Coupled.State size)
    (inj : ∀ a, loc a = 0 → a = 0)
    (test : ∀ b a, (matrix M (label b)).mulVec a = 0 →
      Coupled.allowed D L (loc a) ∧ ∀ i, Coupled.solves (D i) (b i) (loc a i)) :
    certified M 0 := by
  obtain ⟨b,hb⟩ := Coupled.choose D L hL
  apply (exact_test M 0 (by decide)).mpr
  refine ⟨label b,(nullity_zero _).mpr (fun he => ?_)⟩
  obtain ⟨a,ha,ha'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  obtain ⟨hl,hs⟩ := test b a ha'
  exact ha (inj a (hb _ hl hs))

theorem reverse_one (a b : Tag m) (hz : nullity (matrix M a) = 0)
    (hu : nullity (matrix M b) ≤ nullity (matrix M a) + 1)
    (hp : (nullity (matrix M a) + nullity (matrix M b)) % 2 = 1) :
    certified M 1 := by
  apply (exact_test M 1 (by decide)).mpr
  exact ⟨b,one_switch _ _ (by omega) hu hp hz⟩

end AllGenusPrimeTwist.Construction
