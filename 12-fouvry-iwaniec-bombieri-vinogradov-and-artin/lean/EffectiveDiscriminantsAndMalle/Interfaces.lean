import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.Interfaces

/-- The Dirichlet series is used only on its half-plane of convergence. -/
structure Continuation (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop where
  analytic : DifferentiableOn ℂ Z {1}ᶜ
  agrees : ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def DedekindERH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), Continuation K Z →
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → Z ρ = 0 → ρ.re = 1 / 2

/-- The relation supplies the finite and completed functions of the representation,
including the factors at ramified primes. Finite continuous image is expressed
using local constancy and finiteness of the range. -/
def ArtinRH (attached : ∀ (F V : Type) [Field F] [NumberField F] [AddCommGroup V]
    [Module ℂ V], Representation ℂ (Field.absoluteGaloisGroup F) V →
      (ℂ → ℂ) → (ℂ → ℂ) → Prop) : Prop :=
  ∀ (F V : Type) [Field F] [NumberField F] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Field.absoluteGaloisGroup F) V),
    IsLocallyConstant ρ → (Set.range ρ).Finite →
      ∀ L Λ : ℂ → ℂ, attached F V ρ L Λ →
        let a := Module.finrank ℂ ρ.invariants
        (∃ E : ℂ → ℂ, Differentiable ℂ E ∧ E 0 ≠ 0 ∧ E 1 ≠ 0 ∧
          (∀ z : ℂ, z ≠ 0 → z ≠ 1 → E z = (z * (z - 1)) ^ a * Λ z) ∧
          ∀ z : ℂ, E z = 0 → z.re = 1 / 2) ∧
        (a = 0 → Differentiable ℂ L ∧ Differentiable ℂ Λ)

/-- Real part at ordinate t and horizontal displacement u. -/
noncomputable def transform (F : ℝ → ℝ) (u t : ℝ) : ℝ :=
  ∫ x : ℝ, F x * Real.cosh (u*x) * Real.cos (t*x)

noncomputable def arch (F : ℝ → ℝ) (n r x : ℝ) : ℝ :=
  (1 - F x) * (n / (2 * Real.sinh (x/2)) + r / (2 * Real.cosh (x/2)))

noncomputable def archMain (F : ℝ → ℝ) (n r : ℝ) : ℝ :=
  n * (Real.log (8*Real.pi) + Real.eulerMascheroniConstant) + r * Real.pi/2 -
    ∫ x in Set.Ioi (0:ℝ), arch F n r x

noncomputable def primeTerm (F : ℝ → ℝ) (q k : ℕ) : ℝ :=
  Real.log q * F (k * Real.log q) / Real.sqrt ((q:ℝ)^k)

noncomputable def zeroTerm (F : ℝ → ℝ) (ρ : ℂ) : ℝ :=
  transform F (ρ.re - 1/2) ρ.im

/-- Enumerate the nontrivial zeros with multiplicity. The finite list indexes
prime ideal powers within the support. Distinct indices may have equal norms. -/
structure PoitouWeil (K : Type) [Field K] [NumberField K] (F : ℝ → ℝ) where
  Z : ℂ → ℂ
  continuation : Continuation K Z
  zeros : ℕ → ℂ
  strip : ∀ i, 0 < (zeros i).re ∧ (zeros i).re < 1 ∧ Z (zeros i) = 0
  series : Summable (fun i => zeroTerm F (zeros i))
  places : Finset ℕ
  q : ℕ → ℕ
  power : ℕ → ℕ
  genuine : ∀ i ∈ places, 2 ≤ q i ∧ 1 ≤ power i
  normalized : F 0 = 1
  kernel : MeasureTheory.IntegrableOn
    (arch F (Module.finrank ℚ K) (NumberField.InfinitePlace.nrRealPlaces K)) (Set.Ioi 0)
  formula : Real.log |(NumberField.discr K : ℝ)| =
    archMain F (Module.finrank ℚ K) (NumberField.InfinitePlace.nrRealPlaces K) -
      2 * transform F (1/2) 0 + 2 * (∑ i ∈ places, primeTerm F (q i) (power i)) +
        ∑' i, zeroTerm F (zeros i)

theorem criticalOrdinate (erh : DedekindERH) {K : Type} [Field K] [NumberField K]
    {F : ℝ → ℝ} (P : PoitouWeil K F) (i : ℕ) : (P.zeros i).re - 1/2 = 0 := by
  obtain ⟨h, h', hz⟩ := P.strip i
  exact sub_eq_zero.mpr (erh K P.Z P.continuation _ h h' hz)

/-- A finite box model. A labels pairs of Eisenstein integers, B labels
isomorphism classes of the required sextics. The two prime coordinates
record Kummer valuations modulo three at conjugate primes of norm seven. -/
structure KummerBoxes (A B : Type) where
  base : ℕ
  positive : 0 < base
  localSet : ℕ → ℕ → Finset A
  good : ℕ → ℕ → Finset A
  crt : ∀ m i, i ≤ m → base ^ 4 * 4 ^ m ≤ 22 * (localSet m i).card
  largePrimes : ∀ m i, i ≤ m → 16384 * (localSet m i).card ≤
    16384 * (good m i).card + 448 * (base ^ 4 * 4 ^ m)
  separated : ∀ m i j, i ≠ j → Disjoint (good m i) (good m j)
  fieldOf : A → B
  tag : A → ℕ × ℕ
  marked : ∀ m i a, a ∈ good m i → tag a = (1, 0)
  kummer : ∀ m i j a b, a ∈ good m i → b ∈ good m j → fieldOf a = fieldOf b →
    a = b ∨ (tag a).1 = (2 * (tag b).1) % 3 ∨
      (tag a).1 = (tag b).2 ∨ (tag a).1 = (2 * (tag b).2) % 3
  normProduct : A → ℕ
  boxNorm : ∀ m i a, a ∈ good m i → normProduct a ≤ 16 * (base ^ 4 * 4 ^ m)
  conductor : B → ℕ
  orderDisc : ∀ m i a, a ∈ good m i →
    conductor (fieldOf a) ^ 2 ≤ 27 ^ 2 * (7 * normProduct a) ^ 2
  disc : B → ℕ
  tower : ∀ m i a, a ∈ good m i → disc (fieldOf a) = 27 * conductor (fieldOf a) ^ 2
  bounded : ℝ → Finset B
  membership : ∀ b x, b ∈ bounded x ↔ (disc b : ℝ) ≤ x

end EffectiveDiscriminantsAndMalle.Interfaces

#print axioms EffectiveDiscriminantsAndMalle.Interfaces.criticalOrdinate
#print axioms EffectiveDiscriminantsAndMalle.Interfaces.Continuation
#print axioms EffectiveDiscriminantsAndMalle.Interfaces.DedekindERH
#print axioms EffectiveDiscriminantsAndMalle.Interfaces.ArtinRH
#print axioms EffectiveDiscriminantsAndMalle.Interfaces.transform
#print axioms EffectiveDiscriminantsAndMalle.Interfaces.arch
#print axioms EffectiveDiscriminantsAndMalle.Interfaces.archMain
#print axioms EffectiveDiscriminantsAndMalle.Interfaces.primeTerm
#print axioms EffectiveDiscriminantsAndMalle.Interfaces.zeroTerm
#print axioms EffectiveDiscriminantsAndMalle.Interfaces.PoitouWeil
#print axioms EffectiveDiscriminantsAndMalle.Interfaces.KummerBoxes
