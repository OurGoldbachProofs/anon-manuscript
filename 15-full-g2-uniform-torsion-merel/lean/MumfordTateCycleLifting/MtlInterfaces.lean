module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

/-- A fixed comparison to the geometric generic fibre has already been chosen.
A generator is one effective integral cycle. The index is its degree bound. -/
structure CycleAtlas (S K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  generic : Set V
  localGen : S → ℕ → Set V
  chart : ℕ → Type
  finiteChart : ∀ d, Finite (chart d)
  occurs : ∀ d, chart d → S → V → Prop
  cover : ∀ s d v, v ∈ localGen s d → ∃ c, occurs d c s v
  vertical : ∀ d, chart d → Set S
  finiteVertical : ∀ d c, (vertical d c).Finite
  transport : ∀ d c s v, occurs d c s v → s ∉ vertical d c → v ∈ generic

/-- Cofinal in the set of places. No density assumption. -/
def OftenAtPlaces {S : Type} (P : S → Prop) : Prop :=
  ∀ E : Set S, E.Finite → ∃ s, s ∉ E ∧ P s

/-- Only support degrees are bounded. Coefficients and number of summands
may vary. The set of places may depend on the neighbourhood. -/
def BoundedSupport {S K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] (a : CycleAtlas S K V) (x : V) : Prop :=
  ∃ d, ∀ U : Set V, IsOpen U → x ∈ U →
    OftenAtPlaces (fun s => ∃ y ∈ U, y ∈ Submodule.span K (a.localGen s d))

/-- The divisor assertion is kept separate from the higher degree input.
Here the indexing set for local tensors consists of places of good reduction. -/
structure Realizations (S K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  cycles : CycleAtlas S K V
  tate : Submodule K V
  hodge : Submodule K V
  frobeniusFixed : S → Submodule K V
  specializes : ∀ s, tate ≤ frobeniusFixed s
  absoluteHodge : hodge ≤ tate
  cycleHodge : Submodule.span K cycles.generic ≤ hodge

def FibreTate {S K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (a : Realizations S K V) : Prop :=
  ∀ s, a.frobeniusFixed s ≤ Submodule.span K (⋃ d, a.cycles.localGen s d)

def DivisorInput {S K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (a : Realizations S K V) (codimension : ℕ) : Prop :=
  codimension = 1 → FibreTate a

def UniformCycleDegreeBound {S K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] (a : Realizations S K V) : Prop :=
  ∀ x ∈ a.tate, BoundedSupport a.cycles x

/-- A rank comparison, without a choice of coefficients or identifications
of the individual local witnesses as the place varies. -/
def BoundedSupportRank {S K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (a : Realizations S K V) : Prop :=
  ∃ d, OftenAtPlaces (fun s =>
    Module.finrank K a.tate ≤ Module.finrank K (Submodule.span K (a.cycles.localGen s d)))

/-- Mixed tensors of order four, written as endomorphisms of End(W). -/
abbrev Fourth (K W : Type) [Field K] [AddCommGroup W] [Module K W] :=
  Module.End K (Module.End K W)

def AdFixed {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (h : Submodule K (Module.End K W)) (P : Fourth K W) : Prop :=
  ∀ x ∈ h, ∀ y, P (x * y - y * x) = x * P y - P y * x

/-- Linear data after taking Lie algebras. The projection comes from
complete reducibility. The centre condition is a separate comparison. -/
structure LieComparison (K W : Type) [Field K] [AddCommGroup W] [Module K W] where
  small : Submodule K (Module.End K W)
  large : Submodule K (Module.End K W)
  inclusion : small ≤ large
  commutant : ∀ t : Module.End K W, (∀ x ∈ small, x * t = t * x) →
    ∀ y ∈ large, y * t = t * y
  centre : ∀ t ∈ large, (∀ y ∈ large, y * t = t * y) → t ∈ small
  projection : Fourth K W
  image : ∀ t, projection t ∈ small
  retract : ∀ x ∈ small, projection x = x
  fixed : AdFixed small projection

/-- The cohomological realization of the projector uses polarization,
Künneth and two Tate twists. The last field is an outside implication. -/
structure FourthComparison (S K W : Type) [Field K] [AddCommGroup W] [Module K W] where
  groups : LieComparison K W
  tensors : Realizations S K (Fourth K W)
  toTate : ∀ P, AdFixed groups.small P → P ∈ tensors.tate
  fromHodge : ∀ P ∈ tensors.hodge, AdFixed groups.large P
  ogus : Prop
  chen : groups.small = groups.large → ogus

/-- Index the tensor comparisons by power and codimension. The row (4,2)
contains the polarized projector among its Künneth summands. -/
abbrev Bidegree := ℕ × ℕ

def AllSupportRanks {S K : Type} [Field K] {V : Bidegree → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    (a : ∀ i, Realizations S K (V i)) : Prop :=
  ∀ i, BoundedSupportRank (a i)

end MumfordTateCycleLifting
