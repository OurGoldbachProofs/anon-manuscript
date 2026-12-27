import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.IntegralMorphisms

/-! Certification of the stopping test in the integral endomorphism
search, and the reduction from unpolarized to polarized isomorphism. -/
variable {X H P : Type*}

def TateHom (reduced : Finset H) (commuting : H → Prop) : Prop :=
  ∀ x, x ∈ reduced ↔ commuting x

def CompatibleLifts (test : ℕ → Finset H) (commuting : H → Prop) : Prop :=
  ∀ x, commuting x ↔ ∀ n, x ∈ test n

def GraphEnumeration (known : ℕ → Finset H) (reduced : Finset H) : Prop :=
  (∀ n, known n ⊆ reduced) ∧ ∀ x ∈ reduced, ∃ n, x ∈ known n

theorem stabilize {test : ℕ → Finset H} (decreasing : Antitone test) :
    ∃ n, ∀ x, x ∈ test n ↔ ∀ i, x ∈ test i := by
  have h : ∃ m, ∃ i, (test i).card = m := ⟨_,0,rfl⟩
  classical
  obtain ⟨n,hn⟩ := Nat.find_spec h
  refine ⟨n, fun x => ⟨fun hx i => ?_, fun hx => hx n⟩⟩
  have sub := decreasing (le_max_left n i)
  have eq : test (max n i) = test n :=
    Finset.eq_of_subset_of_card_le sub (hn.trans_le (Nat.find_min' h ⟨_,rfl⟩))
  exact decreasing (le_max_right n i) (eq.symm ▸ hx : x ∈ test (max n i))

theorem bounds {test known : ℕ → Finset H} {reduced : Finset H} {commuting : H → Prop}
    (tate : TateHom reduced commuting) (lift : CompatibleLifts test commuting)
    (graph : GraphEnumeration known reduced) (n : ℕ) :
    known n ⊆ reduced ∧ reduced ⊆ test n :=
  ⟨graph.1 n,fun x hx => (lift x).mp ((tate x).mp hx) n⟩

theorem certificate {test known : ℕ → Finset H} {reduced : Finset H}
    {commuting : H → Prop} (tate : TateHom reduced commuting)
    (lift : CompatibleLifts test commuting) (graph : GraphEnumeration known reduced)
    {n : ℕ} (hit : (known n).card = (test n).card) : known n = reduced := by
  obtain ⟨hl,hu⟩ := bounds tate lift graph n
  exact Finset.eq_of_subset_of_card_le hl ((Finset.card_le_card hu).trans_eq hit.symm)

theorem termination {test known : ℕ → Finset H} {reduced : Finset H}
    {commuting : H → Prop} (tate : TateHom reduced commuting)
    (lift : CompatibleLifts test commuting) (graph : GraphEnumeration known reduced)
    (dec : Antitone test) (inc : Monotone known) :
    ∃ n, (known n).card = (test n).card := by
  classical
  obtain ⟨n,hn⟩ := stabilize dec
  choose! atStage ha using graph.2
  let m := max n (reduced.sup atStage)
  refine ⟨m,congrArg Finset.card (Finset.Subset.antisymm ?_ ?_)⟩
  · exact (bounds tate lift graph m).1.trans (bounds tate lift graph m).2
  · intro x hx
    have hxn := dec (show n ≤ m from le_max_left _ _) hx
    have hxr := (tate x).mpr ((lift x).mpr ((hn x).mp hxn))
    exact inc ((Finset.le_sup hxr).trans (le_max_right _ _)) (ha x hxr)

def PolarizationOrbits (same : X → X → Prop) (polarized : P → P → Prop)
    (choosePol : X → P) (reps : X → P → Finset P) : Prop :=
  ∀ a b, same a b → ∃ q ∈ reps b (choosePol a), polarized (choosePol a) q

def ForgetPolarization (same : X → X → Prop) (polarized : P → P → Prop)
    (choosePol : X → P) (reps : X → P → Finset P) : Prop :=
  ∀ a b q, q ∈ reps b (choosePol a) → polarized (choosePol a) q → same a b

theorem compare_objects {same : X → X → Prop} {polarized : P → P → Prop}
    {choosePol : X → P} {reps : X → P → Finset P}
    (orbits : PolarizationOrbits same polarized choosePol reps)
    (forget : ForgetPolarization same polarized choosePol reps) (a b : X) :
    same a b ↔ ∃ q ∈ reps b (choosePol a), polarized (choosePol a) q := by
  refine ⟨orbits a b, ?_⟩
  rintro ⟨q,hq,h⟩
  exact forget a b q hq h

end EffectiveShafarevich.IntegralMorphisms

#print axioms EffectiveShafarevich.IntegralMorphisms.stabilize
#print axioms EffectiveShafarevich.IntegralMorphisms.bounds
#print axioms EffectiveShafarevich.IntegralMorphisms.certificate
#print axioms EffectiveShafarevich.IntegralMorphisms.termination
#print axioms EffectiveShafarevich.IntegralMorphisms.compare_objects
