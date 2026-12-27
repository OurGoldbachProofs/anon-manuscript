import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.PrimeCycles

/-- All cycles, including singleton orbits, count in the subtraction. -/
def permutationIndex {Ω : Type} [Fintype Ω] [DecidableEq Ω] (g : Equiv.Perm Ω) : ℕ :=
  Fintype.card Ω - (Fintype.card (Function.fixedPoints g) + g.cycleType.card)

def minReached {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (G : Set (Equiv.Perm Ω)) (d : ℕ) : Prop :=
  IsLeast (permutationIndex '' {g | g ∈ G ∧ g ≠ 1}) d

def reciprocalIndex (d : ℕ) : ℚ := (d : ℚ)⁻¹

variable {p : ℕ} [Fact p.Prime]

def translation (x : ZMod p) : Equiv.Perm (ZMod p) := Equiv.addRight x

theorem transitive (a b : ZMod p) : ∃ x, translation x a = b :=
  ⟨b - a, by change a + (b - a) = b; abel⟩

theorem iterate (x a : ZMod p) (m : ℕ) :
    (translation x ^ m) a = a + (m : ZMod p) * x := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change a + (n : ZMod p) * x + x = _
    push_cast
    ring

theorem noFixed {x : ZMod p} (hx : x ≠ 0) (a : ZMod p) :
    translation x a ≠ a := by
  change a + x ≠ a
  exact fun h => hx (add_left_cancel (h.trans (add_zero a).symm))

theorem generator {x : ZMod p} (hx : x ≠ 0) :
    (translation x).IsCycle := by
  refine ⟨0, noFixed hx _, ?_⟩
  intro b _
  refine ⟨((b / x).val : ℤ), ?_⟩
  rw [zpow_natCast, iterate, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hx, zero_add]

theorem fullIndex {x : ZMod p} (hx : x ≠ 0) :
    permutationIndex (translation x) = p - 1 := by
  have hs : (translation x).support = Finset.univ := by
    ext a
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact noFixed hx a
  unfold permutationIndex
  rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType, hs,
    Finset.card_univ, Nat.sub_self, zero_add, ZMod.card,
    Equiv.Perm.card_cycleType_eq_one.mpr (generator hx)]

theorem minimumPrime :
    minReached (Set.range (translation (p := p))) (p - 1) := by
  constructor
  · refine ⟨translation 1, ⟨⟨1, rfl⟩, ?_⟩, fullIndex one_ne_zero⟩
    intro h
    exact noFixed one_ne_zero (0 : ZMod p) (by rw [h]; rfl)
  · rintro _ ⟨g, ⟨⟨x, rfl⟩, h⟩, rfl⟩
    have hx : x ≠ 0 := by
      intro he
      apply h
      ext a
      change a + x = a
      rw [he, add_zero]
    exact (fullIndex hx).ge

theorem primeA :
    reciprocalIndex (p - 1) = 1 / ((p : ℚ) - 1) := by
  rw [reciprocalIndex, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one, one_div]

/-- H is the image of the cyclotomic character modulo p. -/
def powerRelated (H : Subgroup (ZMod p)ˣ) (x y : (ZMod p)ˣ) : Prop :=
  ∃ u ∈ H, translation (x : ZMod p) ^ (u : ZMod p).val = translation (y : ZMod p)

theorem powerCoset (H : Subgroup (ZMod p)ˣ) (x y : (ZMod p)ˣ) :
    powerRelated H x y ↔ (x : (ZMod p)ˣ ⧸ H) = (y : (ZMod p)ˣ ⧸ H) := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨u, hu, he⟩
    have hv := congrArg (fun f : Equiv.Perm (ZMod p) => f 0) he
    change (translation (x : ZMod p) ^ (u : ZMod p).val) 0 = 0 + (y : ZMod p) at hv
    rw [iterate, ZMod.natCast_zmod_val] at hv
    have hy : y = x * u := Units.ext ((add_left_cancel hv).symm.trans (mul_comm _ _))
    rw [hy, inv_mul_cancel_left]
    exact hu
  · intro h
    refine ⟨_, h, ?_⟩
    ext a
    rw [iterate, ZMod.natCast_zmod_val]
    change a + ↑(x⁻¹ * y) * (x : ZMod p) = a + (y : ZMod p)
    rw [mul_comm _ (x : ZMod p), ← Units.val_mul, mul_inv_cancel_left]

noncomputable def primeB (H : Subgroup (ZMod p)ˣ) : ℕ :=
  Nat.card ((ZMod p)ˣ ⧸ H)

theorem primeOrbitSize (H : Subgroup (ZMod p)ˣ) :
    primeB H * Nat.card H = p - 1 := by
  rw [primeB, ← H.index_eq_card, H.index_mul_card, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]

theorem rationalAndSplit :
    primeB (⊤ : Subgroup (ZMod p)ˣ) = 1 ∧ primeB (⊥ : Subgroup (ZMod p)ˣ) = p - 1 := by
  constructor
  · rw [primeB, ← Subgroup.index_eq_card, Subgroup.index_top]
  · rw [primeB, ← Subgroup.index_eq_card, Subgroup.index_bot, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]

end EffectiveDiscriminantsAndMalle.PrimeCycles

#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.transitive
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.iterate
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.noFixed
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.generator
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.fullIndex
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.minimumPrime
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.primeA
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.powerCoset
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.primeOrbitSize
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.rationalAndSplit
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.permutationIndex
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.minReached
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.reciprocalIndex
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.translation
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.powerRelated
#print axioms EffectiveDiscriminantsAndMalle.PrimeCycles.primeB
