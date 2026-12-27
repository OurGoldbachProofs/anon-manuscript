import SerreUniformity.ShortWitness
import Mathlib.Algebra.Group.Subgroup.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformity.SymplecticImages

open ShortWitness

/-- Applies to determinants and to symplectic multipliers. -/
theorem liftMultiplier {G M : Type*} [Group G] [Group M] (mu : G →* M)
    (H : Subgroup G) (hker : ∀ x, mu x = 1 → x ∈ H)
    (hs : ∀ x : G, ∃ y ∈ H, mu y = mu x) : H = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := hs x
  have h := hker (x * y⁻¹) (by rw [map_mul, map_inv, he, mul_inv_cancel])
  simpa using H.mul_mem h hy

/-- A stable subspace of dimension i yields an isogeny of degree p^i.
Over a field where the only endomorphisms are integers, the return map
has degree at least p^(2g-i). -/
structure ReturnMap (p g i b : ℕ) where
  back : ℕ
  scalar : ℕ
  positive : 0 < scalar
  killed : p ∣ scalar
  composition : p^i * back = scalar^(2*g)
  isogeny : back ≤ b

theorem degreeObstruction {p g i b : ℕ} (hp : 0 < p) (hi : i ≤ g)
    (w : ReturnMap p g i b) : p^g ≤ b := by
  apply le_trans _ w.isogeny
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hp : 0 < p^i)
  rw [w.composition, ← pow_add]
  exact le_trans (Nat.pow_le_pow_right hp (show i+g ≤ 2*g by omega))
    (Nat.pow_le_pow_left (Nat.le_of_dvd w.positive w.killed) _)

theorem degreeThreshold {p g d h : ℕ} (hg : 0 < g) (hp : 0 < p)
    (i : ℕ) (hi : i ≤ g)
    (w : ReturnMap p g i (((7*g)^(8*g^2)*d*h)^(2*g^2))) :
    p ≤ ((7*g)^(8*g^2)*d*h)^(2*g) := by
  have hh := degreeObstruction hp hi w
  rw [show 2*g^2 = (2*g)*g by ring, pow_mul] at hh
  by_contra! ha
  exact (not_lt_of_ge hh) (Nat.pow_lt_pow_left ha hg.ne')

/-- Consequences of the three alternatives in the transvection theorem. -/
structure HallCases where
  containsSp : Prop
  reducible : Prop
  blocks : Prop
  transvection : Prop
  theoremOfHall : transvection → reducible ∨ blocks ∨ containsSp

theorem effectiveHall (c : HallCases) {p g b : ℕ} (hp : 0 < p)
    (ht : c.transvection)
    (line : c.reducible → ∃ i ≤ g, Nonempty (ReturnMap p g i b))
    (orbit : c.blocks → ∃ i ≤ g, Nonempty (ReturnMap p g i b))
    (cut : b < p^g) : c.containsSp := by
  rcases c.theoremOfHall ht with hr | hb | hs
  · obtain ⟨_,hi,⟨w⟩⟩ := line hr
    exact False.elim ((not_lt_of_ge (degreeObstruction hp hi w)) cut)
  · obtain ⟨_,hi,⟨w⟩⟩ := orbit hb
    exact False.elim ((not_lt_of_ge (degreeObstruction hp hi w)) cut)
  · exact hs

/-- One irreducible polynomial with nonzero trace rules out a block cycle. -/
theorem eliminateFactors (c : HallCases) {V : Type*} (g : ℕ)
    (degree : V → ℕ → Prop) (traceZero : V → Prop) (ht : c.transvection)
    (stable : c.reducible → ∃ i, 1 ≤ i ∧ i ≤ g ∧ ∀ v, degree v i)
    (perm : c.blocks → ∀ v, (∃ i, 1 ≤ i ∧ i ≤ g ∧ degree v i) ∨ traceZero v)
    (hv : ∃ v, ¬ traceZero v ∧ ∀ i, 1 ≤ i → i ≤ g → ¬ degree v i) :
    c.containsSp := by
  obtain ⟨v,tn,hf⟩ := hv
  rcases c.theoremOfHall ht with h | h | h
  · obtain ⟨i,hi,hu,ha⟩ := stable h
    exact (hf i hi hu (ha v)).elim
  · obtain ⟨i,hi,hu,ha⟩ := (perm h v).resolve_right tn
    exact (hf i hi hu ha).elim
  · exact h

theorem jointFactors (c : HallCases) {V : Type*} (g : ℕ)
    (degree : V → ℕ → Prop) (ht : c.transvection) (hn : ¬c.blocks)
    (stable : c.reducible → ∃ i, 1 ≤ i ∧ i ≤ g ∧ ∀ v, degree v i)
    (sep : ∀ i, 1 ≤ i → i ≤ g → ∃ v, ¬degree v i) : c.containsSp := by
  rcases c.theoremOfHall ht with h | h | h
  · obtain ⟨i,hi,hu,ha⟩ := stable h
    obtain ⟨v,hv⟩ := sep i hi hu
    exact (hv (ha v)).elim
  · exact (hn h).elim
  · exact h

theorem thinNode {p width : ℕ} (hw : 0 < width) (hp : width < p) :
    ¬p ∣ width := fun h => (not_lt_of_ge (Nat.le_of_dvd hw h)) hp

theorem nodePair {p a b : ℕ} (h : a ≠ b) : a ≠ p ∨ b ≠ p := by omega

/-- A Frobenius class meeting every required signed cycle condition
gives an effective threshold via the external large-monodromy test. -/
theorem weylWitness {P : Type*} [DecidableEq P] {w : P → ℝ}
    {cls : P → Prop} {c : Cost} {m : ℕ} (f : FieldData c m)
    (hf : 0 ≤ c.field) (hb : 0 ≤ c.radical)
    (gmInput : ShortChebotarev w cls f.disc f.ratio)
    (bad : Finset P) (hc : bad.card ≤ c.avoid)
    (generic : P → Prop) (cycle : ∀ v ∉ bad, cls v → generic v)
    (target : Prop) (B : ℝ → ℝ) (mono : Monotone B) (level : ℝ)
    (test : ∀ v, generic v → B (w v) < level → target)
    (h : B (radius c m) < level) : target := by
  obtain ⟨v,hv,hcls,hw⟩ := outsideBad f hf hb gmInput bad hc
  exact test v (cycle v hv hcls) (lt_of_le_of_lt (mono hw) h)

theorem tensorDimension : 1 + 3*(2^2-1) < 2*4^2+4+1 ∧ 2^3 = 2*4 := by decide

theorem obstructionAtFour (zariskiDim : ℕ) (hm : zariskiDim ≤ 1+3*(2^2-1))
    (full : Prop) (lifting : full → 2*4^2+4+1 ≤ zariskiDim) : ¬ full := by
  intro h
  have h' := lifting h
  omega

end SerreUniformity.SymplecticImages

#print axioms SerreUniformity.SymplecticImages.liftMultiplier
#print axioms SerreUniformity.SymplecticImages.degreeObstruction
#print axioms SerreUniformity.SymplecticImages.degreeThreshold
#print axioms SerreUniformity.SymplecticImages.effectiveHall
#print axioms SerreUniformity.SymplecticImages.eliminateFactors
#print axioms SerreUniformity.SymplecticImages.jointFactors
#print axioms SerreUniformity.SymplecticImages.thinNode
#print axioms SerreUniformity.SymplecticImages.nodePair
#print axioms SerreUniformity.SymplecticImages.weylWitness
#print axioms SerreUniformity.SymplecticImages.tensorDimension
#print axioms SerreUniformity.SymplecticImages.obstructionAtFour
