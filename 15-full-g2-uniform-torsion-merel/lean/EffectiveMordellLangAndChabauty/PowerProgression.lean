module

public import EffectiveMordellLangAndChabauty.TorsionCosets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

variable {ι : Type}

theorem characterDiff (x y : ℂˣ) (a b c d : ℤ) :
    character x y (a-c) (b-d) = character x y a b / character x y c d := by
  simp only [character, zpow_sub]
  exact div_mul_div_comm _ _ _ _

theorem characterProduct (x y u v : ℂˣ) (a b : ℤ) :
    character (x*u) (y*v) a b = character x y a b * character u v a b := by
  simp only [character, mul_zpow]
  exact mul_mul_mul_comm _ _ _ _

def OrbitRelations (x y : ℂˣ) (d : ℕ) (a b : ℤ) : Prop :=
  character (x^d) (y^d) a b = 1

/-- Vanishing on one finite progression forces vanishing on the entire
translate cut out by its multiplicative relations. -/
theorem propagateZeros (F : TorusEquation ι) (x y : ℂˣ) (d : ℕ)
    (h : ∀ j < F.terms.card, F.atPoint (x^(1+j*d)) (y^(1+j*d)) = 0)
    (u v : ℂˣ) (hu : ∀ a b, OrbitRelations x y d a b → character u v a b = 1) :
    F.atPoint (x*u) (y*v) = 0 := by
  let z := fun i => character x y (F.first i) (F.second i)
  let w := fun i => ((z i)^d).val
  let c := fun i => (F.coeff i : ℂ) * (z i).val
  let U := fun i => (character u v (F.first i) (F.second i)).val
  have hm : ∀ j < F.terms.card, ∑ i ∈ F.terms, c i * w i ^ j = 0 := by
    intro j hj
    have hg := h j hj
    simp only [TorusEquation.atPoint, charPower, Units.val_pow_eq_pow_val] at hg
    rw [mul_comm j d] at hg
    simpa only [Units.val_pow_eq_pow_val, pow_add, pow_mul, pow_one, c, w, z, mul_assoc] using hg
  have he : ∀ i ∈ F.terms, ∀ l ∈ F.terms, w i = w l → U i = U l := by
    intro i _ l _ hil
    have ee : z i ^ d = z l ^ d := Units.ext hil
    have r : OrbitRelations x y d (F.first i - F.first l) (F.second i - F.second l) := by
      rw [OrbitRelations, charPower, characterDiff, div_pow]
      exact div_eq_one.mpr ee
    have q := hu _ _ r
    rw [characterDiff, div_eq_one] at q
    exact congrArg Units.val q
  simpa only [TorusEquation.atPoint, characterProduct, Units.val_mul,
    c, U, z, mul_assoc] using momentsOnFibers F.terms w c U hm he

theorem baseOnCoset {x y : ℂˣ} {d : ℕ} (hd : d ≠ 0)
    {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) (h : OrbitRelations x y d a b) :
    ∃ (t : ℂˣ) (n : ℕ), n ≠ 0 ∧ (x*t^b)^n = 1 ∧ (y*t^(-a))^n = 1 := by
  have h' : character x y a b ^ d = 1 := by rw [← charPower]; exact h
  rcases hne with ha|hb
  · obtain ⟨t,ht⟩ := rootInTorus y⁻¹ (neg_ne_zero.mpr ha)
    have hta : t^a = y := by rw [zpow_neg,inv_inj] at ht; exact ht
    refine ⟨t,d*a.natAbs,mul_ne_zero hd (Int.natAbs_ne_zero.mpr ha),liftOrder ?_,
      by rw [ht,mul_inv_cancel,one_pow]⟩
    rw [mul_zpow, ← zpow_mul, zpow_mul', hta]
    exact h'
  · obtain ⟨t,ht⟩ := rootInTorus x⁻¹ hb
    refine ⟨t,d*b.natAbs,mul_ne_zero hd (Int.natAbs_ne_zero.mpr hb),
      by rw [ht,mul_inv_cancel,one_pow], liftOrder ?_⟩
    rw [mul_zpow, ← zpow_mul, zpow_mul', ht, zpow_neg, inv_zpow, inv_inv, mul_comm]
    exact h'

/-- A progression of zeros forces torsion unless a coset is present. -/
theorem progressionRigidity (F : TorusEquation ι) (hn : F.noTorsionCoset)
    {x y : ℂˣ} {d : ℕ} (hd : d ≠ 0)
    (h : ∀ j < F.terms.card, F.atPoint (x^(1+j*d)) (y^(1+j*d)) = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ x^m = 1 ∧ y^m = 1 := by
  have van := propagateZeros F x y d h
  by_cases nontriv : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ OrbitRelations x y d a b
  · obtain ⟨a,b,hab,rel⟩ := nontriv
    by_cases ind : ∃ c e : ℤ, OrbitRelations x y d c e ∧ a*e-b*c ≠ 0
    · obtain ⟨c,e,r,det⟩ := ind
      obtain ⟨u,v⟩ := determinantOrder rel r
      exact ⟨d*(a*e-b*c).natAbs,mul_ne_zero hd (Int.natAbs_ne_zero.mpr det),
        by rw [pow_mul,u],by rw [pow_mul,v]⟩
    obtain ⟨t,n,hN,hx,hy⟩ := baseOnCoset hd hab rel
    obtain ⟨s,hs⟩ := hn _ _ n hN hx hy b (-a) (hab.elim
      (fun ha => Or.inr (neg_ne_zero.mpr ha)) Or.inl)
    exfalso
    apply hs
    rw [mul_assoc, mul_assoc y, ← mul_zpow, ← mul_zpow]
    apply van
    intro c e r
    have z : a*e-b*c = 0 := not_not.mp fun hh => ind ⟨c,e,r,hh⟩
    rw [character, ← zpow_mul, ← zpow_mul, ← zpow_add,
      show b*c + -a*e = 0 by linarith only [z], zpow_zero]
  · obtain ⟨s,hs⟩ := hn 1 1 1 one_ne_zero (by simp) (by simp) 1 0 (Or.inl one_ne_zero)
    exfalso
    apply hs
    have q := van (x⁻¹*s) y⁻¹ (by
      intro a b r
      have ha : a = 0 := not_not.mp fun ne => nontriv ⟨a,b,Or.inl ne,r⟩
      have hb : b = 0 := not_not.mp fun ne => nontriv ⟨a,b,Or.inr ne,r⟩
      simp [character,ha,hb])
    simpa using q

/-- Exact finite test for a whole one-parameter translate. -/
theorem cosetCriterion (F : TorusEquation ι) (x y t : ℂˣ) (a b : ℤ)
    (ht : Function.Injective (fun i : ℤ => t^i)) :
    (∀ j < F.terms.card, F.atPoint (x*(t^j)^a) (y*(t^j)^b) = 0) ↔
      ∀ s : ℂˣ, F.atPoint (x*s^a) (y*s^b) = 0 := by
  refine ⟨fun h s => ?_,fun h j _ => h (t^j)⟩
  let e := fun i => F.first i*a + F.second i*b
  let w := fun i => (t^(e i)).val
  let c := fun i => (F.coeff i : ℂ) * (character x y (F.first i) (F.second i)).val
  let U := fun i => (s^(e i)).val
  have hm : ∀ j < F.terms.card, ∑ i ∈ F.terms, c i * w i ^ j = 0 := by
    intro j hj
    have commute (n : ℤ) : (t^j)^n = (t^n)^j := by
      rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]
    have q := h j hj
    simp only [TorusEquation.atPoint, translateCharacter, Units.val_mul] at q
    simpa only [commute, Units.val_pow_eq_pow_val, w, c, e, mul_assoc] using q
  have he : ∀ i ∈ F.terms, ∀ l ∈ F.terms, w i = w l → U i = U l := by
    intro i _ l _ hw
    have h' : e i = e l := ht (Units.ext hw)
    unfold U
    rw [h']
  simpa only [TorusEquation.atPoint, translateCharacter, Units.val_mul,
    c,e,U,mul_assoc] using momentsOnFibers F.terms w c U hm he

#print axioms cosetCriterion
#print axioms progressionRigidity
#print axioms characterDiff
#print axioms characterProduct
#print axioms propagateZeros
#print axioms baseOnCoset

end EffectiveMordellLangAndChabauty
