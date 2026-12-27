module

public import EffectiveMordellLangAndChabauty.CyclotomicShifts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

open Finset

variable {ι : Type}

/-- The first |S| moments isolate the sums on every fiber, even with
repeated nodes. The test function need only be constant on each fiber. -/
theorem momentsOnFibers (s : Finset ι) (z c u : ι → ℂ)
    (h : ∀ j < s.card, ∑ i ∈ s, c i * z i ^ j = 0)
    (hu : ∀ i ∈ s, ∀ l ∈ s, z i = z l → u i = u l) :
    ∑ i ∈ s, c i * u i = 0 := by
  classical
  let t := s.image z
  let b (w : ℂ) := ∑ i ∈ s with z i = w, c i
  have hm (j : ℕ) (hj : j < t.card) : ∑ w ∈ t, b w * w ^ j = 0 := by
    rw [← h j (hj.trans_le card_image_le)]
    apply sum_image'
    intro i _
    unfold b
    rw [sum_mul]
    exact sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2]
  let e := t.equivFin.symm
  have he : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  have hb : (fun i => b (e i).val) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero he
    intro j
    rw [← hm j.val j.isLt, ← t.sum_attach (fun w => b w * w ^ j.val)]
    exact e.sum_comp (fun w => b w.val * w.val ^ j.val)
  rw [← sum_fiberwise_of_maps_to (t := t) (g := z) (fun i hi => mem_image_of_mem z hi)]
  apply sum_eq_zero
  intro w hw
  have hbw : b w = 0 := by
    simpa [e] using congrFun hb (t.equivFin ⟨w,hw⟩)
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hw
  rw [← zero_mul (u l), ← hbw]
  unfold b
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by
    rw [hu i (mem_filter.mp hi).1 l hl (mem_filter.mp hi).2]

def TorusEquation.noTorsionCoset (F : TorusEquation ι) : Prop :=
  ∀ (x y : ℂˣ) (N : ℕ), N ≠ 0 → x^N = 1 → y^N = 1 →
    ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → ∃ t : ℂˣ, F.atPoint (x*t^a) (y*t^b) ≠ 0

theorem translateCharacter (x y t : ℂˣ) (a b u v : ℤ) :
    character (x*t^u) (y*t^v) a b = character x y a b * t^(a*u+b*v) := by
  simp only [character, mul_zpow, zpow_add, ← zpow_mul]
  rw [mul_comm u a, mul_comm v b]
  exact mul_mul_mul_comm _ _ _ _

/-- In any prescribed direction a pair of terms coalesces at the shifted
point but has different weights in that direction. -/
theorem forcedPair (F : TorusEquation ι) (hn : F.noTorsionCoset)
    {x y : ℂˣ} {N : ℕ} (hN : N ≠ 0) (hx : x^N = 1) (hy : y^N = 1)
    (h : F.atPoint x y = 0) (u v : ℤ) (hd : u ≠ 0 ∨ v ≠ 0) :
    ∃ i ∈ F.terms, ∃ l ∈ F.terms,
      character (x ^ F.terms.card.factorial) (y ^ F.terms.card.factorial)
        (F.first i - F.first l) (F.second i - F.second l) = 1 ∧
      (F.first i - F.first l) * u + (F.second i - F.second l) * v ≠ 0 := by
  obtain ⟨k,hk⟩ := coprimeProgression F.terms.card N hN
  obtain ⟨t,ht⟩ := hn (x^k) (y^k) N hN (by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow])
    (by rw [← pow_mul, mul_comm, pow_mul, hy, one_pow]) u v hd
  let z := fun i => character x y (F.first i) (F.second i)
  let d := F.terms.card.factorial
  let c := fun i => (F.coeff i : ℂ) * (z i).val ^ k
  let w := fun i => ((z i)^d).val
  let U := fun i => (t^(F.first i * u + F.second i * v)).val
  have hm : ∀ j < F.terms.card, ∑ i ∈ F.terms, c i * w i ^ j = 0 := by
    intro j hj
    have hg := galoisShift hN hx hy (hk j hj) h
    simp only [TorusEquation.atPoint, charPower, Units.val_pow_eq_pow_val] at hg
    simpa only [Units.val_pow_eq_pow_val, pow_add, pow_mul, c, w, d, z, mul_assoc] using hg
  by_contra! bad
  apply ht
  have he : ∀ i ∈ F.terms, ∀ l ∈ F.terms, w i = w l → U i = U l := by
    intro i hi l hl hil
    have ee : z i ^ d = z l ^ d := Units.ext hil
    have key := bad i hi l hl (by
      rw [charPower]
      have q : character x y (F.first i - F.first l) (F.second i - F.second l) =
          z i / z l := by
        simp only [z, character, zpow_sub]
        exact div_mul_div_comm _ _ _ _
      rw [q, div_pow]
      exact div_eq_one.mpr ee)
    unfold U
    rw [show F.first i * u + F.second i * v = F.first l * u + F.second l * v by
      linarith only [key]]
  simpa only [TorusEquation.atPoint, translateCharacter, charPower, Units.val_mul,
    Units.val_pow_eq_pow_val, c, U, z, mul_assoc] using momentsOnFibers F.terms w c U hm he

/-- Two independent binomial constraints obtained by simultaneous shifts. -/
theorem twoDirections (F : TorusEquation ι) (hn : F.noTorsionCoset)
    {x y : ℂˣ} {N : ℕ} (hN : N ≠ 0) (hx : x^N = 1) (hy : y^N = 1)
    (h : F.atPoint x y = 0) :
    ∃ i ∈ F.terms, ∃ j ∈ F.terms, ∃ k ∈ F.terms, ∃ l ∈ F.terms,
      let X := x ^ F.terms.card.factorial
      let Y := y ^ F.terms.card.factorial
      let a := F.first i - F.first j
      let b := F.second i - F.second j
      let c := F.first k - F.first l
      let d := F.second k - F.second l
      character X Y a b = 1 ∧ character X Y c d = 1 ∧ a*d - b*c ≠ 0 := by
  obtain ⟨i,hi,j,hj,e,ha⟩ := forcedPair F hn hN hx hy h 1 0 (Or.inl one_ne_zero)
  simp only [mul_one, mul_zero, add_zero] at ha
  obtain ⟨k,hk,l,hl,f,hb⟩ := forcedPair F hn hN hx hy h
    (F.second i - F.second j) (-(F.first i - F.first j)) (Or.inr (neg_ne_zero.mpr ha))
  exact ⟨i,hi,j,hj,k,hk,l,hl,e,f,fun q => hb (by linarith only [q])⟩

#print axioms forcedPair
#print axioms twoDirections
#print axioms momentsOnFibers
#print axioms translateCharacter

end EffectiveMordellLangAndChabauty
