/-
The class equation strategy follows Mathlib's RingTheory.LittleWedderburn,
copyright (c) 2021 Johan Commelin, Apache 2.0, by Johan Commelin and Eric Rodriguez.
Here the scalar tower uses division rings throughout and needs no induction.
-/
import Mathlib.Algebra.Field.IsField
import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.GroupWithZero.Action.Center
import Mathlib.GroupTheory.ClassEquation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Central

open Module Polynomial Fintype

/-- Every proper divisor gives a class size divisible by the top cyclotomic factor. -/
theorem cyclotomicClass {q n d : ℕ} (hq : 1 < q) (hd : d ∈ n.properDivisors) :
    (cyclotomic n ℤ).eval (q : ℤ) ∣ (↑((q ^ n - 1) / (q ^ d - 1)) : ℤ) := by
  have hn1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (Nat.zero_lt_of_lt hq)
  have hd1 : 1 ≤ q ^ d := Nat.one_le_pow _ _ (Nat.zero_lt_of_lt hq)
  push_cast [hn1, hd1]
  apply Int.dvd_div_of_mul_dvd
  have h := eval_dvd (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hd)
    (x := (q : ℤ))
  simpa only [eval_mul, eval_sub, eval_X_pow, eval_one] using h

lemma classEquationBound {q n s : ℕ} (hq : 1 < q)
    (heq : q - 1 + s = q ^ n - 1)
    (hd : (cyclotomic n ℤ).eval (q : ℤ) ∣ (s : ℤ)) : n ≤ 1 := by
  have hn1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (Nat.zero_lt_of_lt hq)
  have ht : (cyclotomic n ℤ).eval (q : ℤ) ∣ (↑(q - 1) : ℤ) + (s : ℤ) := by
    rw [← Nat.cast_add, heq, Nat.cast_sub hn1, Nat.cast_one, Nat.cast_pow]
    have h := eval_dvd (cyclotomic.dvd_X_pow_sub_one n ℤ) (x := (q : ℤ))
    simpa only [eval_sub, eval_X_pow, eval_one] using h
  have h := Int.natAbs_dvd_natAbs.mpr ((Int.dvd_add_left hd).mp ht)
  rw [Int.natAbs_natCast] at h
  by_contra! he
  exact (Nat.le_of_dvd (tsub_pos_of_lt hq) h).not_gt
    (sub_one_lt_natAbs_cyclotomic_eval he hq.ne')

/-- A proper subring of a finite division ring has strictly fewer elements. -/
lemma smaller {D : Type*} [DivisionRing D] [Fintype D] (C : Subring D) [Fintype C]
    (h : C ≠ ⊤) : card C < card D := by
  obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt h.lt_top
  refine card_lt_of_injective_of_notMem _ Subtype.val_injective (?_ : x ∉ _)
  rintro ⟨x, rfl⟩
  exact hx x.2

/-- The class equation over the center. The centralizers are used only as
division rings in the dimension tower. -/
theorem finiteCenter (D : Type*) [DivisionRing D] [Finite D] : Subring.center D = ⊤ := by
  classical
  cases nonempty_fintype D
  let Z := Subring.center D
  let _ : DivisionRing Z := Fintype.divisionRingOfIsDomain Z
  let q := card Z
  let n := finrank Z D
  have hq : 1 < q := one_lt_card
  have hD : card D = q ^ n := Module.card_eq_pow_finrank
  have eqn := Group.card_center_add_sum_card_noncenter_eq_card Dˣ
  rw [card_congr (show _ ≃* Zˣ from Subgroup.centerUnitsEquivUnitsCenter D).toEquiv,
    card_units, card_units, hD] at eqn
  by_contra hZ
  have hn : 1 < n := by
    rw [← Nat.pow_lt_pow_iff_right hq, pow_one, ← hD]
    exact smaller Z hZ
  apply hn.not_ge
  apply classEquationBound hq eqn
  rw [Nat.cast_sum]
  apply Finset.dvd_sum
  intro cls hx
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep cls
  rw [Set.mem_toFinset] at hx
  let C := Subring.centralizer ({↑x} : Set D)
  have hc : C ≠ ⊤ := by
    intro hc
    refine (ConjClasses.mk_bijOn Dˣ).mapsTo (Set.subset_center_units ?_) hx
    exact Subring.centralizer_eq_top_iff_subset.mp hc (Set.mem_singleton _)
  let _ : DivisionRing C := Fintype.divisionRingOfIsDomain C
  let _ : Module Z C := Module.compHom C
    (Subring.inclusion (Subring.center_le_centralizer {(x : D)}))
  have : IsScalarTower Z C D := ⟨fun x y z => mul_assoc _ _ _⟩
  let d := finrank Z C
  have hC : card C = q ^ d := Module.card_eq_pow_finrank
  rw [Set.toFinset_card, ConjClasses.card_carrier,
    ← card_congr (show Cˣ ≃* _ from unitsCentralizerEquiv D x).toEquiv, card_units, card_units,
    hD, hC]
  apply cyclotomicClass hq
  apply Nat.mem_properDivisors.mpr
  refine ⟨⟨_, (finrank_mul_finrank Z C D).symm⟩, ?_⟩
  rw [← Nat.pow_lt_pow_iff_right hq, ← hD, ← hC]
  exact smaller C hc

theorem finiteCommute {D : Type*} [DivisionRing D] [Finite D] (a b : D) : a * b = b * a := by
  have hb : b ∈ Subring.center D := by rw [finiteCenter]; exact Subring.mem_top _
  exact Subring.mem_center_iff.mp hb a

end Central
end CentralSimpleAlgebrasAndCubics
