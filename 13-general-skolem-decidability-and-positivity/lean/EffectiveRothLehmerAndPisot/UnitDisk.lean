module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

open Polynomial IntermediateField

noncomputable def measureOf (z : ℂ) : ℝ :=
  ((minpoly ℤ z).map (algebraMap ℤ ℂ)).mahlerMeasure

lemma finitePowerOrbit {K : Type*} [Field K] [NumberField K] {a : K}
    (ha : IsIntegral ℤ a) (hb : ∀ f : K →+* ℂ, ‖f a‖ ≤ 1) :
    (Set.range fun n : ℕ => a ^ n).Finite := by
  apply (NumberField.Embeddings.finite_of_norm_le K ℂ 1).subset
  rintro _ ⟨n,rfl⟩
  refine ⟨ha.pow n, fun f => ?_⟩
  rw [map_pow, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hb f)

lemma powerCollision {K : Type*} [Field K] {a : K} (h : a ≠ 0)
    (hf : (Set.range fun n : ℕ => a ^ n).Finite) : ∃ n : ℕ, 0 < n ∧ a ^ n = 1 := by
  by_contra hn
  have inj : Function.Injective fun n : ℕ => a ^ n := by
    apply Function.Injective.of_lt_imp_ne
    intro i j hlt he
    have H : a ^ i * a ^ (j-i) = a ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, he]
    exact hn ⟨j-i, Nat.sub_pos_of_lt hlt, mul_left_cancel₀ (pow_ne_zero i h) H⟩
  exact Set.infinite_range_of_injective inj hf

theorem kronecker_iff {z : ℂ} (hi : IsIntegral ℤ z) (hz : z ≠ 0) :
    measureOf z = 1 ↔ ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  constructor
  · intro h
    let K := ℚ⟮z⟯
    let : NumberField K := {
      to_charZero := ℚ⟮z⟯.charZero
      to_finiteDimensional := adjoin.finiteDimensional hi.tower_top }
    let a : K := ⟨z, mem_adjoin_simple_self ℚ z⟩
    have ai : IsIntegral ℤ a := coe_isIntegral_iff.mp hi
    have lift (f : K →+* ℂ) : f ((aeval a) (minpoly ℤ z)) = (aeval (f a)) (minpoly ℤ z) := by
      conv_rhs => rw [← map_id (p := minpoly ℤ z)]
      exact (minpoly ℤ z).map_aeval_eq_aeval_map (by ext; simp) a
    have hzero : (aeval a) (minpoly ℤ z) = 0 := by
      apply (algebraMap K ℂ).injective
      rw [map_zero, lift]
      exact minpoly.aeval ℤ z
    have hb (f : K →+* ℂ) : ‖f a‖ ≤ 1 := by
      apply norm_root_le_one_of_mahlerMeasure_eq_one (p := minpoly ℤ z) h
      refine mem_aroots.mpr ⟨minpoly.ne_zero hi, ?_⟩
      rw [← lift, hzero, map_zero]
    obtain ⟨n, hn, he⟩ := powerCollision (a := a) (fun h0 => hz (congrArg Subtype.val h0))
      (finitePowerOrbit ai hb)
    exact ⟨n, hn, congrArg (algebraMap K ℂ) he⟩
  · rintro ⟨n, hn, he⟩
    obtain ⟨m, hm, hprim⟩ := IsPrimitiveRoot.exists_pos he hn.ne'
    unfold measureOf
    rw [← cyclotomic_eq_minpoly hprim hm]
    exact cyclotomic_mahlerMeasure_eq_one m

lemma avoid_integer_root {z : ℂ} (hi : IsIntegral ℤ z) (t : ℤ) (hne : z ≠ (t : ℂ)) :
    (minpoly ℤ z).eval t ≠ 0 := by
  intro h
  have hd := (irreducible_X_sub_C t).dvd_symm (minpoly.irreducible hi)
    (dvd_iff_isRoot.mpr h)
  have he := eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd (algebraMap ℤ ℂ) hd)
    (show ((minpoly ℤ z).map (algebraMap ℤ ℂ)).eval z = 0 by
      rw [eval_map_algebraMap, minpoly.aeval])
  apply hne
  simpa [sub_eq_zero] using he

#print axioms finitePowerOrbit
#print axioms powerCollision
#print axioms kronecker_iff
#print axioms avoid_integer_root

end EffectiveRothLehmerAndPisot
