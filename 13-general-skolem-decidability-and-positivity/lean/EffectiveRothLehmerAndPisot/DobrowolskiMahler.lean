module
public import EffectiveRothLehmerAndPisot.DobrowolskiEstimate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot
noncomputable section
open Polynomial Finset Matrix Real

variable {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ}

lemma dob_roots_ordered {f : ℚ[X]} (hm : f.Monic) (hs : f.Separable)
    (hf : (f.map (algebraMap ℚ K)).Splits) :
    ∃ z : Fin f.natDegree → K, Function.Injective z ∧
      (∀ x : K, x ∈ Set.range z ↔ aeval x f = 0) ∧
      f.map (algebraMap ℚ K) = ∏ i, (X - C (z i)) := by
  classical
  let T := (f.aroots K).toFinset
  have ht : T.val = (f.map (algebraMap ℚ K)).roots := by
    rw [show T = _ from rfl, Multiset.toFinset_val, aroots_def, (nodup_roots hs.map).dedup]
  have hc : Fintype.card T = f.natDegree := by
    rw [Fintype.card_coe, ← Finset.card_val, ht, ← hf.natDegree_eq_card_roots,
      hm.natDegree_map]
  let b := (Fintype.equivFinOfCardEq hc).symm
  let z : Fin f.natDegree → K := fun i => (b i).val
  refine ⟨z, Subtype.val_injective.comp b.injective, ?_, ?_⟩
  · intro x
    have hx : x ∈ T ↔ aeval x f = 0 := by
      simp [T, hm.ne_zero]
    rw [← hx]
    constructor
    · rintro ⟨i, rfl⟩
      exact (b i).property
    · intro h
      exact ⟨b.symm ⟨x, h⟩, by simp [z]⟩
  · rw [b.prod_comp (fun x => X - C x.val), Finset.prod_coe_sort T (fun x => X - C x),
      Finset.prod_eq_multiset_prod, ht]
    exact hf.eq_prod_roots_of_monic (hm.map _)

lemma dob_stable (f : ℚ[X]) (z : Fin d → K) (hi : Function.Injective z)
    (hz : ∀ x : K, x ∈ Set.range z ↔ aeval x f = 0) (σ : K ≃ₐ[ℚ] K) :
    ∃ u : Equiv.Perm (Fin d), ∀ i, σ (z i) = z (u i) := by
  have h (i : Fin d) : ∃ j, σ (z i) = z j := by
    have hm : σ (z i) ∈ Set.range z := (hz _).mpr (by
      rw [aeval_algHom_apply, (hz _).mp ⟨i, rfl⟩, map_zero])
    obtain ⟨j, hj⟩ := hm
    exact ⟨j, hj.symm⟩
  choose g hg using h
  have hin : Function.Injective g := by
    intro i j he
    apply hi
    apply σ.injective
    rw [hg, hg, he]
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hin), hg⟩

lemma dob_not_torsion {x : ℂ} {y : K} (hx : x ≠ 0) (ht : ∀ n : ℕ, 0 < n → x ^ n ≠ 1)
    (hm : minpoly ℚ y = minpoly ℚ x) : y ≠ 0 ∧ Function.Injective (fun n : ℕ => y ^ n) := by
  have h (f : ℚ[X]) (hf : aeval y f = 0) : aeval x f = 0 := by
    have hdiv := minpoly.dvd ℚ y hf
    rw [hm] at hdiv
    exact aeval_eq_zero_of_dvd_aeval_eq_zero hdiv (minpoly.aeval ℚ x)
  have hy : y ≠ 0 := by
    intro he
    exact hx (by simpa using h X (by simpa using he))
  have hne (n m : ℕ) (hn : n < m) (he : y ^ n = y ^ m) : False := by
    have hsub : y ^ (m - n) = 1 := by
      rw [pow_sub₀ y hy hn.le, ← he, mul_inv_cancel₀ (pow_ne_zero _ hy)]
    have hxsub := h (X ^ (m - n) - 1) (by simp [hsub])
    rw [map_sub, map_one, aeval_X_pow, sub_eq_zero] at hxsub
    exact ht (m - n) (Nat.sub_pos_of_lt hn) hxsub
  refine ⟨hy, fun n m he => ?_⟩
  exact le_antisymm (le_of_not_gt fun h => hne m n h he.symm)
    (le_of_not_gt fun h => hne n m h he)

lemma dob_from_minpoly [IsGalois ℚ K] {x : ℂ} (hi : IsIntegral ℤ x)
    (hx : x ≠ 0) (ht : ∀ n : ℕ, 0 < n → x ^ n ≠ 1)
    (hs : ((minpoly ℚ x).map (algebraMap ℚ K)).Splits) :
    ∃ a : DobRoots K (minpoly ℚ x).natDegree, a.poly = minpoly ℤ x := by
  have hq : IsIntegral ℚ x := hi.tower_top
  obtain ⟨z, hz, hset, hprod⟩ := dob_roots_ordered (minpoly.monic hq)
    (minpoly.irreducible hq).separable hs
  have hroot (i) : aeval (z i) (minpoly ℚ x) = 0 := (hset _).mp ⟨i, rfl⟩
  have he (i) : minpoly ℚ (z i) = minpoly ℚ x :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hq) (hroot i) (minpoly.monic hq)).symm
  have hfree (i) := dob_not_torsion hx ht (he i)
  refine ⟨{ z := z
            distinct := hz
            nonzero := fun i => (hfree i).1
            free := fun i => (hfree i).2
            integral := ?_
            orbit := ?_
            stable := dob_stable _ z hz hset
            poly := minpoly ℤ x
            factors := ?_ }, rfl⟩
  · intro i
    refine ⟨minpoly ℤ x, minpoly.monic hi, ?_⟩
    have h := hroot i
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, aeval_map_algebraMap] at h
    exact h
  · exact fun i j => (isConjRoot_def.mpr ((he j).trans (he i).symm)).exists_algEquiv
  · intro y
    rw [← aeval_map_algebraMap ℚ, ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
      aeval_def, ← eval_map, hprod, eval_prod]
    simp

lemma dob_as_mahler [CharZero K] (a : DobRoots K d) (e : K →ₐ[ℚ] ℂ) :
    dobMass a e = log (a.poly.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hK : a.poly.map (algebraMap ℤ K) = ∏ i, (X - C (a.z i)) := by
    refine Polynomial.funext (fun x => ?_)
    rw [eval_map, ← aeval_def, a.factors, eval_prod]
    simp
  have hC : a.poly.map (Int.castRingHom ℂ) = ∏ i, (X - C (e (a.z i))) := by
    have hmap : e.toRingHom.comp (algebraMap ℤ K) = Int.castRingHom ℂ := by ext; simp
    rw [← hmap, ← Polynomial.map_map, hK, Polynomial.map_prod]
    simp
  rw [hC, Finset.prod_eq_multiset_prod, prod_mahlerMeasure_eq_mahlerMeasure_prod,
    Multiset.map_map]
  simp only [Function.comp_def, mahlerMeasure_X_sub_C]
  rw [← Finset.prod_eq_multiset_prod, Real.log_prod (by intros; positivity)]
  rfl

lemma dobrowolski_constant_pos :
    0 < 1 / (2048 * (257 : ℝ)^3) := by norm_num

theorem dobrowolski {x : ℂ} (hi : IsIntegral ℤ x)
    (ht : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) (hd : 3 ≤ (minpoly ℚ x).natDegree) :
    let d : ℝ := (minpoly ℚ x).natDegree
    1 / (2048 * (257 : ℝ)^3) * (log (log d) / log d)^3 ≤
      log ((minpoly ℤ x).map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hx : x ≠ 0 := by
    intro h
    simp [h, minpoly.zero] at hd
  let K := (minpoly ℚ x).SplittingField
  have hq : IsIntegral ℚ x := hi.tower_top
  have : IsGalois ℚ K := IsGalois.of_separable_splitting_field
    (minpoly.irreducible hq).separable
  have : CharZero K := Algebra.charZero_of_charZero ℚ K
  let e : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨a, ha⟩ := dob_from_minpoly hi hx ht (IsSplittingField.splits K (minpoly ℚ x))
  have h := dob_lower_orbit a e hd
  rw [dob_as_mahler, ha] at h
  exact h

#print axioms dob_roots_ordered
#print axioms dob_stable
#print axioms dob_not_torsion
#print axioms dob_from_minpoly
#print axioms dob_as_mahler
#print axioms dobrowolski_constant_pos
#print axioms dobrowolski

end
end EffectiveRothLehmerAndPisot
