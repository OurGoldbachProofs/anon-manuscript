import K3TranscendentalBrauerAndZeroCycles.NormResultant
import K3TranscendentalBrauerAndZeroCycles.LocalRadicals

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Norms

open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem unit_valuation {x : ℤ_[p]} (h : IsUnit x) :
    (algebraMap ℤ_[p] ℚ_[p] x).valuation = 0 := by
  rw [PadicInt.algebraMap_apply,PadicInt.valuation_coe]
  suffices ¬ 1 ≤ x.valuation by omega
  rw [← PadicInt.mem_span_pow_iff_le_valuation x h.ne_zero, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    IsLocalRing.mem_maximalIdeal]
  exact fun hh => hh h

theorem resultant_nonzero {K : Type*} [Field K] {f g : K[X]} (hm : f.Monic)
    (hi : Irreducible f) (hg : g ≠ 0) (hd : g.natDegree < f.natDegree)
    {n : ℕ} (hn : g.natDegree ≤ n) : f.resultant g f.natDegree n ≠ 0 := by
  have h : IsCoprime f g := hi.coprime_iff_not_dvd.mpr fun h =>
    hd.not_ge (natDegree_le_of_dvd h hg)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl,hm.coeff_natDegree,one_pow,one_mul]
  exact resultant_ne_zero f g h

theorem resultant_unit {f g : ℤ_[p][X]} (hm : f.Monic)
    (hi : Irreducible (f.map PadicInt.toZMod)) (hg : g.IsPrimitive)
    (hd : g.natDegree < f.natDegree) : IsUnit (f.resultant g) := by
  by_contra h
  have he := Family.residue_zero.mpr h
  rw [← resultant_map_map,← hm.natDegree_map PadicInt.toZMod] at he
  exact resultant_nonzero (hm.map _) hi (reduction_nonzero hg)
    (by rw [hm.natDegree_map]; exact lt_of_le_of_lt natDegree_map_le hd) natDegree_map_le he

theorem inert_valuation {L : Type*} [Field L] [Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] (B : PowerBasis ℚ_[p] L)
    {f : ℤ_[p][X]} (hm : f.Monic) (hi : Irreducible (f.map PadicInt.toZMod))
    (hf : f.map (algebraMap ℤ_[p] ℚ_[p]) = minpoly ℚ_[p] B.gen) (x : L) :
    (f.natDegree : ℤ) ∣ (Algebra.norm ℚ_[p] x).valuation := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨g,hd,hg⟩ := B.exists_eq_aeval x
  have hn : g ≠ 0 := by
    rintro rfl
    simp [hx] at hg
  obtain ⟨u,q,hu,hq,hdq,he⟩ := primitive_scale hn
  have hdim : f.natDegree = B.dim := by
    rw [← hm.natDegree_map (algebraMap ℤ_[p] ℚ_[p]),hf,B.natDegree_minpoly]
  have hv := resultant_unit hm hi hq (by rw [hdq,hdim]; exact hd)
  have hz : algebraMap ℤ_[p] ℚ_[p] (f.resultant q) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hv.ne_zero
  rw [hg,norm_resultant B,← hf,hm.natDegree_map,← hdq,he,
    resultant_C_mul_right,resultant_map_map,Padic.valuation_mul (pow_ne_zero _ hu) hz,
    Padic.valuation_pow,unit_valuation hv, add_zero]
  exact dvd_mul_right _ _

end Norms
end K3TranscendentalBrauerAndZeroCycles
end
