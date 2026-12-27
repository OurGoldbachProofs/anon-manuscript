import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles
namespace Norms

open Polynomial

/-- The field norm of a polynomial in a power-basis generator. -/
theorem norm_resultant {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (B : PowerBasis K L) (g : K[X]) :
    Algebra.norm K (aeval B.gen g) = (minpoly K B.gen).resultant g := by
  classical
  let E := AlgebraicClosure K
  let f := minpoly K B.gen
  let ι := algebraMap K E
  have hm : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral B.gen)
  have hn : (f.map ι).roots.Nodup :=
    nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K B.gen))
  apply ι.injective
  change algebraMap K E (Algebra.norm K (aeval B.gen g)) =
    ι (f.resultant g f.natDegree g.natDegree)
  rw [Algebra.norm_eq_prod_embeddings, ← resultant_map_map, ← hm.natDegree_map ι,
    resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hm.map ι).leadingCoeff, one_pow,one_mul]
  let T := (f.map ι).roots
  let ev := fun x : E => eval x (g.map ι)
  let e' : (L →ₐ[K] E) ≃ {y // y ∈ T} := B.liftEquiv'
  rw [Fintype.prod_equiv e' (fun σ => σ (aeval B.gen g)) (fun x => ev x.val) (by
    intro σ
    change σ (aeval B.gen g) = eval (σ B.gen) (g.map (algebraMap K E))
    rw [eval_map_algebraMap,aeval_algHom_apply])]
  rw [Finset.prod_mem_multiset T _ ev (fun _ => rfl), Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hn]

variable {p : ℕ} [Fact p.Prime]

theorem reduction_nonzero {g : ℤ_[p][X]} (h : g.IsPrimitive) :
    g.map PadicInt.toZMod ≠ 0 := by
  intro he
  have hd : C (p : ℤ_[p]) ∣ g := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod,RingHom.mem_ker,← coeff_map,he,coeff_zero]
  exact PadicInt.p_nonunit (isPrimitive_iff_isUnit_of_C_dvd.mp h _ hd)

theorem primitive_scale {g : ℚ_[p][X]} (h : g ≠ 0) :
    ∃ (u : ℚ_[p]) (q : ℤ_[p][X]), u ≠ 0 ∧ q.IsPrimitive ∧
      q.natDegree = g.natDegree ∧ g = C u * q.map (algebraMap ℤ_[p] ℚ_[p]) := by
  let _ : NormalizedGCDMonoid ℤ_[p] := Nonempty.some inferInstance
  let q := IsLocalization.integerNormalization (nonZeroDivisors ℤ_[p]) g
  let ι := algebraMap ℤ_[p] ℚ_[p]
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ_[p]) g
  have hinj := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have hb' : ι b ≠ 0 := (map_ne_zero_iff ι hinj).mpr (nonZeroDivisors.ne_zero hb)
  have hq : q ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp h
  have hc : ι q.content ≠ 0 := (map_ne_zero_iff ι hinj).mpr (mt content_eq_zero_iff.mp hq)
  have hh : q.map ι = C (ι b) * g := by
    rw [← smul_eq_C_mul, algebraMap_smul]
    exact he
  refine ⟨(ι b)⁻¹ * ι q.content,q.primPart,mul_ne_zero (inv_ne_zero hb') hc,
    q.isPrimitive_primPart,?_,?_⟩
  · rw [natDegree_primPart, ← natDegree_map_eq_of_injective hinj]
    change (q.map ι).natDegree = _
    rw [hh,natDegree_C_mul hb']
  · change g = C ((ι b)⁻¹ * ι q.content) * q.primPart.map ι
    rw [map_mul,mul_assoc,← Polynomial.map_C,← Polynomial.map_mul,← eq_C_content_mul_primPart,
      hh,← mul_assoc,← map_mul,inv_mul_cancel₀ hb',map_one,one_mul]

end Norms
end K3TranscendentalBrauerAndZeroCycles
end
