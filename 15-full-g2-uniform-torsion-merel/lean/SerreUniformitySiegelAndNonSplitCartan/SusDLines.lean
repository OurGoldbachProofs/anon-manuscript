import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces
import SerreUniformitySiegelAndNonSplitCartan.SusCDickson

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
variable {p : Nat.Primes} {J : Subgroup (ResidualGroup p)}

theorem line_of_upper (h : J ≤ Cartan.borel (ZMod p.val)) : StableLine p J := by
  refine ⟨![1,0], fun e => one_ne_zero (α := ZMod p.val) (congrFun e 0), ?_⟩
  intro g hg
  have hz : g.val 1 0 = 0 := h hg
  refine ⟨g.val 0 0,?_⟩
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hz]

theorem line_of_conjugate (a : ResidualGroup p)
    (h : J.comap (MulAut.conj a).toMonoidHom ≤ Cartan.borel (ZMod p.val)) :
    StableLine p J := by
  obtain ⟨v,hv,ha⟩ := line_of_upper (p := p) h
  refine ⟨a.val *ᵥ v, ?_, ?_⟩
  · exact fun e => hv ((Matrix.mulVec_injective_iff_isUnit.mpr a.isUnit)
      (e.trans (Matrix.mulVec_zero _).symm))
  intro g hg
  have hm : (MulAut.conj a).symm g ∈ J.comap (MulAut.conj a).toMonoidHom := by
    change MulAut.conj a ((MulAut.conj a).symm g) ∈ J
    rwa [MulEquiv.apply_symm_apply]
  obtain ⟨c,hc⟩ := ha _ hm
  have he : g.val * a.val = a.val * ((MulAut.conj a).symm g).val := by
    change g.val * a.val = a.val * ((a⁻¹ * g * a).val)
    exact congrArg Units.val (show g * a = a * (a⁻¹ * g * a) by group)
  exact ⟨c,by rw [mulVec_mulVec,he,← mulVec_mulVec,hc,mulVec_smul]⟩

theorem wild_line (h : p.val ∣ Nat.card J) (hs : ¬FullSpecial J) : StableLine p J := by
  rcases Cartan.wild_dichotomy h with ⟨a,ha⟩|he
  · exact line_of_conjugate a ha
  · rw [SpecialLinearGroup.range_toGL_eq_ker_det] at he
    exact (hs he).elim

end SerreUniformitySiegelAndNonSplitCartan
