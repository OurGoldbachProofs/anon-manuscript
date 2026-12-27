import SerreUniformitySiegelAndNonSplitCartan.SusCFixed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (GL (Fin 2) (ZMod p))}

theorem wild_dichotomy (hd : p ∣ Nat.card H) :
    (∃ a : GL (Fin 2) (ZMod p), H.comap (MulAut.conj a).toMonoidHom ≤ borel (ZMod p)) ∨
    SpecialLinearGroup.toGL.range ≤ H := by
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have ho : orderOf x.val = p := (Subgroup.orderOf_coe x).trans hx
  obtain ⟨a,ha⟩ := conjugate_upper ho
  let g := (MulAut.conj a).symm x.val
  have hg : orderOf g = p := ((MulAut.conj a).symm.orderOf_eq _).trans ho
  have hp : g ^ p = 1 := by simpa only [hg] using pow_orderOf_eq_one g
  have he := upper_power ha hp
  have hn : g.val 0 1 ≠ 0 := by
    intro e
    have eg : g = 1 := he.trans (by rw [e,root,SpecialLinearGroup.transvection_coeff_zero,map_one])
    exact (Fact.out : p.Prime).ne_one (hg.symm.trans (orderOf_eq_one_iff.mpr eg))
  let K := H.comap (MulAut.conj a).toMonoidHom
  have hm : g ∈ K := by
    change MulAut.conj a ((MulAut.conj a).symm x.val) ∈ H
    rw [MulEquiv.apply_symm_apply]
    exact x.property
  rcases upper_dichotomy hn (show root 0 1 zero_ne_one (g.val 0 1) ∈ K from he ▸ hm)
    with h|h
  · exact Or.inl ⟨a,h⟩
  right
  intro y hy
  have hye : GeneralLinearGroup.det y = 1 := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det] at hy
    exact hy
  have hyy : (MulAut.conj a).symm y ∈ SpecialLinearGroup.toGL.range := by
    change a⁻¹ * y * a ∈ SpecialLinearGroup.toGL.range
    rw [SpecialLinearGroup.range_toGL_eq_ker_det]
    change GeneralLinearGroup.det (a⁻¹ * y * a) = 1
    simp [hye]
  have hh : MulAut.conj a ((MulAut.conj a).symm y) ∈ H := h hyy
  rwa [MulEquiv.apply_symm_apply] at hh

theorem two_noncommuting {x y : GL (Fin 2) (ZMod p)}
    (hx : x ∈ H) (hy : y ∈ H) (ho : orderOf x = p) (hp : y ^ p = 1)
    (hn : x * y ≠ y * x) : SpecialLinearGroup.toGL.range ≤ H := by
  have hd : p ∣ Nat.card H := by
    simpa [← Subgroup.orderOf_coe,ho] using orderOf_dvd_natCard (⟨x,hx⟩ : H)
  rcases wild_dichotomy hd with ⟨a,h⟩|h
  · have ht : ∀ z ∈ H, z ^ p = 1 → ∃ t, (MulAut.conj a).symm z = root 0 1 zero_ne_one t := by
      intro z hz hpz
      have hm : (MulAut.conj a).symm z ∈ H.comap (MulAut.conj a).toMonoidHom := by
        change MulAut.conj a ((MulAut.conj a).symm z) ∈ H
        rwa [MulEquiv.apply_symm_apply]
      exact ⟨_,upper_power (h hm) (by rw [← map_pow,hpz,map_one])⟩
    obtain ⟨s,hs⟩ := ht x hx (by simpa only [ho] using pow_orderOf_eq_one x)
    obtain ⟨t,ht⟩ := ht y hy hp
    exfalso
    apply hn
    apply (MulAut.conj a).symm.injective
    rw [map_mul,map_mul,hs,ht,root,root,← map_mul,← map_mul,
      ← SpecialLinearGroup.transvection_add,← SpecialLinearGroup.transvection_add,add_comm]
  · exact h

end SerreUniformitySiegelAndNonSplitCartan.Cartan
