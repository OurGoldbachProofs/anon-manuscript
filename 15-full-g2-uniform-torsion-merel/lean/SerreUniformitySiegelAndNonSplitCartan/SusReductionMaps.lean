import SerreUniformitySiegelAndNonSplitCartan.SusInterfaces
import SerreUniformitySiegelAndNonSplitCartan.SusGSeparation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan

open Matrix
open scoped MatrixGroups commutatorElement

/-- The determinant-one slice of an adelic subgroup. -/
noncomputable abbrev slice (H : Subgroup IntegralGroup) := H ⊓ determinant.ker

noncomputable def slProjection (H : Subgroup IntegralGroup) (p : Nat.Primes)
    {R : Type} [CommRing R] (f : PadicInt p.val →+* R) : slice H →* SL(2, R) :=
  SpecialLinearGroup.toGLKerEquiv.symm.toMonoidHom.comp
    ((((GeneralLinearGroup.map f).comp (Pi.evalMonoidHom LocalGroup p)).comp
      (slice H).subtype).codRestrict _ (by
        intro g
        have he : GeneralLinearGroup.det (g.val p) = 1 :=
          congrFun (MonoidHom.mem_ker.mp g.property.2) p
        change GeneralLinearGroup.det (GeneralLinearGroup.map f (g.val p)) = 1
        rw [GeneralLinearGroup.map_det, he, map_one]))

theorem projectionGL (H : Subgroup IntegralGroup) (p : Nat.Primes)
    {R : Type} [CommRing R] (f : PadicInt p.val →+* R) (g : slice H) :
    SpecialLinearGroup.toGL (slProjection H p f g) = GeneralLinearGroup.map f (g.val p) := by
  apply GeneralLinearGroup.ext
  intro i j
  rfl

theorem commutatorLift (H : Subgroup IntegralGroup) (p : Nat.Primes)
    (hp : 5 ≤ p.val) (full : FullSpecial (H.map (residual p))) :
    Function.Surjective (slProjection H p PadicInt.toZMod) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← (Adelic.quasiSimple hp).2, commutator_def]
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  obtain ⟨x, hx, ex⟩ := full (show SpecialLinearGroup.toGL a ∈
    GeneralLinearGroup.det.ker from SpecialLinearGroup.coeToGL_det a)
  obtain ⟨y, hy, ey⟩ := full (show SpecialLinearGroup.toGL b ∈
    GeneralLinearGroup.det.ker from SpecialLinearGroup.coeToGL_det b)
  have hxy : ⁅x,y⁆ ∈ slice H := by
    refine ⟨Subgroup.commutator_le_self _ (Subgroup.commutator_mem_commutator hx hy), ?_⟩
    change determinant ⁅x,y⁆ = 1
    rw [map_commutatorElement, commutatorElement_def, mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]
  refine ⟨⟨⁅x,y⁆,hxy⟩, SpecialLinearGroup.toGL_injective ?_⟩
  rw [projectionGL, map_commutatorElement]
  change residual p ⁅x,y⁆ = _
  rw [map_commutatorElement, ex, ey]

theorem pAdicResidue {p : ℕ} [Fact p.Prime] (f : PadicInt p →+* ZMod p) (x : PadicInt p) :
    f x = PadicInt.toZMod x := by
  obtain ⟨m, _, hm⟩ := PadicInt.exists_mem_range x
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  obtain ⟨u, hu⟩ := hm
  rw [sub_eq_iff_eq_add.mp hu]
  simp

theorem projectionCompat (H : Subgroup IntegralGroup) (p : Nat.Primes)
    {k : ℕ} (hk : 1 ≤ k) (g : slice H) :
    SpecialLinearGroup.map (ZMod.castHom (dvd_pow_self p.val (show k ≠ 0 by omega))
      (ZMod p.val)) (slProjection H p (PadicInt.toZModPow k) g) =
        slProjection H p PadicInt.toZMod g := by
  apply Subtype.ext
  ext i j
  exact pAdicResidue ((ZMod.castHom (dvd_pow_self p.val (show k ≠ 0 by omega))
    (ZMod p.val)).comp (PadicInt.toZModPow k)) ((g.val p).val i j)

end SerreUniformitySiegelAndNonSplitCartan
