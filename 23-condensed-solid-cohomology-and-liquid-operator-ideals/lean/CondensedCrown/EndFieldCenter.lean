import CondensedCrown.EndCenter

/-! Transporting the center through a central localization. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


variable {R S : Type*} [Ring R] [Ring S]
variable (e : R →+* S) (hu : IsUnit (p : S))
  (hd : ∀ x, ∃ n : ℕ, ∃ a, e a = p^n • x)

lemma central_scale (n : ℕ) (x y : S) :
    x * ((p : S)^n * y) = (p : S)^n * (x*y) := by
  rw [← mul_assoc,← ((Nat.cast_commute p x).pow_left n).eq,mul_assoc]

include hu hd in
lemma center_forward (z : Subring.center R) : e z.val ∈ Subring.center S := by
  rw [Subring.mem_center_iff]
  intro x
  obtain ⟨n,a,ha⟩ := hd x
  rw [nsmul_eq_mul,Nat.cast_pow] at ha
  apply (hu.pow n).mul_left_cancel
  rw [← mul_assoc,← ha,← central_scale,← ha,← map_mul,← map_mul,
    Subring.mem_center_iff.mp z.property]

def centerMap (e : R →+* S) (hu : IsUnit (p : S))
    (hd : ∀ x, ∃ n : ℕ, ∃ a, e a = p^n • x) : Subring.center R →+* Subring.center S :=
  (e.comp (Subring.center R).subtype).codRestrict _ (center_forward e hu hd)

include hu hd in
lemma center_clear (hi : Function.Injective e) (x : Subring.center S) :
    ∃ n : ℕ, ∃ z, centerMap e hu hd z = p^n • x := by
  obtain ⟨n,a,ha⟩ := hd x.val
  rw [nsmul_eq_mul,Nat.cast_pow] at ha
  have h : a ∈ Subring.center R := by
    rw [Subring.mem_center_iff]
    intro y
    apply hi
    rw [map_mul,map_mul,ha,central_scale,Subring.mem_center_iff.mp x.property,mul_assoc]
  refine ⟨n,⟨a,h⟩,Subtype.ext ?_⟩
  rw [nsmul_eq_mul,Subring.coe_mul,Subring.coe_natCast,Nat.cast_pow]
  exact ha

include hu in
lemma center_unit : IsUnit (p : Subring.center S) := by
  let u := hu.unit
  have hm : (↑u⁻¹ : S) ∈ Subring.center S := by
    rw [Subring.mem_center_iff]
    intro x
    exact (show Commute x (↑u : S) from (Nat.cast_commute p x).symm).units_inv_right.eq
  apply IsUnit.of_mul_eq_one (⟨↑u⁻¹,hm⟩ : Subring.center S)
  apply Subtype.ext
  exact u.mul_inv

open scoped nonZeroDivisors

theorem field_iso {T : Type*} [CommRing T] [Fact p.Prime] (f : ℤ_[p] →+* T)
    (hi : Function.Injective f) (hu : IsUnit (p : T))
    (hd : ∀ x, ∃ n : ℕ, ∃ a, f a = p^n • x) : Nonempty (T ≃+* ℚ_[p]) := by
  have h (y : ℤ_[p]⁰) : IsUnit (f y) := by
    have hy := mem_nonZeroDivisors_iff_ne_zero.mp y.property
    rw [PadicInt.unitCoeff_spec hy,map_mul,map_pow,map_natCast]
    exact ((PadicInt.unitCoeff hy).isUnit.map f).mul (hu.pow _)
  let g : ℚ_[p] →+* T := IsLocalization.lift h
  have hg : Function.Injective g := by
    apply (IsLocalization.lift_injective_iff h).mpr
    intro x y
    rw [(IsFractionRing.injective ℤ_[p] ℚ_[p]).eq_iff,hi.eq_iff]
  refine ⟨(RingEquiv.ofBijective g ⟨hg,?_⟩).symm⟩
  intro x
  obtain ⟨n,a,ha⟩ := hd x
  rw [nsmul_eq_mul,Nat.cast_pow] at ha
  have hp : (p : ℚ_[p]) ^ n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  refine ⟨((p : ℚ_[p])^n)⁻¹ * algebraMap ℤ_[p] ℚ_[p] a,?_⟩
  apply (hu.pow n).mul_left_cancel
  rw [← ha,← map_natCast g p,← map_pow,← map_mul,← mul_assoc,mul_inv_cancel₀ hp,one_mul]
  exact IsLocalization.lift_eq h _

include hu hd in
theorem identify_center [Fact p.Prime] (hi : Function.Injective e)
    (c : Subring.center R ≃+* ℤ_[p]) : Nonempty (Subring.center S ≃+* ℚ_[p]) := by
  have h : Function.Injective (centerMap e hu hd) := by
    intro x y he
    exact Subtype.ext (hi (congrArg Subtype.val he))
  refine field_iso ((centerMap e hu hd).comp c.symm.toRingHom)
    (h.comp c.symm.injective) (center_unit hu) (fun x => ?_)
  obtain ⟨n,z,hz⟩ := center_clear e hu hd hi x
  refine ⟨n,c z,?_⟩
  change centerMap e hu hd (c.symm (c z)) = _
  rw [RingEquiv.symm_apply_apply,hz]

end CondensedCrown.Corona
