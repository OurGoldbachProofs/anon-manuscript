import TwistCompatibility.Elliptic.Mixed.Localization

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed

open Module LinearMap Submodule
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module F V]

def h (B₀ : Submodule F V) := finrank F V - finrank F B₀

theorem section_rank [FiniteDimensional F V] {B₀ C : Submodule F V} (hc : IsCompl B₀ C) :
    finrank F C = h B₀ ∧ finrank F (V ⧸ B₀) = h B₀ := by
  have a := finrank_add_eq_of_isCompl hc
  have b := B₀.finrank_quotient_add_finrank
  unfold h
  omega

omit [Module F V] in
theorem char_orth [Fintype V] (χ : V → ℚ) (hm : ∀ x y, χ (x+y) = χ x * χ y)
    (x : V) (hx : χ x ≠ 1) : ∑ v, χ v = 0 := by
  have e : χ x * (∑ v, χ v) = ∑ v, χ v := by
    rw [Finset.mul_sum]
    simp_rw [← hm]
    exact Equiv.sum_comp (Equiv.addLeft x) χ
  exact (mul_eq_zero.mp (show (χ x - 1) * (∑ v, χ v) = 0 by
    rw [sub_mul,e,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hx)

/-- Average over any section of the quotient. This formula requires
triviality on the rational part. -/
theorem section_average [FiniteDimensional F V] {B₀ C : Submodule F V} [Fintype C]
    (hc : IsCompl B₀ C) (χ : V → ℚ) (hm : ∀ x y, χ (x+y) = χ x * χ y)
    (hr : ∀ x ∈ B₀, χ x = 1) :
    (if ∀ x, χ x = 1 then (1:ℚ) else 0) = (2^h B₀ : ℚ)⁻¹ * ∑ x : C, χ x := by
  by_cases hs : ∀ x, χ x = 1
  · rw [ite_eq_left hs]
    simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Module.card_eq_pow_finrank (K := F), (section_rank hc).1, ZMod.card, Nat.cast_pow]
    norm_num
  rw [ite_eq_right hs]
  push Not at hs
  obtain ⟨x,hx⟩ := hs
  have hv : x ∈ B₀ ⊔ C := by rw [hc.sup_eq_top]; exact mem_top
  obtain ⟨a,ha,c,hc',rfl⟩ := Submodule.mem_sup.mp hv
  rw [hm,hr a ha,one_mul] at hx
  rw [char_orth (fun x : C => χ x) (fun x y => hm x y) ⟨c,hc'⟩ hx, mul_zero]

def sign (φ : Dual F V) (x : V) : ℚ := if φ x = 0 then 1 else -1

theorem sign_add (φ : Dual F V) (x y : V) : sign φ (x+y) = sign φ x * sign φ y := by
  have calc_sign : ∀ a b : F, (if a+b = 0 then (1:ℚ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide +kernel
  simp only [sign,map_add]
  exact calc_sign _ _

theorem ell_average [FiniteDimensional F V] {B₀ C : Submodule F V} [Fintype C]
    (hc : IsCompl B₀ C) (φ : Dual F V) (hr : φ.domRestrict B₀ = 0) :
    (if finrank F (range φ) = 0 then (1:ℚ) else 0) =
      (2^h B₀ : ℚ)⁻¹ * ∑ x : C, sign φ x := by
  have hr' (x : V) (hx : x ∈ B₀) : sign φ x = 1 := by
    have hφ : φ x = 0 := DFunLike.congr_fun hr ⟨x,hx⟩
    simp [sign,hφ]
  rw [← section_average hc (sign φ) (sign_add φ) hr']
  simp only [Submodule.finrank_eq_zero, range_eq_bot]
  have hz : (∀ x, sign φ x = 1) ↔ φ = 0 := by
    constructor
    · intro hz
      apply LinearMap.ext
      intro x
      by_contra h
      change φ x ≠ 0 at h
      have t := hz x
      norm_num [sign,h] at t
    · rintro rfl x
      simp [sign]
  simp only [hz]

variable {B₀ C : Submodule F V} (hc : IsCompl B₀ C) (ρ : Dual F B₀)

/-- Every old sign prescription extends uniquely once the section signs are chosen. -/
def extend (ψ : Dual F C) : Dual F V :=
  (ρ.coprod ψ).comp (B₀.prodEquivOfIsCompl C hc).symm.toLinearMap

theorem extend_sum (ψ : Dual F C) (x : B₀) (y : C) :
    extend hc ρ ψ (x.val + y.val) = ρ x + ψ y := by
  change (ρ.coprod ψ) ((B₀.prodEquivOfIsCompl C hc).symm
    ((B₀.prodEquivOfIsCompl C hc) (x,y))) = _
  rw [LinearEquiv.symm_apply_apply, LinearMap.coprod_apply]

theorem extend_old (ψ : Dual F C) : (extend hc ρ ψ).domRestrict B₀ = ρ := by
  ext x
  simpa using extend_sum hc ρ ψ x 0

theorem extend_new (ψ : Dual F C) : (extend hc ρ ψ).domRestrict C = ψ := by
  ext x
  simpa using extend_sum hc ρ ψ 0 x

def extensions : Dual F C ≃ {φ : Dual F V // φ.domRestrict B₀ = ρ} where
  toFun ψ := ⟨extend hc ρ ψ,extend_old hc ρ ψ⟩
  invFun φ := φ.val.domRestrict C
  left_inv := extend_new hc ρ
  right_inv := by
    rintro ⟨φ,rfl⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨⟨a,b⟩,rfl⟩ := (B₀.prodEquivOfIsCompl C hc).surjective x
    change extend hc _ _ (a.val + b.val) = φ (a.val + b.val)
    rw [extend_sum,map_add]
    rfl

theorem extend_zero (ψ : Dual F C) : extend hc ρ ψ = 0 ↔ ρ = 0 ∧ ψ = 0 := by
  constructor
  · intro e
    exact ⟨(extend_old hc ρ ψ).symm.trans (by rw [e]; rfl),
      (extend_new hc ρ ψ).symm.trans (by rw [e]; rfl)⟩
  · rintro ⟨rfl,rfl⟩
    ext x
    simp [extend]

include hc in
theorem dual_count [FiniteDimensional F V] [Fintype (Dual F C)] :
    Fintype.card (Dual F C) = 2 ^ h B₀ := by
  rw [Module.card_eq_pow_finrank (K := F)]
  unfold Dual
  rw [Module.finrank_linearMap F F,Module.finrank_self,mul_one,(section_rank hc).1,ZMod.card]

end TwistCompatibility.Elliptic.Mixed
