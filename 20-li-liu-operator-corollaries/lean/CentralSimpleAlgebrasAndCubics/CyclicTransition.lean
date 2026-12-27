import CentralSimpleAlgebrasAndCubics.CyclicFormula

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic
variable {F : Type*} [Field F] {a b c ω : F}

lemma twist_cube (ha : ∀ s : F, s^3 ≠ a) (hw : IsPrimitiveRoot ω 3) (z : Kummer a) :
    (evaluate (cubeX a b ω) z * Y a b ω)^3 =
      algebraMap F _ (Algebra.norm F z * b) := by
  let f := evaluate (cubeX a b ω)
  let y := Y a b ω
  let s := sigma a hw
  have t (u : Kummer a) : y * f u = f (s u) * y :=
    twisted (cubeX a b ω) hw (braid a b ω) _
  calc
    _ = f (z * s z * s (s z)) * y^3 := by
      change (f z * y)^3 = _
      rw [map_mul,map_mul,show 3 = 2+1 from rfl,pow_succ,pow_succ y,sq,sq,
        mul_assoc (f z) y,← mul_assoc y,t, mul_assoc (f (s z)), ← mul_assoc (f z),
        mul_assoc _ (y*y),← mul_assoc (y*y),mul_assoc y y,t,← mul_assoc y,t]
      simp only [mul_assoc]
    _ = _ := by
      rw [← norm_orbit ha hw,AlgHom.commutes,show y^3 = algebraMap F _ b from cubeY ..,
        map_mul]

theorem multiply_norm (ha : ∀ s : F, s^3 ≠ a) (hb : b ≠ 0) (hc : c ≠ 0)
    (hw : IsPrimitiveRoot ω 3) {z : Kummer a} (h : Algebra.norm F z * b = c) :
    Nonempty (Symbol a c ω ≃ₐ[F] Symbol a b ω) := by
  let f := evaluate (cubeX a b ω)
  have comm : f z * X a b ω = X a b ω * f z := by
    have e : f (alpha a) = X a b ω := evaluate_alpha _
    exact e ▸ (show f z * f (alpha a) = f (alpha a) * f z by rw [← map_mul,mul_comm, map_mul])
  have hxy : f z * Y a b ω * X a b ω = ω • (X a b ω * (f z * Y a b ω)) := by
    rw [mul_assoc,braid,mul_smul_comm,← mul_assoc,comm,mul_assoc]
  let g := realize (cubeX a b ω) ((twist_cube (b := b) ha hw z).trans (congrArg _ h)) hxy
  have hn := noncube_nonzero ha
  let := simple hn hc hw
  let := nonzero a b hw.pow_eq_one
  let := Module.Finite.of_basis (basis hn hc hw)
  let := Module.Finite.of_basis (basis hn hb hw)
  exact ⟨AlgEquiv.ofBijective g ⟨g.toRingHom.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((dimension hn hc hw).trans (dimension hn hb hw).symm)
      (f := g.toLinearMap)).mp g.toRingHom.injective⟩⟩

/-- Change of coordinates on the overlap of two symbol presentations. -/
theorem transition (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hw : IsPrimitiveRoot ω 3)
    {u v t : F} (e : b*c = u^3+a*v^3+a^2*t^3-3*a*u*v*t) :
    Nonempty (Symbol a b ω ≃ₐ[F] Symbol a c⁻¹ ω) := by
  by_cases h : ∃ s : F, s^3 = a
  · obtain ⟨s,hs⟩ := h
    exact ⟨(split_left ha hb hw hs).trans (split_left ha (inv_ne_zero hc) hw hs).symm⟩
  push Not at h
  apply multiply_norm h (inv_ne_zero hc) hb hw (z := triple a u v t)
  rw [norm_triple h hw,← e,mul_inv_cancel_right₀ hc]
end Cyclic

end CentralSimpleAlgebrasAndCubics
