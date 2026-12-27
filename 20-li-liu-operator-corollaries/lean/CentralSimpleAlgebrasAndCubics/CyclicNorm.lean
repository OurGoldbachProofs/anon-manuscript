import CentralSimpleAlgebrasAndCubics.CyclicMatrices
import CentralSimpleAlgebrasAndCubics.CyclicKummer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic

variable {F : Type*} [Field F]

variable {a b ω : F}

/-- Multiplication by the Kummer generator. -/
def first (a : F) : Module.End F (Kummer a) := Algebra.lmul F _ (alpha a)

/-- The semilinear generator acts as z times the distinguished automorphism. -/
def second (hw : IsPrimitiveRoot ω 3) (z : Kummer a) : Module.End F (Kummer a) :=
  (LinearMap.mulLeft F z).comp (sigma a hw).toLinearMap

theorem first_apply (t : Kummer a) : first a t = alpha a * t := rfl

theorem second_apply (hw : IsPrimitiveRoot ω 3) (z t : Kummer a) :
    second hw z t = z * sigma a hw t := rfl

theorem first_cube (a : F) : first a ^ 3 = algebraMap F _ a := by
  rw [first, ← map_pow, alpha_cube, AlgHom.commutes]

theorem second_cube (ha : ∀ s : F, s^3 ≠ a) (hw : IsPrimitiveRoot ω 3) (z : Kummer a) :
    second hw z ^ 3 = algebraMap F _ (Algebra.norm F z) := by
  ext t
  rw [show 3 = 2 + 1 from rfl, pow_succ, sq, mul_apply_eq_comp, mul_apply_eq_comp,
    second_apply, second_apply, second_apply, map_mul, map_mul, map_mul, sigma_cube,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, Algebra.smul_def,
    norm_orbit ha hw]
  simp only [mul_assoc]

theorem second_first (hw : IsPrimitiveRoot ω 3) (z : Kummer a) :
    second hw z * first a = ω • (first a * second hw z) := by
  ext t
  rw [LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, second_apply, first_apply,
    map_mul, sigma_alpha, second_apply, first_apply, smul_mul_assoc, mul_smul_comm, mul_left_comm]

def representation (ha : ∀ s : F, s^3 ≠ a) (hw : IsPrimitiveRoot ω 3)
    {z : Kummer a} (hz : Algebra.norm F z = b) :
    Symbol a b ω →ₐ[F] Module.End F (Kummer a) :=
  realize (first_cube a) ((second_cube ha hw z).trans (congrArg _ hz)) (second_first hw z)

theorem noncube_nonzero (ha : ∀ s : F, s^3 ≠ a) : a ≠ 0 := by
  simpa using (ha 0).symm

def split_of_norm (ha : ∀ s : F, s^3 ≠ a) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3)
    {z : Kummer a} (hz : Algebra.norm F z = b) : Symbol a b ω ≃ₐ[F] Mat F := by
  let := cubic_finite a
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasisOfFinrankEq F _ (cubic_dim a))
  exact AlgEquiv.ofBijective (e.toAlgHom.comp (representation ha hw hz))
    (matrix_bijective (noncube_nonzero ha) hb hw _)

variable {V : Type*} [AddCommGroup V] [Module F V] {x y : Module.End F V}

/-- Orbit of a vector under the action of the cubic field. -/
def orbit (hx : x^3 = algebraMap F _ a) (v : V) : Kummer a →ₗ[F] V where
  toFun z := evaluate hx z v
  map_add' z t := by rw [map_add, LinearMap.add_apply]
  map_smul' r z := by rw [map_smul, LinearMap.smul_apply]; rfl

theorem orbit_injective (ha : ∀ s : F, s^3 ≠ a) (hx : x^3 = algebraMap F _ a)
    {v : V} (hv : v ≠ 0) : Function.Injective (orbit hx v) := by
  let := Fact.mk (cubic_field ha)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  by_contra h
  have hu := (isUnit_iff_ne_zero.mpr h).map (evaluate hx)
  have h' := congrArg (fun f : Module.End F V => f v) hu.val_inv_mul
  change evaluate hx z v = 0 at hz
  apply hv
  simpa only [mul_apply_eq_comp, hz, map_zero, one_apply_eq_self] using h'.symm

theorem orbit_surjective [FiniteDimensional F V] (hdim : Module.finrank F V = 3)
    (ha : ∀ s : F, s^3 ≠ a) (hx : x^3 = algebraMap F _ a) {v : V} (hv : v ≠ 0) :
    Function.Surjective (orbit hx v) := by
  let := cubic_finite a
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((cubic_dim a).trans hdim.symm)).mp (orbit_injective ha hx hv)

theorem norm_from_orbit (ha : ∀ s : F, s^3 ≠ a) (hw : IsPrimitiveRoot ω 3)
    (hx : x^3 = algebraMap F _ a) (hy : y^3 = algebraMap F _ b)
    (hxy : y * x = ω • (x * y)) {v : V} (hv : v ≠ 0)
    {z : Kummer a} (hz : evaluate hx z v = y v) : Algebra.norm F z = b := by
  have hyz (t : Kummer a) : y (evaluate hx t v) = evaluate hx (sigma a hw t * z) v := by
    rw [← mul_apply_eq_comp, twisted hx hw hxy, map_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, hz]
  have h3 : (y ^ 3) v = evaluate hx (sigma a hw (sigma a hw z * z) * z) v := by
    rw [show 3 = 2 + 1 from rfl, pow_succ, sq, mul_apply_eq_comp, mul_apply_eq_comp,
      ← hz, hyz, hyz]
  have hor : sigma a hw (sigma a hw z * z) * z = algebraMap F _ (Algebra.norm F z) := by
    rw [norm_orbit ha hw, map_mul]
    ac_rfl
  rw [hy, hor, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self] at h3
  exact smul_left_injective F hv h3.symm

theorem norm_of_split (ha : ∀ s : F, s^3 ≠ a) (hw : IsPrimitiveRoot ω 3)
    (e : Symbol a b ω ≃ₐ[F] Mat F) : ∃ z : Kummer a, Algebra.norm F z = b := by
  let f := e.trans Matrix.toLinAlgEquiv'
  have hx : f (X a b ω) ^ 3 = algebraMap F _ a := by rw [← map_pow, cubeX, AlgEquiv.commutes]
  have hy : f (Y a b ω) ^ 3 = algebraMap F _ b := by rw [← map_pow, cubeY, AlgEquiv.commutes]
  have hxy : f (Y a b ω) * f (X a b ω) = ω • (f (X a b ω) * f (Y a b ω)) := by
    rw [← map_mul, braid, map_smul, map_mul]
  obtain ⟨v,hv⟩ := exists_ne (0 : Fin 3 → F)
  obtain ⟨z,hz⟩ := orbit_surjective (by rw [Module.finrank_pi, Fintype.card_fin]) ha hx hv
    (f (Y a b ω) v)
  exact ⟨z, norm_from_orbit ha hw hx hy hxy hv hz⟩

/-- The norm is the determinant norm on F[T]/(T³-a), which is a field by cubic_field. -/
theorem split_iff_norm (ha : ∀ s : F, s^3 ≠ a) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3) :
    Nonempty (Symbol a b ω ≃ₐ[F] Matrix (Fin 3) (Fin 3) F) ↔
      ∃ z : AdjoinRoot (Polynomial.X ^ 3 - Polynomial.C a), Algebra.norm F z = b := by
  constructor
  · rintro ⟨e⟩
    exact norm_of_split ha hw e
  · rintro ⟨z,hz⟩
    exact ⟨split_of_norm ha hb hw hz⟩

end Cyclic
end CentralSimpleAlgebrasAndCubics
end
