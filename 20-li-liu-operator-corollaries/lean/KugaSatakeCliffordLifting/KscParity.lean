import KugaSatakeCliffordLifting.KscRotation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}
open scoped TensorProduct

abbrev Tensors (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (m : ℕ) :=
  ⨂[K] (_ : Fin m), V

def tensorAction (m : ℕ) (f : Module.End K V) : Module.End K (Tensors K V m) :=
  PiTensorProduct.map (fun _ => f)

theorem tensorScalar (m : ℕ) (f : Module.End K V) (c : K) (h : ∀ v, f v = c • v)
    (x : Tensors K V m) : tensorAction m f x = c^m • x := by
  induction x using PiTensorProduct.induction_on with
  | add a b ha hb => rw [map_add, ha, hb, smul_add]
  | smul_tprod r v =>
    rw [map_smul, tensorAction, PiTensorProduct.map_tprod]
    simp only [h]
    rw [MultilinearMap.map_smul_univ _ (fun _ => c) v, smul_comm r]
    simp

def signSpin (p : Plane Q) := circle p (-1) 0 (by ring)

theorem signValue (p : Plane Q) : (signSpin p).val = -1 := by
  change (rotor p (-1) 0).val = -1
  simp [rotor]

theorem signWeight (p : Plane Q) (m : ℕ) (x : Tensors K (even Q) m) :
    tensorAction m (LinearMap.mulLeft K (spinEven (signSpin p))) x = (-1 : K)^m • x := by
  apply tensorScalar
  intro v
  have h : spinEven (signSpin p) = -1 := Subtype.ext (signValue p)
  rw [h,LinearMap.mulLeft_apply,neg_one_mul,neg_one_smul]

variable [FiniteDimensional K V] [Invertible (2 : K)]

theorem signVector (p : Plane Q) (v : V) : rho Q (signSpin p) v = v := by
  have e : (signSpin p)⁻¹ = signSpin p := inv_eq_of_mul_eq_one_right (by
    apply Subtype.ext
    rw [Submonoid.coe_mul, signValue, neg_mul_neg, one_mul, Submonoid.coe_one])
  apply faithful Q
  rw [rhoConj, e, signValue, neg_one_mul, mul_neg_one, neg_neg]

theorem tensorFixed (p : Plane Q) (k : ℕ) (x : Tensors K V k) :
    tensorAction k (rho Q (signSpin p)) x = x := by
  rw [tensorScalar k _ 1 (fun v => by rw [signVector, one_smul]), one_pow, one_smul]

omit [FiniteDimensional K V] in
theorem signVanish {M : Type*} [AddCommMonoid M] [Module K M] (y : M)
    (e : y = (-1:K) • y) : y = 0 := by
  have h : (2:K) • y = 0 := by
    calc
      _ = y + y := two_smul _ _
      _ = (1:K) • y + (-1:K) • y := congrArg₂ (· + ·) (one_smul _ _).symm e
      _ = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
  rw [← inv_smul_smul₀ (Invertible.ne_zero (2:K)) y, h, smul_zero]

theorem oddWall (p : Plane Q) (j : ℕ) (f : V →ₗ[K] Tensors K (even Q) (2*j+1))
    (hf : ∀ g : spinGroup Q, ∀ v, f (rho Q g v) =
      tensorAction _ (LinearMap.mulLeft K (spinEven g)) (f v)) : f = 0 := by
  apply LinearMap.ext
  intro x
  have e := hf (signSpin p) x
  rw [signVector, signWeight, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at e
  exact signVanish (K := K) (f x) e

end KugaSatakeCliffordLifting
