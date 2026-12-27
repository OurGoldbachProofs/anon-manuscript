import KugaSatakeCliffordLifting.KscVolume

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
open QuadraticAlgebra

variable {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B] {d t : K}

theorem rightCongr (e : Quad d ≃ₐ[K] Quad t) (x : Quad d) :
    Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[K] A) e (1 ⊗ₜ[K] x) =
      (1:A) ⊗ₜ[K] e x := rfl

theorem normalizeGenerator (u : K) (hu : u ≠ 0) (h : u*u*d = t) :
    normalizeQuad u hu h omega = u⁻¹ • (omega : Quad t) := by
  change (0 : K) • (1 : Quad t) + (1 : K) • (u⁻¹ • omega) = _
  rw [zero_smul, zero_add, one_smul]

theorem rightImage {n : ℕ} (F : Frame K A (n+2)) (G : Factor (shrink F) B)
    (x : B) : (extendFactor F G).hom (1 ⊗ₜ[K] x) = G.hom x := by
  change joined F G (1 ⊗ₜ[K] x) = _
  rw [joined, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

theorem singletonImage (F : Frame K A 1) : (oneFactor F).hom omega = F.e 0 := by
  change (0 : K) • (1 : A) + (1 : K) • F.e 0 = _
  rw [zero_smul, zero_add, one_smul]

theorem generatorSq (f : Quad d →ₐ[K] A) : f omega * f omega = d • 1 := by
  rw [← map_mul, omega_mul_omega_eq_add, zero_smul, add_zero, map_smul, map_one]

variable [Invertible (2 : K)]

theorem centralFour (D : Orthogonal Q 3) :
    centralAction (evenFour D) omega = volumeFour D := by
  change evenFour D (1 ⊗ₜ[K] omega) = _
  rw [evenFour, AlgEquiv.trans_apply, rightCongr,
    normalizeGenerator]
  change (extendFactor (frame D) (oneFactor (shrink (frame D)))).hom (1 ⊗ₜ[K] _) = _
  rw [rightImage, map_smul, singletonImage, rawFour, inv_smul_smul₀ (neg_ne_zero.mpr (D.regular 0))]

set_option maxHeartbeats 900000 in
theorem centralSix (D : Orthogonal Q 5) :
    centralAction (evenSix D) omega = volumeSix D := by
  change evenSix D (1 ⊗ₜ[K] omega) = _
  rw [evenSix, AlgEquiv.trans_apply, rightCongr,
    normalizeGenerator, AlgEquiv.trans_apply]
  change senary D (Algebra.TensorProduct.assoc K K K _ _ _
    ((1 : quaternionBlock (frame D)) ⊗ₜ[K] (1 : quaternionBlock (shrink (frame D))) ⊗ₜ[K]
      ((scaleSix D)⁻¹ • (omega : Quad ((shrink (shrink (frame D))).q 0))))) = _
  rw [Algebra.TensorProduct.assoc_tmul]
  change (extendFactor (frame D) (extendFactor (shrink (frame D))
    (oneFactor (shrink (shrink (frame D)))))).hom (1 ⊗ₜ[K] (1 ⊗ₜ[K] _)) = _
  rw [rightImage, rightImage, map_smul, singletonImage, rawSix, inv_smul_smul₀ (scaleSixNe D)]

theorem fourSquare (D : Orthogonal Q 3) : volumeFour D * volumeFour D = discFour D • 1 := by
  rw [← centralFour, generatorSq]

theorem sixSquare (D : Orthogonal Q 5) : volumeSix D * volumeSix D = -discSix D • 1 := by
  rw [← centralSix, generatorSq]

variable [CharZero K]

theorem volumeFourCenter (D : Orthogonal Q 3) : volumeFour D ∈ Subalgebra.center K (even Q) := by
  rw [← fourCenter, ← centralFour]
  exact ⟨omega,rfl⟩

theorem volumeSixCenter (D : Orthogonal Q 5) : volumeSix D ∈ Subalgebra.center K (even Q) := by
  rw [← sixCenter, ← centralSix]
  exact ⟨omega,rfl⟩

omit [Invertible (2 : K)] in
theorem complementary (z : A) (r : K) (hr : r ≠ 0) (h : z*z = (r*r) • (1 : A)) :
    let p := (2 : K)⁻¹ • (1 + r⁻¹ • z)
    let q := (2 : K)⁻¹ • (1 - r⁻¹ • z)
    p*p=p ∧ q*q=q ∧ p*q=0 ∧ q*p=0 ∧ p+q=1 := by
  have e : (r⁻¹ • z)*(r⁻¹ • z) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, h, smul_smul, ← mul_inv, inv_smul_smul₀ (mul_ne_zero hr hr)]
  generalize r⁻¹ • z = y at e ⊢
  dsimp
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, sub_mul, mul_add, mul_sub, one_mul,
    mul_one, e]
  constructor
  · module
  exact ⟨by module, by module, by module, by module⟩

end KugaSatakeCliffordLifting
