import KugaSatakeCliffordLifting.KscClifford

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}

variable {d : K}

def scaledPairs (f : V →ₗ[K] W) (hd : d ≠ 0) (h : ∀ x, R (f x) = d * Q x) :
    EvenHom Q (even R) where
  bilin := d⁻¹ • (((even.ι R).bilin.comp f).compl₂ f)
  contract x := by
    change d⁻¹ • (even.ι R).bilin (f x) (f x) = _
    rw [EvenHom.contract, h, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel_left₀ hd,
      Algebra.algebraMap_eq_smul_one]
  contract_mid x y z := by
    change (d⁻¹ • (even.ι R).bilin (f x) (f y)) * (d⁻¹ • (even.ι R).bilin (f y) (f z)) =
      Q y • d⁻¹ • (even.ι R).bilin (f x) (f z)
    rw [smul_mul_assoc, mul_smul_comm, EvenHom.contract_mid, h, ← smul_smul,
      inv_smul_smul₀ hd, smul_comm]

def simHom (f : V →ₗ[K] W) (hd : d ≠ 0) (h : ∀ x, R (f x) = d * Q x) :
    even Q →ₐ[K] even R :=
  even.lift Q (scaledPairs f hd h)

theorem simPair (f : V →ₗ[K] W) (hd : d ≠ 0) (h : ∀ x, R (f x) = d * Q x) (x y : V) :
    simHom f hd h (pair Q x y) = d⁻¹ • pair R (f x) (f y) :=
  even.lift_ι Q (scaledPairs f hd h) x y

def similarity (f : V ≃ₗ[K] W) (hd : d ≠ 0) (h : ∀ x, R (f x) = d * Q x) :
    even Q ≃ₐ[K] even R :=
  AlgEquiv.ofAlgHom (simHom f.toLinearMap hd h)
    (simHom f.symm.toLinearMap (inv_ne_zero hd) (Q := R) (R := Q)
      (fun y => by have e := h (f.symm y); rw [f.apply_symm_apply] at e; rw [e, inv_mul_cancel_left₀ hd]; rfl))
    (by
      ext x y : 4
      simp [simHom, even.lift_ι, scaledPairs, hd])
    (by
      ext x y : 4
      simp [simHom, even.lift_ι, scaledPairs, hd])

theorem similarityPair (f : V ≃ₗ[K] W) (hd : d ≠ 0) (h : ∀ x, R (f x) = d * Q x)
    (x y : V) : similarity f hd h (pair Q x y) = d⁻¹ • pair R (f x) (f y) :=
  simPair f.toLinearMap hd h x y

theorem orientedPlane (f : V ≃ₗ[K] W) (hd : d ≠ 0) (h : ∀ x, R (f x) = d * Q x)
    (x y : V) (u v : W) (a b : K) (ha : f x = a • u + b • v)
    (hb : f y = (-b) • u + a • v) (hs : a^2 + b^2 = d)
    (hu : R u = 1) (hv : R v = 1) (ho : R.IsOrtho u v) :
    similarity f hd h (pair Q x y) = pair R u v := by
  have huv : pair R v u = -pair R u v := Subtype.ext (ι_mul_ι_comm_of_isOrtho ho.symm)
  have hu' : pair R u u = 1 := by rw [pair, EvenHom.contract, hu, map_one]
  have hv' : pair R v v = 1 := by rw [pair, EvenHom.contract, hv, map_one]
  rw [similarityPair, ha, hb]
  apply (inv_smul_eq_iff₀ hd).mpr
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, huv, hu', hv', ← hs]
  module

theorem psiStep (v a b t : V) (x : even Q) :
    psi Q t v (pair Q a b * x) = pair Q v a * psi Q t b x := by
  apply Subtype.ext
  change ι Q v * (ι Q a * ι Q b * x.val) * ι Q t = ι Q v * ι Q a * (ι Q b * x.val * ι Q t)
  simp only [mul_assoc]

theorem psiScalar (v t : V) (r : K) :
    psi Q t v (algebraMap K (even Q) r) = r • pair Q v t := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  congr 1
  apply Subtype.ext
  rw [psiVal, Subalgebra.coe_one, mul_one]
  rfl

theorem intertwine (f : V ≃ₗ[K] W) (hd : d ≠ 0) (h : ∀ x, R (f x) = d * Q x)
    (t v : V) (x : even Q) :
    similarity f hd h (psi Q t v x) = d⁻¹ • psi R (f t) (f v) (similarity f hd h x) := by
  obtain ⟨x,hx⟩ := x
  induction x, hx using even_induction generalizing v with
  | algebraMap r =>
    change similarity f hd h (psi Q t v (algebraMap K _ r)) =
      d⁻¹ • psi R (f t) (f v) (similarity f hd h (algebraMap K _ r))
    rw [psiScalar, map_smul, similarityPair, AlgEquiv.commutes, psiScalar, smul_comm]
  | add x y hx hy ih jh =>
    change similarity f hd h (psi Q t v (⟨x,hx⟩ + ⟨y,hy⟩)) =
      d⁻¹ • psi R (f t) (f v) (similarity f hd h (⟨x,hx⟩ + ⟨y,hy⟩))
    rw [map_add, map_add, ih, jh, map_add, map_add, smul_add]
  | ι_mul_ι_mul a b x hx ih =>
    change similarity f hd h (psi Q t v (pair Q a b * ⟨x,hx⟩)) =
      d⁻¹ • psi R (f t) (f v) (similarity f hd h (pair Q a b * ⟨x,hx⟩))
    rw [psiStep, map_mul, similarityPair, ih, map_mul, similarityPair]
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, psiStep]

end KugaSatakeCliffordLifting
