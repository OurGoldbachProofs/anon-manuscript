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
variable [FiniteDimensional K V]

theorem rankOneDet (u : V) (l : V →ₗ[K] K) :
    LinearMap.det (LinearMap.id - (LinearMap.toSpanSingleton K V u).comp l) = 1 - l u := by
  let b := Module.finBasis K V
  let c := Module.Basis.singleton Unit K
  rw [← LinearMap.det_toMatrix b, map_sub, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b c b, Matrix.det_one_sub_mul_comm,
    ← LinearMap.toMatrix_comp c b c, Matrix.det_unique]
  simp [LinearMap.toMatrix_apply, c]

def twistedAction (g : (CliffordAlgebra Q)ˣ) : Prop :=
  ∃ f : Module.End K V, (∀ x, ι Q (f x) = involute g.val * ι Q x * (g⁻¹).val) ∧
    involute g.val = LinearMap.det f • g.val

variable [Invertible (2 : K)]

theorem oneReflection (g : (CliffordAlgebra Q)ˣ) (a : V) (ha : ι Q a = g.val) :
    twistedAction g := by
  let := g.invertible
  let : Invertible (ι Q a) := by rwa [ha]
  let : Invertible (Q a) := invertibleOfInvertibleι Q a
  let l := ⅟(Q a) • Q.polarBilin a
  refine ⟨LinearMap.id - (LinearMap.toSpanSingleton K V a).comp l, ?_, ?_⟩
  · intro x
    simp_rw [← invOf_units g, ← ha, involute_ι, neg_mul, ι_mul_ι_mul_invOf_ι,
      ← map_neg, neg_sub]
    rfl
  · rw [rankOneDet, ← ha, involute_ι]
    have h : l a = 2 := by
      change ⅟(Q a) * QuadraticMap.polar Q a a = 2
      rw [QuadraticMap.polar_self, two_nsmul, mul_add, invOf_mul_self, one_add_one_eq_two]
    rw [h, show (1 : K) - 2 = -1 by ring, neg_one_smul]

theorem determinantSign (g : (CliffordAlgebra Q)ˣ) (hg : g ∈ lipschitzGroup Q) :
    twistedAction g := by
  unfold lipschitzGroup at hg
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨a,ha⟩ := hx
    exact oneReflection x a ha
  | inv_mem x hx =>
    obtain ⟨a,ha⟩ := hx
    let := x.invertible
    let : Invertible (ι Q a) := by rwa [ha]
    let : Invertible (Q a) := invertibleOfInvertibleι Q a
    refine oneReflection x⁻¹ (⅟(Q a) • a) ?_
    simp_rw [← invOf_units x, ← ha, invOf_ι]
  | one => exact ⟨LinearMap.id, fun x => by simp, by simp⟩
  | mul y z _ _ hy hz =>
    obtain ⟨f,hf,df⟩ := hy
    obtain ⟨p,hp,dp⟩ := hz
    refine ⟨f.comp p, fun x => ?_, ?_⟩
    · simp only [LinearMap.comp_apply, hf, hp, Units.val_mul, map_mul, mul_inv_rev, mul_assoc]
    · rw [Units.val_mul, map_mul, df, dp, LinearMap.det_comp, smul_mul_assoc,
        mul_smul_comm, smul_smul]

theorem specialAction (g : spinGroup Q) :
    ∃ f : Module.End K V, (∀ v, ι Q (f v) = g.val * ι Q v * (g⁻¹).val) ∧
      LinearMap.det f = 1 := by
  obtain ⟨f,h,d⟩ := determinantSign (spinGroup.toUnits g)
    (spinGroup.units_mem_lipschitzGroup g.property)
  change involute g.val = LinearMap.det f • g.val at d
  rw [spinGroup.involute_eq g.property] at d
  refine ⟨f, fun v => ?_, smul_left_injective K (spinGroup.toUnits g).ne_zero
    (d.symm.trans (one_smul _ _).symm)⟩
  rw [← spinGroup.involute_eq g.property]
  exact h v

def rho (Q : QuadraticForm K V) : spinGroup Q →* Module.End K V where
  toFun g := (specialAction g).choose
  map_one' := by
    apply LinearMap.ext
    intro v
    apply faithful Q
    rw [(specialAction _).choose_spec.1]
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    apply faithful Q
    rw [(specialAction _).choose_spec.1, mul_apply_eq_comp,
      (specialAction g).choose_spec.1, (specialAction h).choose_spec.1, mul_inv_rev]
    simp only [Submonoid.coe_mul, mul_assoc]

theorem rhoDet (g : spinGroup Q) : LinearMap.det (rho Q g) = 1 :=
  (specialAction g).choose_spec.2

theorem rhoConj (g : spinGroup Q) (v : V) :
    ι Q (rho Q g v) = g.val * ι Q v * (g⁻¹).val := (specialAction g).choose_spec.1 v

theorem rhoQuadratic (g : spinGroup Q) (v : V) : Q (rho Q g v) = Q v := by
  have h1 : (g⁻¹).val * g.val = 1 := (spinGroup.toUnits g).inv_val
  have h2 : g.val * (g⁻¹).val = 1 := (spinGroup.toUnits g).val_inv
  apply (algebraMap K (CliffordAlgebra Q)).injective
  rw [← ι_sq_scalar, rhoConj, mul_assoc, ← mul_assoc (g⁻¹).val,
    ← mul_assoc (g⁻¹).val, h1, one_mul, mul_assoc, ← mul_assoc (ι Q v), ι_sq_scalar,
    ← mul_assoc, ← Algebra.commutes, mul_assoc, h2, mul_one]

def spinEven (g : spinGroup Q) : even Q := ⟨g.val, spinGroup.mem_even g.property⟩

theorem spinEquivariance (g : spinGroup Q) (t v : V) (x : even Q) :
    spinEven g * psi Q t v (spinEven g⁻¹ * x) = psi Q t (rho Q g v) x := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, psiVal, psiVal, rhoConj, Subalgebra.coe_mul]
  simp only [spinEven, mul_assoc]

end KugaSatakeCliffordLifting
