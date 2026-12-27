import KugaSatakeCliffordLifting.KscTrace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}
  {n : ℕ} {D : Orthogonal Q n} {G : LinearMap.BilinForm ℝ (CliffordAlgebra Q)}
  {p : Plane Q}

def cartan (p : Plane Q) (x : CliffordAlgebra Q) :=
  -((bivector p).val * reverse x * (bivector p).val)

theorem cartanProduct (p : Plane Q) (x y : CliffordAlgebra Q) :
    cartan p (x*y) = cartan p y * cartan p x := by
  simp only [cartan, reverse.map_mul, neg_mul_neg]
  rw [← mul_assoc _ _ (bivector p).val, ← mul_assoc _ (bivector p).val,
    mul_assoc _ (bivector p).val (bivector p).val, jSquare, mul_neg_one, neg_mul, neg_mul,
    mul_assoc (bivector p).val (reverse y)]

theorem adjointEven (sig : Signature p D) (h : Adapted D G) (a : even Q)
    (x y : CliffordAlgebra Q) : G (a.val * x) y = G x (cartan p a.val * y) := by
  obtain ⟨a,ha⟩ := a
  induction a, ha using even_induction generalizing y with
  | algebraMap r =>
    simp only [cartan, reverse.commutes, ← Algebra.commutes r, smul_mul_assoc,
      jSquare, smul_neg, neg_neg, one_mul, ← Algebra.smul_def, map_smul, LinearMap.smul_apply]
  | add a b _ _ ha hb =>
    simp only [cartan, add_mul, map_add, LinearMap.add_apply, mul_add, neg_add, ha, hb]
  | ι_mul_ι_mul a b t _ ih =>
    rw [mul_assoc, mul_assoc, metricAdjoint sig h, metricAdjoint sig h, ih,
      cartanProduct, cartanProduct]
    simp only [cartan,reverse_ι,neg_mul_neg,mul_assoc]

theorem metricFormula (sig : Signature p D) (h : Adapted D G) (a : even Q)
    (y : CliffordAlgebra Q) : G a.val y = G 1 (cartan p a.val * y) := by
  simpa only [mul_one] using adjointEven sig h a 1 y

theorem complexAdjoint (sig : Signature p D) (h : Adapted D G)
    (x y : CliffordAlgebra Q) : G ((bivector p).val * x) y = -G x ((bivector p).val * y) := by
  rw [adjointEven sig h, cartan, bivectorReverse, mul_neg, jSquare, neg_neg, one_mul, neg_mul,
    map_neg]

def riemann (p : Plane Q) (tr : CliffordAlgebra Q →ₗ[ℝ] ℝ)
    (x y : CliffordAlgebra Q) := -tr (reverse x * y * (bivector p).val)

theorem riemannFormula (sig : Signature p D) (h : Adapted D G) (x : even Q)
    (y : CliffordAlgebra Q) : riemann p (G 1) x.val y = G ((bivector p).val * x.val) y := by
  rw [riemann, traceCyclic h, complexAdjoint sig h, metricFormula sig h, cartan,
    neg_mul, mul_assoc _ (bivector p).val, ← mul_assoc (bivector p).val (bivector p).val, jSquare, neg_mul,
    one_mul, mul_neg, neg_neg, mul_assoc]

theorem skew (sig : Signature p D) (h : Adapted D G) (x y : even Q) :
    riemann p (G 1) x.val y.val = -riemann p (G 1) y.val x.val := by
  rw [riemannFormula sig h, riemannFormula sig h, complexAdjoint sig h, h.metric.1 x.val]

theorem invariant (sig : Signature p D) (h : Adapted D G) (x y : even Q) :
    riemann p (G 1) (bivector p * x).val (bivector p * y).val =
      riemann p (G 1) x.val y.val := by
  rw [riemannFormula sig h, riemannFormula sig h, Subalgebra.coe_mul, Subalgebra.coe_mul,
    ← mul_assoc, jSquare, neg_one_mul, map_neg, LinearMap.neg_apply, complexAdjoint sig h]

theorem riemannPositive (sig : Signature p D) (h : Adapted D G) (x : even Q) (hx : x ≠ 0) :
    0 < riemann p (G 1) x.val (bivector p * x).val := by
  rw [riemannFormula sig h, Subalgebra.coe_mul, complexAdjoint sig h, ← mul_assoc,
    jSquare, neg_one_mul, map_neg, neg_neg]
  exact h.metric.2 _ (fun e => hx (Subtype.ext e))

theorem realPolarization (sig : Signature p D) :
    ∃ tr : CliffordAlgebra Q →ₗ[ℝ] ℝ, (∀ x y, tr (x*y) = tr (y*x)) ∧
      (∀ x y : even Q, riemann p tr x.val y.val = -riemann p tr y.val x.val) ∧
      (∀ x y : even Q, riemann p tr (bivector p * x).val (bivector p * y).val =
        riemann p tr x.val y.val) ∧
      ∀ x : even Q, x ≠ 0 → 0 < riemann p tr x.val (bivector p * x).val := by
  obtain ⟨G,h⟩ := metricExists D
  exact ⟨G 1,traceCyclic h,skew sig h,invariant sig h,riemannPositive sig h⟩

theorem wrongSide (p : Plane Q) (w : V) (hw : Q w < 0) (a : ℝ)
    (tr : CliffordAlgebra Q →ₗ[ℝ] ℝ) :
    ¬∀ x : even Q, x ≠ 0 →
      0 < tr (reverse x.val * (a • (bivector p).val) * (bivector p * x).val) := by
  intro pos
  have e := pos 1 one_ne_zero
  simp only [Subalgebra.coe_one, mul_one, reverse.map_one, one_mul, smul_mul_assoc, jSquare,
    map_smul, map_neg, smul_eq_mul] at e
  have sq : reverse (pair Q p.u w).val * (pair Q p.u w).val =
      Q w • (1 : CliffordAlgebra Q) := by
    rw [pairVal, reverse.map_mul, reverse_ι, reverse_ι, ← mul_assoc, mul_assoc (ι Q w),
      ι_sq_scalar, p.unitU, map_one, mul_one, ι_sq_scalar, Algebra.algebraMap_eq_smul_one]
  have hn : pair Q p.u w ≠ 0 := by
    intro he
    rw [he, Subalgebra.coe_zero, mul_zero] at sq
    exact (smul_ne_zero hw.ne one_ne_zero) sq.symm
  have hd := pos _ hn
  rw [Subalgebra.coe_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, ← mul_assoc (bivector p).val,
    jSquare,neg_one_mul,mul_neg,sq,map_smul,map_neg,map_smul,smul_eq_mul,smul_eq_mul] at hd
  nlinarith [mul_neg_of_neg_of_pos hw e]

end KugaSatakeCliffordLifting
