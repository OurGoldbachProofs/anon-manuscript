import KugaSatakeCliffordLifting.KscCyclic
import KugaSatakeCliffordLifting.KscPolarization
import KugaSatakeCliffordLifting.KscSymplectic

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

def regularTrace (Q : QuadraticForm ℝ V) : CliffordAlgebra Q →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ _).comp (LinearMap.mul ℝ _)

theorem regularCyclic (x y : CliffordAlgebra Q) :
    regularTrace Q (x*y) = regularTrace Q (y*x) := by
  have h (u v : CliffordAlgebra Q) :
      LinearMap.mul ℝ _ (u*v) = LinearMap.mul ℝ _ u * LinearMap.mul ℝ _ v :=
    LinearMap.ext fun w => mul_assoc u v w
  simp only [regularTrace,LinearMap.comp_apply,h]
  exact LinearMap.trace_mul_comm _ _ _

theorem regularPositive (E : Orthogonal Q n) : 0 < regularTrace Q 1 := by
  let := Module.Finite.of_basis (bladeBasis Q E.b)
  have e : LinearMap.mul ℝ _ (1 : CliffordAlgebra Q) = 1 := LinearMap.ext fun x => one_mul x
  rw [regularTrace,LinearMap.comp_apply,e,LinearMap.trace_one,fullDimension Q E.b]
  positivity

theorem scaleTraces (h : Adapted D G) (x y : even Q) :
    G 1 1 * riemann p (regularTrace Q) x.val y.val =
      regularTrace Q 1 * riemann p (G 1) x.val y.val := by
  let t := G 1 1 • regularTrace Q - regularTrace Q 1 • G 1
  have ht : t 1 = 0 := by simp [t,mul_comm]
  have hc (u v) : t (u*v) = t (v*u) := by
    simp only [t,LinearMap.sub_apply,LinearMap.smul_apply,regularCyclic u v,traceCyclic h u v]
  have e := vanishEven t ht hc (revE x * y * bivector p)
  simp only [t,revE,Subalgebra.coe_mul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at e
  rw [riemann,riemann,mul_neg,mul_neg, sub_eq_zero.mp e]

theorem regularPolarization (sig : Signature p D) :
    (∀ x y : even Q, riemann p (regularTrace Q) x.val y.val =
      -riemann p (regularTrace Q) y.val x.val) ∧
    (∀ x y : even Q, riemann p (regularTrace Q) (bivector p * x).val (bivector p * y).val =
      riemann p (regularTrace Q) x.val y.val) ∧
    ∀ x : even Q, x ≠ 0 → 0 < riemann p (regularTrace Q) x.val (bivector p * x).val := by
  obtain ⟨G,h⟩ := metricExists D
  have pos := h.metric.2 1 one_ne_zero
  refine ⟨fun x y => mul_left_cancel₀ pos.ne' ?_,fun x y => mul_left_cancel₀ pos.ne' ?_,
    fun x hx => (mul_pos_iff_of_pos_left pos).mp ?_⟩
  · rw [mul_neg, scaleTraces h, scaleTraces h,skew sig h,mul_neg]
  · rw [scaleTraces h,scaleTraces h,invariant sig h]
  · rw [scaleTraces h]
    exact mul_pos (regularPositive D) (riemannPositive sig h x hx)

end KugaSatakeCliffordLifting
