import Mathlib
import EffectiveSUnitAndSubspace.GeometricEstimates
import EffectiveSUnitAndSubspace.OsculatingFlags

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.JetProximity

/-! The slack in the proximity inequality is assigned before computing the
exceptional loci. Column bounds are local, so no global choice of local parameters
is assumed. -/

variable {V Q : Type*} {n : ℕ}

def LocalJetEstimate (p : Finset V) (logdet norm prox err : V → ℝ)
    (jet : V → Fin n → ℝ) : Prop :=
  ∀ v ∈ p, logdet v ≤ (n : ℝ) * norm v - prox v + ∑ j, jet v j + err v

def JetOrders (p : Finset V) (jet : V → Fin n → ℝ) (short : ℝ) : Prop :=
  ∀ j, ∑ v ∈ p, jet v j ≤ (n : ℝ) * short

def HeightComparison (h H slope err : ℝ) : Prop :=
  H ≤ slope * h + err

theorem jet_loss (p : Finset V) {logdet norm prox err : V → ℝ}
    {jet : V → Fin n → ℝ} {short : ℝ}
    (pf : ∑ v ∈ p, logdet v = 0)
    (jets : LocalJetEstimate p logdet norm prox err jet)
    (orders : JetOrders p jet short) :
    ∑ v ∈ p, prox v ≤
      (n : ℝ) * (∑ v ∈ p, norm v) + (n : ℝ)^2 * short + ∑ v ∈ p, err v := by
  rw [sq, mul_assoc (n : ℝ) (n : ℝ)]
  exact OsculatingFlags.product_formula_bound p logdet norm prox err jet pf jets _ orders

theorem absorption {h H t a b m c e r prox : ℝ} (h0 : 0 ≤ h) (t0 : 0 ≤ t)
    (comparison : HeightComparison h H a b)
    (choice : m^2 * t * a ≤ e/2) (eps : 0 < e)
    (lower : (m + e) * h ≤ prox)
    (upper : prox ≤ m * h + m^2 * (t * H + c) + r) :
    h ≤ 2 * (m^2 * (t*b+c) + r) / e := by
  have h₁ := mul_le_mul_of_nonneg_right choice h0
  have h₂ := mul_le_mul_of_nonneg_left comparison (mul_nonneg (sq_nonneg m) t0)
  apply (le_div_iff₀ eps).2
  linarith

theorem chart_bound {ld eu md loss : Q → ℝ} {H a b t C B R short e : ℝ}
    (p : Finset V) {logdet norm prox err : V → ℝ} {jet : V → Fin n → ℝ}
    (cot : GeometricEstimates.CotangentDeterminant ld eu H t C)
    (change : GeometricEstimates.MetricChange ld md eu loss B)
    (dual : GeometricEstimates.LatticeTransference md short R)
    (pf : ∑ v ∈ p, logdet v = 0) (jets : LocalJetEstimate p logdet norm prox err jet)
    (orders : JetOrders p jet short)
    (h0 : 0 ≤ ∑ v ∈ p, norm v) (t0 : 0 ≤ t)
    (comparison : HeightComparison (∑ v ∈ p, norm v) H a b)
    (choice : (n : ℝ)^2 * t * a ≤ e/2) (eps : 0 < e)
    (lower : ((n : ℝ) + e) * (∑ v ∈ p, norm v) ≤ ∑ v ∈ p, prox v) :
    ∑ v ∈ p, norm v ≤
      2 * ((n : ℝ)^2 * (t*b+(C+B+R)) + ∑ v ∈ p, err v) / e := by
  have small := GeometricEstimates.mixed_basis cot change dual
  have hs : short ≤ t * H + (C+B+R) := by linarith
  apply absorption h0 t0 comparison choice eps lower
  exact (jet_loss p pf jets orders).trans
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) _) _)

/-- Given a coordinate lift, one nonzero coordinate produces a linear equation
for the point. This is used on every point returned by bounded-height enumeration. -/
theorem point_equation {F : Type*} [Field F] (hn : 2 ≤ n) (x : Fin n → F) (hx : x ≠ 0) :
    ∃ L : Fin n → F, L ≠ 0 ∧ ∑ i, L i * x i = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_ne
    (s := (Finset.univ : Finset (Fin n))) (by simp; omega) i
  refine ⟨fun k => (if k = j then x i else 0) - (if k = i then x j else 0), ?_, ?_⟩
  · intro h
    have hg := congrFun h j
    simp [hj, hi] at hg
  · simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
    simp [mul_comm]

end EffectiveSUnitAndSubspace.JetProximity

#print axioms EffectiveSUnitAndSubspace.JetProximity.jet_loss
#print axioms EffectiveSUnitAndSubspace.JetProximity.absorption
#print axioms EffectiveSUnitAndSubspace.JetProximity.chart_bound
#print axioms EffectiveSUnitAndSubspace.JetProximity.point_equation
