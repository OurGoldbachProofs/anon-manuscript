import Mathlib
import UniformLangHeight.FiberInequality
import UniformLangHeight.PolarizedDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformLangHeight.ChartDichotomy

variable {G : Type*} [AddCommGroup G]

structure Data (G : Type*) where
  arity : ℕ
  bad : Set (Fin arity → G)
  can : (Fin arity → G) → ℝ
  disc : (Fin arity → G) → ℝ
  ample : (Fin arity → G) → ℝ
  d : ℝ
  ε : ℝ
  C : ℝ

/-- Closed slices and their finite translate intersections have algebraic periods. -/
def AlgebraicPeriods (v : Data G) (alg : AddSubgroup G → Prop) : Prop :=
  ∀ y i S n, alg (TranslateIntersection.periods
    (TranslateIntersection.core S (FiberInequality.line y i ⁻¹' v.bad) n))

def Large (v : Data G) (R : AddSubgroup G) (q : G → ℝ)
    (alg : AddSubgroup G → Prop) (H : ℝ) (b : ℕ) : Prop :=
  FiberInequality.EmptyBoundary R v.bad v.can v.disc v.ample v.ε v.C ∧
  FiberInequality.GeneratedField R q v.disc v.d H ∧
  FiberInequality.SectionBound v.bad v.can v.d H ∧
  FiberInequality.ChartBound R v.bad q v.ample v.ε H ∧
  v.d+2+v.C < H ∧ FiberInequality.ProperCuts v.bad b ∧ AlgebraicPeriods v alg

/-- The complementary bounded-height stratum has a finite torsion subgroup.
Northcott and the multiplication law bound all nonzero heights below. -/
def Small (R : AddSubgroup G) (q : G → ℝ) (alg : AddSubgroup G → Prop)
    (H H₀ η : ℝ) : Prop :=
  H ≤ H₀ ∧ ∃ J, alg J ∧ J ≠ ⊤ ∧ ∀ x ∈ R, q x < η → x ∈ J

theorem control {R : AddSubgroup G} {q : G → ℝ} {alg : AddSubgroup G → Prop}
    {H H₀ η t C : ℝ} {b : ℕ} {S : Set G}
    (alt : Small R q alg H H₀ η ∨ ∃ v, Large v R q alg H b)
    (hq : TranslateIntersection.QuadraticBound q)
    (hS : PolarizedDescent.Generates alg S) (hs : ∀ x ∈ S, x ∈ R ∧ q x ≤ t)
    (ht : 0 ≤ t) (hb : 4^b ≤ C) (hc : H₀ ≤ C*η) : H ≤ C*t := by
  rcases alt with ⟨hh,J,hj,hp,hu⟩ | ⟨v,hv,hd,hk,ha,hh,hcuts,hp⟩
  · by_cases he : η ≤ t
    · exact hh.trans (hc.trans (mul_le_mul_of_nonneg_left he ((by positivity : (0:ℝ) ≤ 4^b).trans hb)))
    · exact (hp (hS J hj fun x hx =>
        hu x (hs x hx).1 (lt_of_le_of_lt (hs x hx).2 (lt_of_not_ge he)))).elim
  · by_contra! h
    have hbt : 4^b*t ≤ H := (mul_le_mul_of_nonneg_right hb ht).trans h.le
    obtain ⟨y,i,n,_,_,hn,hs'⟩ := FiberInequality.fiberConcentration R hv hd hk ha hh hcuts hq ht hbt
    exact hn (hS _ (hp y i _ n) fun x hx => hs' (hs x hx))

/-- A priori finiteness at low height, upgraded by the square law. -/
theorem lowOrbit {X : Type*} (q : X → ℝ) (x : ℕ → X) (h : Function.Injective x)
    (u H : ℝ) (B : ℕ) (hu : 0 ≤ u) (hq : ∀ i, q (x i) = 4^i*u)
    (hn : ∀ S : Finset X, (∀ z ∈ S, q z ≤ H) → S.card ≤ B) : H < 4^B*u := by
  classical
  by_contra! he
  have hs := hn ((Finset.range (B+1)).image x) (by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    rw [hq]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) hu).trans he)
  rw [Finset.card_image_of_injective _ h, Finset.card_range] at hs
  exact (Nat.not_succ_le_self B) hs

end UniformLangHeight.ChartDichotomy

#print axioms UniformLangHeight.ChartDichotomy.control
#print axioms UniformLangHeight.ChartDichotomy.lowOrbit
