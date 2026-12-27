import Mathlib
import EffectiveSUnitAndSubspace.GeometricEstimates
import EffectiveSUnitAndSubspace.ArithmeticCounterexamples

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.SimultaneousPowers

/-! One marked-line estimate for every exponent, including squares. -/

def EvaluationBound (d m X Y coeff : ℝ) : Prop := m * Y ≤ d * X + coeff

def ReducedPowerCount (count Y : ℝ) : Prop := count ≤ Y

def HeightGap (Y gap : ℝ) : Prop := 0 < gap ∧ gap ≤ Y

theorem residual_coefficient {d m : ℝ} (hd : 3 ≤ d) (hm : 2 ≤ m) :
    1/4 ≤ d - 1 - 1/4 - d/m := by
  have hp : 0 < m := by linarith
  have h : d/m ≤ d/2 := by
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num) hm
  linarith

theorem height_uniform {d m X Y count coeff disc supp err : ℝ}
    (hd : 3 ≤ d) (hm : 2 ≤ m) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (input : GeometricEstimates.MovingBoundary d supp disc X count err)
    (rad : ReducedPowerCount count Y)
    (eval : EvaluationBound d m X Y coeff) :
    X ≤ 4 * (disc + supp + err) + 2 * coeff := by
  unfold GeometricEstimates.MovingBoundary at input
  unfold ReducedPowerCount at rad
  unfold EvaluationBound at eval
  have low := mul_le_mul_of_nonneg_right hd hx
  have high := mul_le_mul_of_nonneg_right hm hy
  linarith

theorem exponent_uniform {d m X Y count coeff disc supp err gap : ℝ}
    (hd : 3 ≤ d) (hm : 2 ≤ m) (hx : 0 ≤ X) (nonTorsion : HeightGap Y gap)
    (input : GeometricEstimates.MovingBoundary d supp disc X count err)
    (rad : ReducedPowerCount count Y)
    (eval : EvaluationBound d m X Y coeff) :
    m ≤ (d * (4 * (disc + supp + err) + 2 * coeff) + coeff) / gap := by
  obtain ⟨hgap,hY⟩ := nonTorsion
  have hX := height_uniform hd hm hx (hgap.le.trans hY) input rad eval
  apply (le_div_iff₀ hgap).2
  exact (mul_le_mul_of_nonneg_left hY (by linarith : 0 ≤ m)).trans
    (eval.trans (add_le_add_left (mul_le_mul_of_nonneg_left hX (by linarith)) _))

theorem triples_finite {X Y : Type*} {sol : X × Y × ℕ → Prop}
    {xs : Finset X} {ys : Finset Y} {M : ℕ}
    (bound : ∀ p, sol p → p.1 ∈ xs ∧ p.2.1 ∈ ys ∧ p.2.2 ≤ M) :
    {p | sol p}.Finite := by
  apply (xs.finite_toSet.prod (ys.finite_toSet.prod (Set.finite_Iic M))).subset
  exact fun p hp => bound p hp

theorem torsion_repeat {F : Type*} [Monoid F] (y : F) {q : ℕ} (hq : y^q = 1)
    (m k : ℕ) : y^(m+q*k) = y^m := by rw [pow_add, pow_mul, hq, one_pow, mul_one]

theorem unbounded_triple_counts (d N : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∃ f : Fin N → ℕ × ℕ, Function.Injective f ∧
      ∀ i, 1 < (f i).1 ∧ 3 ≤ (f i).2 ∧ ((f i).1) ^ ((f i).2) = 1 ^ d + c := by
  obtain ⟨c,hc,h⟩ := ArithmeticCounterexamples.many_exponents (N+3) d
  have points (i : Fin N) := h (i.val+3) (by omega) (by omega)
  choose y hy he using points
  refine ⟨c,hc,fun i => (y i, i.val+3),?_,?_⟩
  · intro i j hij
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg Prod.snd hij)
  · exact fun i => ⟨hy i, Nat.le_add_left _ _, he i⟩

end EffectiveSUnitAndSubspace.SimultaneousPowers

#print axioms EffectiveSUnitAndSubspace.SimultaneousPowers.residual_coefficient
#print axioms EffectiveSUnitAndSubspace.SimultaneousPowers.height_uniform
#print axioms EffectiveSUnitAndSubspace.SimultaneousPowers.exponent_uniform
#print axioms EffectiveSUnitAndSubspace.SimultaneousPowers.triples_finite
#print axioms EffectiveSUnitAndSubspace.SimultaneousPowers.torsion_repeat
#print axioms EffectiveSUnitAndSubspace.SimultaneousPowers.unbounded_triple_counts
