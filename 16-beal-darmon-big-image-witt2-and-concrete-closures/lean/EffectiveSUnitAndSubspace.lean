import Mathlib
import EffectiveSUnitAndSubspace.ArithmeticInputs
import EffectiveSUnitAndSubspace.ArithmeticCounterexamples
import EffectiveSUnitAndSubspace.UnitCharacterFibres
import EffectiveSUnitAndSubspace.DescentCertificates
import EffectiveSUnitAndSubspace.GeometricEstimates
import EffectiveSUnitAndSubspace.OsculatingFlags
import EffectiveSUnitAndSubspace.DifferentialSpan
import EffectiveSUnitAndSubspace.JetProximity
import EffectiveSUnitAndSubspace.ResidueComparison
import EffectiveSUnitAndSubspace.FactorPartitions
import EffectiveSUnitAndSubspace.UnitOrbitLattices
import EffectiveSUnitAndSubspace.PowerCurveCuts
import EffectiveSUnitAndSubspace.MinimalRatioBounds
import EffectiveSUnitAndSubspace.SimultaneousPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace

/-! Conditional assembly of the chart calculations. The point type can be
restricted to the solutions under consideration. -/

variable {X W I F T : Type*} [Fintype I] [Field F] [Monoid T]

theorem general_type_at_solution {a : I → F} {big : Prop}
    (geometry : GeometricEstimates.TorusAlternative (T := T) big a)
    (clean : UnitCharacterFibres.NoSubsum a) : big := by
  rcases geometry with h | ⟨χ,⟨i,hi⟩,eq⟩
  · exact h
  · exact (hi (UnitCharacterFibres.fixed_characters (χ := χ) eq clean i)).elim

/-- On a positive dimensional piece the height comparison is needed only when
the chosen compactification is of log general type. -/
theorem positive_piece {a : I → F} {big : Prop} {k : ℕ}
    {h logK delta N B C E S : ℝ}
    (geometry : GeometricEstimates.TorusAlternative (T := T) big a)
    (clean : UnitCharacterFibres.NoSubsum a)
    (sectionBound : big → GeometricEstimates.ResolvedHeight k h logK E)
    (input : GeometricEstimates.TruncatedVojta logK delta N h (1 / (2 * (k : ℝ))) C)
    (model : GeometricEstimates.GoodReduction N S B) :
    h ≤ 2 * ((k : ℝ) * (delta + S + B + C) + E) :=
  GeometricEstimates.unit_chart (sectionBound (general_type_at_solution geometry clean))
    input model

/-- Normalizing the constant in a chart by the support and discriminant budget. -/
theorem normalize_chart {k budget c h : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hb : 1 ≤ budget) (upper : h ≤ k * (budget - 1) + c) :
    h ≤ (k+c) * budget := by
  linarith [mul_le_mul_of_nonneg_left hb hc]

theorem height_enumeration [DecidableEq W] {dim : W → ℕ} {child : W → Finset W}
    {mem : W → X → Prop} {height : X → ℝ} {test : X → Prop} [DecidablePred test]
    {cost : W → ℕ} {budget : ℝ} (hb : 0 ≤ budget) (w : W)
    (drop : DescentCertificates.Decreases dim child)
    (includeAll : ∀ x, test x → mem w x)
    (step : ∀ z x, DescentCertificates.InChart mem child z x →
      height x ≤ cost z * budget)
    (pool : Finset X) (north : GeometricEstimates.EffectiveNorthcott height
      (DescentCertificates.bound child cost (dim w) w * budget) pool) (x : X) :
    x ∈ pool.filter test ↔ test x := by
  apply DescentCertificates.exact_filter
  intro y hy
  apply north
  exact DescentCertificates.global_estimate (budget := fun _ => budget)
    drop step (includeAll y hy) hb

/-- Local bounded-height point lists are turned into linear equations in the
same format as the equations for non-spanning pieces. -/
theorem linear_output {n : ℕ} [DecidableEq W] [DecidableEq F] (hn : 2 ≤ n)
    {dim : W → ℕ} {child : W → Finset W} (drop : DescentCertificates.Decreases dim child)
    (w : W) {mem : W → (Fin n → F) → Prop} {bad : (Fin n → F) → Prop}
    (points forms : W → Finset (Fin n → F))
    (step : ∀ v x, DescentCertificates.InChart mem child v x → bad x →
      x ∈ points v ∨ ∃ l ∈ forms v, l ≠ 0 ∧ ∑ i, l i*x i = 0) :
    ∃ result : Finset (Fin n → F), (∀ l ∈ result, l ≠ 0) ∧
      ∀ x, x ≠ 0 → mem w x → bad x → ∃ l ∈ result, ∑ i, l i*x i = 0 := by
  classical
  have point (x : Fin n → F) : ∃ l : Fin n → F,
      x ≠ 0 → l ≠ 0 ∧ ∑ i, l i * x i = 0 := by
    by_cases hx : x = 0
    · exact ⟨0, fun h => (h hx).elim⟩
    obtain ⟨l,hl⟩ := JetProximity.point_equation hn x hx
    exact ⟨l,fun _ => hl⟩
  choose eq heq using point
  let lines := fun v => (forms v ∪ (points v).image eq).filter (· ≠ 0)
  refine ⟨DescentCertificates.cover child lines (dim w) w, ?_, ?_⟩
  · exact DescentCertificates.cover_sound (lines := lines)
      (fun _ _ h => (Finset.mem_filter.mp h).2) _ _
  intro x hx hm hb
  refine DescentCertificates.global_cover (hits := fun (l y : Fin n → F) => ∑ i, l i * y i = 0)
    (bad := fun y => y ≠ 0 ∧ bad y) drop ?_ hm ⟨hx,hb⟩
  intro v y hy bady
  rcases step v y hy bady.2 with hp | ⟨l,hl,hne,hzero⟩
  · have he := heq y bady.1
    exact ⟨eq y, Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem eq hp),he.1⟩, he.2⟩
  · exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hl,hne⟩,hzero⟩

theorem all_indices {g : ℕ → ℝ} {slope constant : ℝ} (threshold : ℕ)
    (pos : 0 ≤ slope) (inCut : ℕ → Prop)
    (cutBound : ∀ n, inCut n → n ≤ threshold)
    (generic : ∀ n, ¬inCut n → g n ≤ constant + slope*n) :
    ∃ b : ℝ, ∀ n : ℕ, g n ≤ b + slope*n := by
  apply PowerCurveCuts.finite_prefix g slope constant threshold _ pos
  intro n hn
  exact generic n fun h => hn.not_ge (cutBound n h)

end EffectiveSUnitAndSubspace

#print axioms EffectiveSUnitAndSubspace.general_type_at_solution
#print axioms EffectiveSUnitAndSubspace.positive_piece
#print axioms EffectiveSUnitAndSubspace.normalize_chart
#print axioms EffectiveSUnitAndSubspace.height_enumeration
#print axioms EffectiveSUnitAndSubspace.linear_output
#print axioms EffectiveSUnitAndSubspace.all_indices
