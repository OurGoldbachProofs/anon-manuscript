import Mathlib
import EffectiveUnlikelyIntersections.CMTypeBounds
import EffectiveUnlikelyIntersections.FamilyCriteria
import EffectiveUnlikelyIntersections.AnalyticClassNumbers
import EffectiveUnlikelyIntersections.PairingBounds
import EffectiveUnlikelyIntersections.ArithmeticHypotheses
import EffectiveUnlikelyIntersections.BranchIdentities
import EffectiveUnlikelyIntersections.ConductorEstimates
import EffectiveUnlikelyIntersections.DefectTests
import EffectiveUnlikelyIntersections.FieldOrbits
import EffectiveUnlikelyIntersections.FiniteHeights
import EffectiveUnlikelyIntersections.IterationEscape
import EffectiveUnlikelyIntersections.OrbitDeterminants
import EffectiveUnlikelyIntersections.ParameterCenters
import EffectiveUnlikelyIntersections.SectionOrders
import EffectiveUnlikelyIntersections.SingularModuli
import EffectiveUnlikelyIntersections.SmallSections
import EffectiveUnlikelyIntersections.TraceDiscriminants
import EffectiveUnlikelyIntersections.WeightedProducts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections

/-- Count upstairs parameters without needing the graph map to be injective. -/
theorem kuga_parameters {P I T : Type*} [DecidableEq P] [PartialOrder I]
    {point : P → I} {δ deg : I → ℕ} {torsion : P → Prop} {L : Finset I}
    {base rank cap m : ℕ} (inj : Function.Injective point)
    (ht : DefectTests.SpecialClosureBound point δ torsion base)
    (hc : DefectTests.KugaDimension point δ base rank) (hr : 2 ≤ rank)
    (listed : DefectTests.OptimalList δ L)
    (pos : ∀ i ∈ L, 1 ≤ deg i) (bound : DefectTests.DegreeSum deg L cap)
    (Y : Finset T) (π : T → P) (tor : ∀ t ∈ Y, torsion (π t))
    (fibres : ∀ p ∈ Y.image π, (Y.filter fun t => π t = p).card ≤ m) :
    Y.card ≤ m * cap := by
  apply DefectTests.pullback_count Y π m cap _ fibres
  apply DefectTests.count_points inj _ listed pos bound
  intro p hp
  obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hp
  exact DefectTests.torsion_optimal ht hc hr (tor t ht')

/-- Passing through the Galois orbit gives a bound independent of the input height. -/
theorem isolated_cm {P I ι : Type*} [PartialOrder I] {point : P → I}
    {δ deg : I → ℕ} {L : Finset I} {cap e : ℕ}
    {disc h : P → ι → ℕ} {height : P → ι → ℝ} {orbit : P → Finset P}
    (inj : Function.Injective point) (listed : DefectTests.OptimalList δ L)
    (pos : ∀ i ∈ L, 1 ≤ deg i) (budget : DefectTests.DegreeSum deg L cap)
    (cm : SingularModuli.ClassOrbit h e orbit) (ord : SingularModuli.OrderInput disc h)
    (red : SingularModuli.ReducedFormHeight disc height) (p : P)
    (special : ∀ x ∈ orbit p, DefectTests.MaximalSpecial δ (point x))
    (J : Finset ι) :
    (∀ i, disc p i ≤ SingularModuli.discCap e cap) ∧
      ∑ i ∈ J, height p i ≤ J.card * (4 * Real.sqrt (SingularModuli.discCap e cap) + 8) := by
  have hO : (orbit p).card ≤ cap := by
    apply DefectTests.count_points inj _ listed pos budget
    intro x hx
    exact (DefectTests.defect_zero (special x hx).1).mpr (special x hx)
  have hd := SingularModuli.orbit_estimate cm ord p hO
  exact ⟨hd, SingularModuli.height_estimate red p J fun i _ => hd i⟩

theorem parameter_count {T X : Type*} [DecidableEq T]
    {f : T → X → X} {a : T → X} {h : T → X → ℝ} {s : T → ℝ}
    {K : T → Set X} {c : ℝ} {N : ℕ} {Z : ℕ → ℕ → Finset T}
    (hu : FieldOrbits.UniformSmallPoints h s K c N)
    (hc : 0 ≤ c) (hz : FieldOrbits.CollisionFibres f a Z) (Y : Finset T)
    (hs : ∀ t ∈ Y, 0 ≤ s t) (rat : ∀ t ∈ Y, ∀ i : ℕ, (f t)^[i] (a t) ∈ K t)
    (zero : ∀ t ∈ Y, ∀ i : ℕ, h t ((f t)^[i] (a t)) = 0) :
    Y.card ≤ ∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N+1), (Z i j).card :=
  FieldOrbits.count_by_portraits hz Y fun t ht =>
    FieldOrbits.repeat_from_heights hu hc t (hs t ht) (rat t ht) (zero t ht)

theorem finite_search {T S : Type*} {H q : T → ℝ} {u : T → ℕ → ℝ}
    {A d C s : ℝ} {k : ℕ} {volume : ℕ → ℝ} {valid : ℕ → ℝ → S → Prop}
    {zeros : ℕ → S → Finset T}
    (hd : 1 < d) (hA : 0 ≤ A) (hH : ∀ t, 0 ≤ H t) (hu : ∀ t n, 0 ≤ u t n)
    (step : IterationEscape.StepControl u H d A)
    (limit : IterationEscape.CanonicalLimit u q d)
    (w : IterationEscape.DegreeWitness u H k s C) (gap : A < s)
    (bog : SmallSections.RelativeBogomolov q)
    (zhang : SmallSections.SuccessiveMinima (FiniteHeights.graphHeight H u) volume)
    (hs : SmallSections.SectionExistence volume valid)
    (ev : SmallSections.EvaluationBound valid (FiniteHeights.graphHeight H u) zeros) :
    {t | q t = 0}.Finite ↔ ∃ n x, valid n (FiniteHeights.graphCeiling A C s) x := by
  constructor
  · intro finite
    exact SmallSections.section_search hd hA (FiniteHeights.control hH hu hd step limit)
      bog finite zhang hs _
  · rintro ⟨n, x, cert⟩
    have upper := fun t ht => FiniteHeights.graph_upper hd hA step limit w gap t ht n
    exact (zeros n x).finite_toSet.subset fun t ht =>
      SmallSections.certificate_cut ev cert upper t ht


theorem discriminant_from_class_formula {q h f : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (analytic : AnalyticClassNumbers.ImaginaryOrder q h) {b u raw φ : ℕ}
    (hu : u ≤ 3) (hr : φ ≤ raw) (ht : f ≤ 2*φ^2)
    (eq : ConductorEstimates.OrderFormula h b u raw) :
    ConductorEstimates.OrderEstimate (q*f^2) b := by
  have fund := AnalyticClassNumbers.effective_inversion (by exact_mod_cast hq)
    (by exact_mod_cast hh) analytic
  apply ConductorEstimates.all_orders _ hu hr ht eq
  unfold ConductorEstimates.FundamentalEstimate
  exact_mod_cast fund

theorem parameter_truncation {d H S E n m M : ℝ} (hd : 2 ≤ d) (hs : 0 < S)
    (hn : 0 < n) (hm : 0 ≤ m) (hM : 0 < M)
    (upper : PairingBounds.FuUpper d H S E) (lower : PairingBounds.FuLower d H E)
    (logd : Real.log n ≤ m*d)
    (det : H ≤ PairingBounds.threshold d → n ≤ S →
      0 ≤ n * Real.log n + n*(d-1)*m*(H+Real.log 8)-n^2/(4*M))
    (cut : 4*M*m*d*(PairingBounds.threshold d+4) < n) :
    S < max (32*d*(PairingBounds.scale d)^2) n := by
  rcases le_total (PairingBounds.threshold d) H with large | small
  · exact lt_of_lt_of_le (PairingBounds.large_case hd hs large upper lower) (le_max_left _ _)
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    by_contra! h
    exact cut.not_ge (PairingBounds.small_case hd hn hm hM small logd (det small h))

end EffectiveUnlikelyIntersections

#print axioms EffectiveUnlikelyIntersections.kuga_parameters
#print axioms EffectiveUnlikelyIntersections.isolated_cm
#print axioms EffectiveUnlikelyIntersections.parameter_count
#print axioms EffectiveUnlikelyIntersections.finite_search
#print axioms EffectiveUnlikelyIntersections.discriminant_from_class_formula
#print axioms EffectiveUnlikelyIntersections.parameter_truncation
