import Mathlib
import EffectiveShafarevich.DimensionDescent
import EffectiveShafarevich.FramedPeriods
import EffectiveShafarevich.IntegralMorphisms
import EffectiveShafarevich.IsogenyQuotients
import EffectiveShafarevich.LevelLifts
import EffectiveShafarevich.LogarithmicCharts
import EffectiveShafarevich.ModuliSearch
import EffectiveShafarevich.ParshinCovers
import EffectiveShafarevich.SpinTransport
import EffectiveShafarevich.SummandRecovery
import EffectiveShafarevich.TerminalModelSearch
import EffectiveShafarevich.TwistObstructions
import EffectiveShafarevich.WildDiscriminant
import EffectiveShafarevich.ZarhinBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich

/-! From the local inequalities to exact finite sets. All arithmetic and
geometric inputs occur as parameters in the statements below. -/

variable {W X Y : Type*}

/-- The height at a vertex uses the given zero-dimensional estimate, or the
logarithmic estimate on its regular locus. The children cover all other points. -/
theorem height_on_tree
    {eligible immersive bigLog : W → Prop} {k dim cost : W → ℕ}
    {π : W → Y → X} {degree : W → Y → ℕ} {regular : W → Y → Prop}
    {h : X → ℝ} {l d t : W → Y → ℝ} {e b : W → ℝ}
    {boundary : W → Set Y} {closed : W → Set Y → Prop}
    {z : W → ℕ → ℚ → Set Y} {c : W → ℕ → ℚ → ℕ}
    {integral : X → Prop} {r : ℕ} {D : ℝ} {next : W → List W}
    {live chart : W → X → Prop}
    (period : LogarithmicCharts.PeriodInput eligible immersive)
    (curvature : LogarithmicCharts.BrunebarbeCadorel immersive bigLog)
    (sections : LogarithmicCharts.KodairaComparison bigLog k regular π h l e)
    (vojta : LogarithmicCharts.TruncatedVojta degree boundary closed l
      (fun i u => h (π i u)) d t z c)
    (model : LogarithmicCharts.BoundaryContact integral π t b)
    (hr : 0 < r) (drop : DimensionDescent.Drops dim next)
    (cover : DimensionDescent.Branches live chart next)
    (zero : ∀ v x, live v x → dim v = 0 → h x ≤ (cost v : ℝ))
    (stage : ∀ v, 0 < dim v → eligible v)
    (lift : ∀ v x, live v x → chart v x → 0 < dim v →
      integral x ∧ ∃ y, π v y = x ∧ regular v y ∧ degree v y ≤ r ∧
        y ∉ z v r (LogarithmicCharts.tolerance (k v)) ∧ d v y ≤ D)
    (rounded : ∀ v, eligible v →
      2 * (k v * (D + b v + c v r (LogarithmicCharts.tolerance (k v))) + e v)
        ≤ (cost v : ℝ))
    {w : W} {x : X} (hx : live w x) :
    h x ≤ (DimensionDescent.cap next cost (dim w) w : ℝ) := by
  refine DimensionDescent.descent drop cover ?_ le_rfl hx
  intro v u hu hc
  by_cases hd : dim v = 0
  · exact zero v u hu hd
  have hp := Nat.pos_of_ne_zero hd
  obtain ⟨hi,y,rfl,hy,hf,hz,hdc⟩ := lift v u hu hc hp
  exact (LogarithmicCharts.on_chart period curvature sections vojta model
    (stage v hp) hr hy hi hdc hf hz).trans (rounded v (stage v hp))

theorem list_integral {h : X → ℝ} {allowed wanted : X → Prop} [DecidablePred wanted]
    {pool : ℕ → Finset X} {w : W} {dim cost : W → ℕ} {next : W → List W}
    (north : DimensionDescent.NorthcottPool h allowed pool)
    (ok : ∀ x, wanted x → allowed x)
    (bound : ∀ x, wanted x → h x ≤ (DimensionDescent.cap next cost (dim w) w : ℝ)) :
    ∀ x, x ∈ (pool (DimensionDescent.cap next cost (dim w) w)).filter wanted ↔ wanted x :=
  DimensionDescent.exact_filter north wanted ok bound

theorem unpolarized_height {A P : Type*} {dual product : A → A}
    {good principal : A → Prop} {dim : A → ℕ} {hF theta : A → ℝ}
    {level : A → P → Prop} {h : P → ℝ} {m e c H : ℝ}
    (zarhin : ZarhinBlocks.ZarhinPolarization product good principal dim)
    (duality : ZarhinBlocks.HeightDuality dual hF)
    (add : ZarhinBlocks.ProductHeight dual product hF)
    (pazuki : ModuliSearch.Pazuki hF theta c)
    (coordinates : ModuliSearch.ThetaCoordinates level h theta m e)
    {a : A} (ha : good a)
    (pp : ∀ b, good b → principal b → dim b = 8 * dim a →
      ∃ p, level b p ∧ h p ≤ H) :
    hF a ≤ 2 * (m * H + e + c * Real.log (max (m * H + e) 1 + 2)) / 8 := by
  obtain ⟨hg,hp,hd⟩ := zarhin a ha
  obtain ⟨p,hl,hh⟩ := pp _ hg hp hd
  exact ZarhinBlocks.divide_height duality add
    (ModuliSearch.faltings_bound pazuki coordinates hl hh)

theorem unpolarized_search {A : Type*} [DecidableEq A] {product : A → A}
    {prodA : A → A → A} {good : A → Prop} [DecidablePred good]
    {pp : Finset A} {s : A → Finset A}
    (lift : ∀ a, good a → product a ∈ pp ∧ SummandRecovery.Factor prodA (product a) a)
    (recover : ∀ b a, a ∈ s b ↔ SummandRecovery.Factor prodA b a) (a : A) :
    a ∈ (pp.biUnion s).filter good ↔ good a := by
  rw [Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  intro ha
  exact Finset.mem_biUnion.mpr ⟨product a,(lift a ha).1,(recover _ _).mpr (lift a ha).2⟩

theorem all_summands {A I G T : Type*} [DecidableEq A] [Fintype I] [DecidableEq I]
    {rank : A → I → ℕ} {prodA : A → A → A} {realize : (I → ℕ) → A}
    {related : A → A → Prop} {source target : G → A}
    {degree : G → ℕ} {budget : A → ℕ} {kernel : G → Finset T}
    {valid : A → Finset T → Prop} [∀ a, DecidablePred (valid a)]
    {quotient : A → Finset T → A} {torsion : A → ℕ → Finset T}
    (semi : SummandRecovery.SemisimpleDecomposition rank prodA realize related)
    (mw : IsogenyQuotients.MasserWustholz related source target degree budget)
    (q : IsogenyQuotients.QuotientByKernel source target kernel valid quotient related)
    (pool : IsogenyQuotients.TorsionPool source degree kernel torsion) (b a : A) :
    a ∈ SummandRecovery.factors prodA b (SummandRecovery.pool rank realize
      (IsogenyQuotients.candidates valid quotient torsion budget) b) ↔
      SummandRecovery.Factor prodA b a :=
  SummandRecovery.recover semi (fun x y => (IsogenyQuotients.enumerate mw q pool x y).mpr) b a

end EffectiveShafarevich

#print axioms EffectiveShafarevich.height_on_tree
#print axioms EffectiveShafarevich.list_integral
#print axioms EffectiveShafarevich.unpolarized_height
#print axioms EffectiveShafarevich.unpolarized_search
#print axioms EffectiveShafarevich.all_summands
