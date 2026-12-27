import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveShafarevich.ModuliSearch

/-! Additional geometric and arithmetic interfaces. Each set of points is
taken over a specified field, and a model is part of the input data. -/
variable {P A F B X U : Type*}

def AMRT (interior : X → Prop) (compactification : X → U → Prop)
    (smoothProjective normalCrossings : U → Prop) : Prop :=
  ∀ x, interior x → ∃ u, compactification x u ∧ smoothProjective u ∧ normalCrossings u

def Pazuki (hF theta : A → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ a, |theta a - hF a / 2| ≤ c * Real.log (max (theta a) 1 + 2)

def ThetaCoordinates (level : A → P → Prop) (h : P → ℝ)
    (theta : A → ℝ) (m e : ℝ) : Prop :=
  0 ≤ m ∧ ∀ a p, level a p → theta a ≤ m * h p + e

def FormDescent (object : A → P → Prop) (definedOver : A → F → Prop)
    (forms : F → P → Finset A) : Prop :=
  ∀ a l p, definedOver a l → object a p → a ∈ forms l p

def GoodReductionDecision (good : A → Prop) (test : A → Bool) : Prop :=
  ∀ a, test a = true ↔ good a

def Rizov (ks : X → F → B → Prop) (liftable : X → F → Prop)
    (valid : B → Prop) : Prop :=
  ∀ x l, liftable x l → ∃ b, ks x l b ∧ valid b

def HilbertInverse (ks : X → F → B → Prop) (pre : B → Finset X) : Prop :=
  ∀ x l b, ks x l b → x ∈ pre b

def TerminalModels (smooth : X → Prop) (codes : X → Finset U) (descends : U → Prop) :
    Prop := ∀ x, smooth x ↔ ∃ u ∈ codes x, descends u

theorem local_test {smooth : X → Prop} {codes : X → Finset U} {descends : U → Prop}
    [DecidablePred descends] (compare : TerminalModels smooth codes descends) (x : X) :
    (codes x).filter descends ≠ ∅ ↔ smooth x := by
  rw [compare x, ← Finset.nonempty_iff_ne_empty]
  exact Finset.filter_nonempty_iff

theorem faltings_bound {hF theta : A → ℝ} {h : P → ℝ} {m e c H : ℝ}
    {level : A → P → Prop} (heights : Pazuki hF theta c)
    (coordinates : ThetaCoordinates level h theta m e)
    {a : A} {p : P} (hl : level a p) (hp : h p ≤ H) :
    hF a ≤ 2 * (m * H + e + c * Real.log (max (m * H + e) 1 + 2)) := by
  have ht := (coordinates.2 a p hl).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hp coordinates.1) e)
  have hmax : max (theta a) 1 + 2 ≤ max (m * H + e) 1 + 2 :=
    add_le_add_left (max_le_max ht le_rfl) _
  have hpos : 0 < max (theta a) 1 + 2 := by
    linarith [le_max_right (theta a) 1]
  have cmp := mul_le_mul_of_nonneg_left (Real.log_le_log hpos hmax) heights.1
  linarith only [ht, cmp, (abs_le.mp (heights.2 a)).1]

theorem inverse_search [DecidableEq X] {ks : X → F → B → Prop}
    {liftable : X → F → Prop} {valid : B → Prop} {pre : B → Finset X}
    (mapKS : Rizov ks liftable valid) (fibres : HilbertInverse ks pre)
    {s : Finset B} (allB : ∀ b, valid b → b ∈ s)
    {x : X} {l : F} (hx : liftable x l) : x ∈ s.biUnion pre := by
  obtain ⟨b,hb,hv⟩ := mapKS x l hx
  exact Finset.mem_biUnion.mpr ⟨b,allB b hv,fibres x l b hb⟩

theorem exact_forms [DecidableEq A] {object : A → P → Prop}
    {definedOver : A → F → Prop} {forms : F → P → Finset A}
    {good : A → Prop} {test : A → Bool} {fields : Finset F} {points : F → Finset P}
    (descent : FormDescent object definedOver forms)
    (decideGood : GoodReductionDecision good test)
    (lifts : ∀ a, good a → ∃ l ∈ fields, ∃ p ∈ points l, definedOver a l ∧ object a p)
    (a : A) :
    a ∈ (fields.biUnion fun l => (points l).biUnion (forms l)).filter
      (fun x => test x = true) ↔ good a := by
  rw [Finset.mem_filter, decideGood a]
  refine and_iff_right_of_imp ?_
  intro ha
  obtain ⟨l,hl,p,hp,hd,hb⟩ := lifts a ha
  exact Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_biUnion.mpr ⟨p,hp,descent a l p hd hb⟩⟩

end EffectiveShafarevich.ModuliSearch

#print axioms EffectiveShafarevich.ModuliSearch.local_test
#print axioms EffectiveShafarevich.ModuliSearch.faltings_bound
#print axioms EffectiveShafarevich.ModuliSearch.inverse_search
#print axioms EffectiveShafarevich.ModuliSearch.exact_forms
