import CondensedZenith.LowerAudit
import CondensedZenith.LowerMasks
import CondensedZenith.LowerStep

/-! A criterion using only integer comparisons and finite sets.
The concrete instance of the criterion is a separate computation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedZenith.Anisotropic
open CondensedFrontier.Lower
open CondensedApex.Half
open Finset
open scoped Classical

def generators : Finset Ray :=
  {⟨![1,0,0,0],0⟩,⟨![1,1,0,0],0⟩,⟨![1,1,1,0],0⟩,⟨![1,1,1,1],0⟩,
    ⟨![23,23,23,23],10⟩}

def basicCone : Cone := ⟨basicRows,generators⟩
def firstCone : Cone := step basicCone massRow

lemma basicRegular : basicCone.regular := by
  intro x hx
  simp only [basicCone,generators,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num

lemma normalGenerator (i j k d : ℕ) :
    Ray.norm ⟨![1,i,j,k],d⟩ = ![(i:ℝ),j,k,d] := by
  funext a
  fin_cases a <;> simp [Ray.norm,Ray.tail]

lemma generatorsSpec : generators.image Ray.norm = initialRays := by
  have hl : Ray.norm ⟨![23,23,23,23],10⟩ = ![1,1,1,10/23] := by
    funext a
    fin_cases a <;> norm_num [Ray.norm,Ray.tail]
  simp only [generators,initialRays,image_insert,image_singleton,normalGenerator,
    Nat.cast_zero,Nat.cast_one,hl]

lemma firstSpec : firstCone.regular ∧ firstCone.view = initial := by
  have he := stepSpec basicRegular massRow
  rw [massRowSpec] at he
  have eq : basicCone.view = ⟨simplex,initialRays⟩ := by
    simp only [basicCone,Cone.view,basicSpec,generatorsSpec]
  rw [eq] at he
  exact he

def newton (n v : ℕ) : ℕ :=
  let w := (2*v + n / (v*v)) / 3
  if _ : w < v then newton n w else v
termination_by v

def rootDigit (r : Ray) (i : I) :=
  let n := r.top i * (10^11)^3 / r.bot
  newton n (2^((n.log2+3)/3))

def endpointCheck (r : Ray) :=
  r.bot = 0 ∨ (764979385800 ≤ ∑ i, rootDigit r i ∧
    ∀ i, rootDigit r i ^ 3 * r.bot ≤ r.top i * (10^11)^3 ∧
      r.top i * (10^11)^3 < (rootDigit r i + 1)^3 * r.bot)

lemma endpointPass {r : Ray} (h : endpointCheck r) : r.passes := by
  rcases h with hz|⟨ht,hh⟩
  · exact Or.inl hz
  exact Or.inr ⟨rootDigit r,ht,fun i => (hh i).1⟩

def replay (M : Masks) (s : Cone) : DataTree → Prop
  | .leaf => ∀ r ∈ s.rays, endpointCheck r
  | .add a child => maskTests M a ∧ replay M (step s (cutRow a)) child
  | .fork g west east => replay (narrow M g true) s west ∧ replay (narrow M g false) s east

def replayPass (t : DataTree) := replay originals firstCone t

theorem replaySound {M : Masks} {R : Region} {s : Cone} {t : DataTree}
    (hm : follows R M) (hs : s.regular) (h : replay M s t) :
    audit R s.view t := by
  induction t generalizing M R s with
  | leaf =>
    rw [replay] at h
    rw [audit]
    intro z hz
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
    exact ⟨r,hs r hr,rfl,endpointPass (h r hr)⟩
  | add a child ih =>
    rw [replay] at h
    rw [audit]
    obtain ⟨hr,he⟩ := stepSpec hs (cutRow a)
    rw [cutRowSpec] at he
    rw [← he]
    exact ⟨maskSound hm h.1,ih hm hr h.2⟩
  | fork g west east ih ik =>
    rw [replay] at h
    rw [audit]
    exact ⟨ih (narrowSpec hm g true) hs h.1,ik (narrowSpec hm g false) hs h.2⟩

/-- The sole hypothesis is the finite integer computation. -/
theorem fromReplay {t : DataTree} (h : replayPass t) :
    CondensedDeep.Exceeds (103403125/10^8) ∧
    103403125/10^8 < quotient indices pattern rad rad ∧
    quotient indices pattern rad rad < 103403126/10^8 := by
  apply fromAudit (t := t)
  rw [← firstSpec.2]
  exact replaySound originalsSpec firstSpec.1 h

end CondensedZenith.Anisotropic
