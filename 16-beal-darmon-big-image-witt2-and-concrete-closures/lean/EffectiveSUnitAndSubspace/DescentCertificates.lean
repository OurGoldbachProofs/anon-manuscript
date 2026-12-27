import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveSUnitAndSubspace.DescentCertificates

/-! A finite tree of closed pieces. The bounds and covers below are literal functions of
the tree. The supplied child relation need only decrease dimension on listed children. -/

variable {W X L : Type*}

def Decreases (dim : W → ℕ) (child : W → Finset W) : Prop :=
  ∀ w, ∀ z ∈ child w, dim z < dim w

def InChart (mem : W → X → Prop) (child : W → Finset W) (w : W) (x : X) : Prop :=
  mem w x ∧ ∀ z ∈ child w, ¬mem z x

def tree (child : W → Finset W) [DecidableEq W] : ℕ → W → Finset W
  | 0, w => {w}
  | d+1, w => insert w ((child w).biUnion (tree child d))

theorem reaches_chart [DecidableEq W] {dim : W → ℕ} {child : W → Finset W}
    (drop : Decreases dim child) (mem : W → X → Prop) {x : X} (d : ℕ)
    {w : W} (hd : dim w ≤ d) (hx : mem w x) :
    ∃ z ∈ tree child d w, InChart mem child z x := by
  induction d generalizing w with
  | zero =>
    refine ⟨w, by simp [tree], hx, fun z hz => ?_⟩
    have := drop w z hz
    omega
  | succ d ih =>
    by_cases h : ∃ z ∈ child w, mem z x
    · obtain ⟨z,hz,hm⟩ := h
      have hlt := drop w z hz
      obtain ⟨v,hv,hc⟩ := ih (w := z) (by omega) hm
      exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨z,hz,hv⟩), hc⟩
    · exact ⟨w, Finset.mem_insert_self _ _, hx, fun z hz hm => h ⟨z,hz,hm⟩⟩

def bound [DecidableEq W] (child : W → Finset W) (cost : W → ℕ) (d : ℕ) (w : W) : ℕ :=
  (tree child d w).sup cost

def cover [DecidableEq W] [DecidableEq L] (child : W → Finset W)
    (lines : W → Finset L) (d : ℕ) (w : W) : Finset L :=
  (tree child d w).biUnion lines

theorem global_estimate [DecidableEq W] {dim : W → ℕ} {child : W → Finset W}
    (drop : Decreases dim child) {mem : W → X → Prop} {cost : W → ℕ}
    {height budget : X → ℝ}
    (step : ∀ w x, InChart mem child w x → height x ≤ (cost w : ℝ) * budget x)
    {w : W} {x : X} (hx : mem w x) (hpos : 0 ≤ budget x) :
    height x ≤ (bound child cost (dim w) w : ℝ) * budget x := by
  obtain ⟨z,hz,hc⟩ := reaches_chart drop mem (dim w) le_rfl hx
  have hcst : cost z ≤ bound child cost (dim w) w := Finset.le_sup hz
  exact (step z x hc).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcst) hpos)

theorem global_cover [DecidableEq W] [DecidableEq L] {dim : W → ℕ} {child : W → Finset W}
    (drop : Decreases dim child) {mem : W → X → Prop} {lines : W → Finset L}
    {hits : L → X → Prop} {bad : X → Prop}
    (step : ∀ w x, InChart mem child w x → bad x → ∃ l ∈ lines w, hits l x)
    {w : W} {x : X} (hx : mem w x) (hb : bad x) :
    ∃ l ∈ cover child lines (dim w) w, hits l x := by
  obtain ⟨z,hz,hc⟩ := reaches_chart drop mem (dim w) le_rfl hx
  obtain ⟨l,hl,hit⟩ := step z x hc hb
  exact ⟨l, Finset.mem_biUnion.mpr ⟨z,hz,hl⟩, hit⟩

theorem cover_sound [DecidableEq W] [DecidableEq L] {child : W → Finset W}
    {lines : W → Finset L} {good : L → Prop} (ok : ∀ z, ∀ l ∈ lines z, good l)
    (d : ℕ) (w : W) : ∀ l ∈ cover child lines d w, good l := by
  intro l hl
  obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hl
  exact ok z l hz

theorem exact_filter {test : X → Prop} [DecidablePred test]
    {xs : Finset X} (complete : ∀ x, test x → x ∈ xs) (x : X) :
    x ∈ xs.filter test ↔ test x := by
  rw [Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨complete x h,h⟩⟩

end EffectiveSUnitAndSubspace.DescentCertificates

#print axioms EffectiveSUnitAndSubspace.DescentCertificates.reaches_chart
#print axioms EffectiveSUnitAndSubspace.DescentCertificates.global_estimate
#print axioms EffectiveSUnitAndSubspace.DescentCertificates.global_cover
#print axioms EffectiveSUnitAndSubspace.DescentCertificates.cover_sound
#print axioms EffectiveSUnitAndSubspace.DescentCertificates.exact_filter
