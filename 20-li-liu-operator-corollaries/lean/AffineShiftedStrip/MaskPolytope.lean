import Mathlib
import AffineShiftedStrip.SignedDeletion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace AffineShiftedStrip.Deletion

/-- Real exponents of one joint dyadic block. The two orientations share σ. -/
structure Block where
  x : ℝ
  b : ℝ
  l : ℝ
  z : ℝ
  R : ℝ
  f : ℝ
  L : ℝ
  η : ℝ
  j : ℝ
  k : ℝ
  P : ℝ
  Q : ℝ
  σ : ℝ
  m : ℝ
  xb : 0 ≤ x
  bb : 0 ≤ b
  lb : 0 ≤ l
  zb : 0 ≤ z
  zm : z ≤ 2*b
  zr : z ≤ R
  rf : R ≤ f
  height : f + 2*η ≤ L
  repeated : 0 ≤ η

namespace Block
variable (B : Block)

noncomputable def saving := min ((1-5*B.x)/2 + B.f/4) (min (B.L/2) (B.L/2-B.η+B.x))

def shortPath (u : ℝ) : Prop :=
  12*u ≤ 15*B.x - 1 - 2*B.b - B.z - 2*B.L ∧ 8*u ≤ -2 + 14*B.x + 2*B.b + B.L

structure Oriented (u : ℝ) : Prop where
  row : B.shortPath u ∨ 3*B.σ ≤ 4*B.x - 6*B.b - B.P + 2*B.j
  col : B.shortPath u ∨ 3*B.σ ≤ 4*B.x - 6*B.b - B.Q + 2*B.k
  multiplicity : B.m ≤ 2*B.x + 2*B.l + B.L
  energy : 4*u ≤ 4*B.b + 2*B.σ + 4*B.x - 2*B.l - B.L
  edge : 2*u ≤ 3*B.b + B.σ - 3 + 3*B.x + B.L + B.P + B.Q - 2*B.j - 2*B.k + B.m

def retain (c : ℝ) : Prop :=
  2*B.b + B.l + B.saving ≤ 2*B.x + B.z + 2*c

def refineBlock : Prop := 2*B.saving = B.L ∧ 5*B.L < 2 ∧ B.saving < 2*B.x

def feasible (u c : ℝ) : Prop :=
  (3/4 < B.b → u ≤ B.x-1/2) ∧
  (B.b ≤ 3/4 → u ≤ B.x-B.b+B.z/2-B.l/2-B.saving/2) ∧
  (B.b ≤ 3/4 → B.retain c → B.R ≤ 2*B.saving → 151*B.b < 34 →
    B.b+B.l ≤ 2*B.x+2*c → 1+B.x+2*B.b+2*B.l < 2 →
    (u ≤ B.x+B.l/2-1/2 ∨
    ((6*u ≤ 10*B.x-1-3*B.saving ∨
      12*u ≤ 15*B.x-1-2*B.b-B.z+2*B.R-6*B.saving-B.L) ∧
      (B.refineBlock → 6*u ≤ 4*B.x-1 ∨
        12*u ≤ 3*B.x-1+2*B.R-B.L ∨ B.Oriented u))))

theorem saving_cases :
    4*B.saving ≥ 2 - 10*B.x + B.R ∨
    (2*B.saving ≥ B.R + 2*B.x ∧ B.L ≥ B.R + 2*B.x) ∨
    2*B.saving = B.L := by
  unfold saving
  have h := B.height
  have g := B.rf
  simp only [min_def]
  split_ifs <;> grind

/-- Full-mask exponent elimination, including the discarded large-mask,
    zero-product, and exceptional branches. The analytic inputs are the
    explicitly stated inequalities in feasible. -/
theorem full_mask (ξ u : ℝ) (hx : B.x ≤ ξ) (hξ : ξ < 17/151)
    (h : B.feasible u ((17-151*ξ)/20000)) :
    u ≤ -(17-151*ξ)/20000 := by
  let c := (17-151*ξ)/20000
  have hc : 0 < c := by unfold c; linarith
  have hx' : 151*B.x + 20000*c ≤ 17 := by unfold c; linarith
  suffices u ≤ -c by unfold c at this; linarith
  obtain ⟨big,small,kept⟩ := h
  have hr : B.R ≤ B.L := by linarith [B.height,B.rf,B.repeated]
  have hz := B.zr
  have hz' := B.zb
  have hl := B.lb
  have hb := B.bb
  have hs := B.saving_cases
  by_cases b : B.b ≤ 3/4
  · by_cases r : B.retain c
    · have hh : 4*B.saving ≥ 2-10*B.x+B.R ∨ B.R ≤ 2*B.saving := by
        rcases hs with t | t | t
        · exact Or.inl t
        · exact Or.inr (by linarith [t.1,B.xb])
        · exact Or.inr (by linarith)
      obtain ⟨ar,ab,al,as'⟩ := screening _ _ _ _ _ _ _ hx' hc hl hz B.zm hh r
      rcases kept b r ar ab al as' with z | ⟨walk,split⟩
      · linarith
      by_cases f : B.refineBlock
      · obtain ⟨ef,lf,tf⟩ := f
        rcases split ⟨ef,lf,tf⟩ with a | a | a
        · exact zero_piece _ _ _ _ _ hx' hc hr lf.le (Or.inl a)
        · exact zero_piece _ _ _ _ _ hx' hc hr lf.le (Or.inr a)
        unfold retain at r
        exact signed_block B.x u B.b B.z B.L B.l B.j B.k B.P B.Q B.m B.σ c hx' hc hl
          (hz.trans hr) (by linarith) (by linarith) a.row a.col a.multiplicity a.energy a.edge
      refine early_exit B.x u B.b B.z B.L B.R B.saving c hx' hc hb hz' hr (hz'.trans hz) ?_ walk
      unfold refineBlock at f
      grind
    unfold retain at r
    linarith [small b]
  linarith [big (lt_of_not_ge b)]

end Block
end AffineShiftedStrip.Deletion
