import Mathlib
import DiagonalRamseyBookDescent.DrbWallPaths

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

noncomputable def wallDepth (f : ℝ → ℝ) : ℕ → WallProfile
  | 0 => ⊤
  | n+1 => wallOperator f (wallDepth f n)

noncomputable def wallLimit (f : ℝ → ℝ) : WallProfile :=
  fun p s => ⨅ n : ℕ, wallDepth f n p s

theorem wallDecreasing (f : ℝ → ℝ) : Antitone (wallDepth f) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact le_top
  | succ n ih => exact (wallOperator f).monotone ih

theorem wallDepthSemicontinuous (f : ℝ → ℝ) (n : ℕ) (p : ℝ) :
    UpperSemicontinuous (wallDepth f n p) := by
  induction n generalizing p with
  | zero =>
    intro s b hb
    exact False.elim (not_top_lt hb)
  | succ n ih => exact wallSemicontinuous ih p

theorem wallUniformCells {f : ℝ → ℝ} {a b q H d : ℝ}
    (hc : ∀ t ∈ Set.Icc a b, wallLimit f q t < ENNReal.ofReal (wallLine a H d t)) :
    ∃ n : ℕ, ∀ t ∈ Set.Icc a b, wallDepth f n q t < ENNReal.ofReal (wallLine a H d t) := by
  let U := fun n : ℕ => {t | wallDepth f n q t < ENNReal.ofReal (wallLine a H d t)}
  have ho : ∀ i, IsOpen (U i) := fun i =>
    wallOpenCalls (wallDepthSemicontinuous f i q) (g := wallLine a H d) (by unfold wallLine; fun_prop)
  have hs : Set.Icc a b ⊆ ⋃ i, U i := by
    intro t ht
    have ht' := hc t ht
    unfold wallLimit at ht'
    exact Set.mem_iUnion.mpr (iInf_lt_iff.mp ht')
  have hd : Directed (fun x y => x ⊆ y) U := by
    intro i j
    exact ⟨max i j, fun x hx => (wallDecreasing f (le_max_left i j) q x).trans_lt hx,
      fun x hx => (wallDecreasing f (le_max_right i j) q x).trans_lt hx⟩
  obtain ⟨i, hi⟩ := isCompact_Icc.elim_directed_cover U ho hs hd
  exact ⟨i, fun t ht => hi ht⟩

theorem wallUniformPath {f : ℝ → ℝ} {θ h s H : ℝ}
    (r : WallPath (wallLimit f) θ h s H) :
    ∃ n : ℕ, WallPath (wallDepth f n) θ h s H := by
  induction r with
  | start hθ hh => exact ⟨0, .start hθ hh⟩
  | @step a b V q d _ hab hq hu hd calls ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := wallUniformCells calls
    refine ⟨max i j, .step (wallPathMono hi (wallDecreasing f (le_max_left i j))) hab hq hu hd ?_⟩
    intro t ht
    exact (wallDecreasing f (le_max_right i j) q t).trans_lt (hj t ht)

theorem wallUniformFeasible {f : ℝ → ℝ} {p s z : ℝ}
    (hz : wallFeasible f (wallLimit f) p s z) :
    ∃ n : ℕ, wallFeasible f (wallDepth f n) p s z := by
  obtain ⟨hs, hp, w, μ, A, B, hc⟩ := hz
  rcases hc with hc | ⟨π, θ, h, H, hπ, hpp, adm, r, hH, hr⟩
  · exact ⟨0, hs, hp, w, μ, A, B, Or.inl hc⟩
  · obtain ⟨n, hn⟩ := wallUniformPath r
    exact ⟨n, hs, hp, w, μ, A, B, Or.inr ⟨π, θ, h, H, hπ, hpp, adm, hn, hH, hr⟩⟩

theorem wallPostfixed (f : ℝ → ℝ) : wallLimit f ≤ wallOperator f (wallLimit f) := by
  intro p s
  apply le_of_not_gt
  intro h
  obtain ⟨z, hz, hl⟩ := wallOperatorBelow.mp h
  obtain ⟨n, hn⟩ := wallUniformFeasible hz
  have hc : wallDepth f (n+1) p s < wallLimit f p s :=
    wallOperatorBelow.mpr ⟨z, hn, hl⟩
  exact (not_lt_of_ge (iInf_le (fun i => wallDepth f i p s) (n+1))) hc

theorem wallGreatestFixedPoint (f : ℝ → ℝ) : wallLimit f = (wallOperator f).gfp := by
  apply le_antisymm ((wallOperator f).le_gfp (wallPostfixed f))
  have h : ∀ n, (wallOperator f).gfp ≤ wallDepth f n := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
      exact (wallOperator f).map_gfp.ge.trans ((wallOperator f).monotone ih)
  intro p s
  exact le_iInf fun i => h i p s

theorem wallFiniteNear {f : ℝ → ℝ} {p s z : ℝ}
    (hz : (wallOperator f).gfp p s < ENNReal.ofReal z) :
    ∃ n, ∀ᶠ t in nhds s, wallDepth f n p t < ENNReal.ofReal z := by
  rw [← wallGreatestFixedPoint] at hz
  unfold wallLimit at hz
  obtain ⟨n, hn⟩ := iInf_lt_iff.mp hz
  exact ⟨n, wallDepthSemicontinuous f n p s _ hn⟩

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallDecreasing
#print axioms DiagonalRamseyBookDescent.wallDepthSemicontinuous
#print axioms DiagonalRamseyBookDescent.wallUniformCells
#print axioms DiagonalRamseyBookDescent.wallUniformPath
#print axioms DiagonalRamseyBookDescent.wallUniformFeasible
#print axioms DiagonalRamseyBookDescent.wallPostfixed
#print axioms DiagonalRamseyBookDescent.wallGreatestFixedPoint
#print axioms DiagonalRamseyBookDescent.wallFiniteNear
