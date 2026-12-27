import Mathlib
import DiagonalRamseyBookDescent.DrbWallScope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

/-- A pointwise rule system with a common finite bound on the depths of all
calls in one application. A profile is usable only with actual proofs for its
strict upper cuts. -/
inductive WallProof (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | leaf {n : ℕ} {p s z w μ A B : ℝ}
      (hs : 0 < s) (hz : 0 < z) (adm : wallAdmissible f p w μ A B)
      (cost : A + s * B + w * s * (-Real.log μ) ≤ (1+w) * z) :
      WallProof f (n+1) p s z
  | weaken {n : ℕ} {p q s z y : ℝ} (proof : WallProof f n p s z)
      (density : p ≤ q) (unit : q < 1) (price : z ≤ y) :
      WallProof f n q s y
  | descend {n : ℕ} {p s z π θ h H w μ A B : ℝ} {u : WallProfile}
      (calls : ∀ q t c, u q t < ENNReal.ofReal c → WallProof f n q t c)
      (hs : 0 < s) (hz : 0 < z) (cut : π < p) (unit : p < 1)
      (adm : wallAdmissible f π w μ A B) (path : WallPath u θ h s H)
      (start : H < z) (finish : A + s * B + w * θ * (-Real.log μ) < z + w * h) :
      WallProof f (n+1) p s z

theorem wallProofCost {f : ℝ → ℝ} {n : ℕ} {p s z : ℝ}
    (pr : WallProof f n p s z) : (wallOperator f).gfp p s ≤ ENNReal.ofReal z := by
  induction pr with
  | leaf hs hz ha hc => exact wallStrictLeaf ha hs hz hc
  | weaken _ hq hu hy ih =>
    exact (wallClippedDensity hq hu _).trans (ih.trans (ENNReal.ofReal_le_ofReal hy))
  | @descend n p s z π θ h H w μ A B u _ hs hz hc hu ha r hH ht ih =>
    have lower : (wallOperator f).gfp ≤ u := by
      intro q t
      by_contra! hlt
      obtain ⟨c, _, huc, hcg⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
      exact (not_lt_of_ge (ih q t c huc)) hcg
    have hf : wallFeasible f (wallOperator f).gfp p s z :=
      ⟨hs, hz, w, μ, A, B, Or.inr ⟨π, θ, h, H, hc, hu, ha, wallPathMono r lower, hH, ht⟩⟩
    rw [← (wallOperator f).map_gfp]
    change sInf (wallCosts _ _ _ _) ≤ _
    exact sInf_le ⟨z, hf, rfl⟩

theorem wallDepthProof {f : ℝ → ℝ} (n : ℕ) (p s z : ℝ)
    (h : wallDepth f n p s < ENNReal.ofReal z) : WallProof f n p s z := by
  induction n generalizing p s z with
  | zero => exact False.elim (not_top_lt h)
  | succ n ih =>
    have hz := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h)
    obtain ⟨y, ⟨hs, hy, w, μ, A, B, hc⟩, hyz⟩ := wallOperatorBelow.mp h
    have hyz' := ((ENNReal.ofReal_lt_ofReal_iff hz).mp hyz).le
    rcases hc with ⟨adm, cost⟩ | ⟨π, θ, a, b, hπ, hp, adm, path, start, finish⟩
    · exact .weaken (.leaf hs hy adm cost.le) le_rfl adm.2.1 hyz'
    · exact .weaken (.descend ih hs hy hπ hp adm path start finish) le_rfl hp hyz'

theorem wallProofNear {f : ℝ → ℝ} {p s z : ℝ}
    (hz : (wallOperator f).gfp p s < ENNReal.ofReal z) :
    ∃ n : ℕ, ∀ᶠ t in nhds s, WallProof f n p t z := by
  obtain ⟨n, hn⟩ := wallFiniteNear hz
  exact ⟨n, hn.mono fun t h => wallDepthProof n p t z h⟩

theorem wallProofInfimum (f : ℝ → ℝ) (p s : ℝ) :
    (wallOperator f).gfp p s =
      sInf {c | ∃ n z, WallProof f n p s z ∧ c = ENNReal.ofReal z} := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨_, _, h, rfl⟩
    exact wallProofCost h
  · by_contra! h
    obtain ⟨z, _, hz, hz'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    obtain ⟨n, hn⟩ := wallProofNear hz
    have hs := hn.self_of_nhds
    exact (not_lt_of_ge (sInf_le (s := {c | ∃ n z, WallProof f n p s z ∧ c = ENNReal.ofReal z})
      ⟨n, z, hs, rfl⟩)) hz'

theorem wallProofCompact {f : ℝ → ℝ} {p : ℝ} {S : Set ℝ} {g : ℝ → ℝ}
    (hc : IsCompact S) (hg : Continuous g)
    (h : ∀ t ∈ S, (wallOperator f).gfp p t < ENNReal.ofReal (g t)) :
    ∃ n, ∀ t ∈ S, WallProof f n p t (g t) := by
  let U := fun i : ℕ => {t | wallDepth f i p t < ENNReal.ofReal (g t)}
  have ho : ∀ i, IsOpen (U i) := fun i =>
    wallOpenCalls (wallDepthSemicontinuous f i p) hg
  have hs : S ⊆ ⋃ i, U i := by
    intro t ht
    have ht' := h t ht
    rw [← wallGreatestFixedPoint] at ht'
    unfold wallLimit at ht'
    exact Set.mem_iUnion.mpr (iInf_lt_iff.mp ht')
  have hd : Directed (fun x y => x ⊆ y) U := by
    intro i j
    exact ⟨max i j, fun x hx => (wallDecreasing f (le_max_left i j) p x).trans_lt hx,
      fun x hx => (wallDecreasing f (le_max_right i j) p x).trans_lt hx⟩
  obtain ⟨i, hi⟩ := hc.elim_directed_cover U ho hs hd
  exact ⟨i, fun t ht => wallDepthProof i p t (g t) (hi ht)⟩

theorem wallProofLower (g : ℝ → ℝ) {n : ℕ} {z : ℝ}
    (pr : WallProof (wallSampled g) n (1/2) 1 z) : 243/200 ≤ z := by
  have hl := (wallSampleFixed g).trans (wallProofCost pr)
  have hp := ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 243/200)).trans_le hl)
  exact (ENNReal.ofReal_le_ofReal_iff hp.le).mp hl

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallProofCost
#print axioms DiagonalRamseyBookDescent.wallDepthProof
#print axioms DiagonalRamseyBookDescent.wallProofNear
#print axioms DiagonalRamseyBookDescent.wallProofInfimum
#print axioms DiagonalRamseyBookDescent.wallProofCompact
#print axioms DiagonalRamseyBookDescent.wallProofLower
