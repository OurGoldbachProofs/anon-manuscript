import CondensedCrown.LowerPrice

noncomputable section
open Finset Matrix CondensedZenith.Anisotropic CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
namespace CondensedCrown.Tuned

open scoped Classical
/-- One induction follows the integer cones and the continuous costs simultaneously. -/
theorem verifyLower {m : Masks} {s : Cone} {P : Finset Plane} {R : Region} {x y : I → Vec}
    (hf : frame x y) (hm : follows R m) (hr : restrictedCodes R) (hc : covers R x y)
    (hs : s.regular) (he : represents s.view (slice P))
    (hp : startPlanes ⊆ P) (hv : feasible P (charges x y))
    {t : DataTree} (h : verify m s t) : bound ≤ ∑ i, root (charges x y i) := by
  induction t generalizing m s P R with
  | leaf =>
    rw [verify] at h
    refine vertexPrice hv (positivePlanes hp) (finitePrice hp he.1 he.2.1 ?_)
    intro z hz hd
    obtain ⟨r,hu,rfl⟩ := mem_image.mp ((he.2.2 z).mpr hz)
    exact pass_bound (h r hu) (hs r hu) hd
  | add a child ih =>
    rw [verify] at h
    obtain ⟨hu,hu'⟩ := stepSpec hs (cutRow a)
    refine ih hm hr hc hu ?_ (hp.trans (subset_insert (cut (translated a)) _)) ?_ h.2
    · rw [hu',cutRowSpec,projectInsert]
      exact updateSpec he _
    intro f h'
    rcases mem_insert.mp h' with rfl|h'
    · exact applyCut hf hc hr hm h.1
    exact hv f h'
  | fork g l r il ir =>
    rw [verify] at h
    rcases branch g hc with hl|hr'
    · exact il (narrowSpec hm g true) (branchCodes hr g true) hl hs he hp hv h.1
    exact ir (narrowSpec hm g false) (branchCodes hr g false) hr' hs he hp hv h.2

theorem allSeries {t : DataTree} (h : tunedPass t) {s b : ℝ}
    (hs : Rep (reweight weight) s b) : bound ≤ s := by
  rcases le_total s capRoot with he|he
  · obtain ⟨x,y,hf,ha,hb⟩ := reduction dominates hs he
    have hei : represents firstCone.view (slice startPlanes) := by rw [firstSpec.2]; exact initialExact
    exact (verifyLower hf originalsSpec wholeCodes (allCovered x y) firstSpec.1 hei
      (Finset.Subset.refl _) (start hf ha)
      (t := .add initialForm t) (by rw [verify]; exact ⟨total _,h⟩)).trans hb
  exact (show bound ≤ capRoot by norm_num [bound,capRoot]).trans he

theorem fromTuned {t : DataTree} (h : tunedPass t) :
    CondensedDeep.Exceeds (1034031718677/10^12) ∧
    CondensedDeep.Exceeds (1034031717/10^9) := by
  have hn (i : I) := (wtPos i).le.trans (dominates i)
  have he (i : I) : Real.sqrt (weight i) = radius i :=
    Real.sqrt_sq (show 0 ≤ radius i by unfold radius; positivity)
  constructor <;>
    refine CondensedApex.Lower.test_four (N := reweight weight) (S := bound)
      hn hn (fun _ _ => rfl) (fun _ h' => allSeries h h') (by norm_num) ?_ <;>
    norm_num [he,radius,numer,Fin.sum_univ_four,bound]

end CondensedCrown.Tuned
