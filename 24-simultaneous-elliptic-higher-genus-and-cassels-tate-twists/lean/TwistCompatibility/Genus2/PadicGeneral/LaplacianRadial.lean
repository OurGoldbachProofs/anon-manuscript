import TwistCompatibility.Genus2.PadicGeneral.Laplacian

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Laplacian

open Matrix
local notation "𝔽" => ZMod 2
variable {ι X : Type*} [PseudoMetricSpace X] {r : ι → X}

/-- Entry values may be arbitrary functions of the distance, including at zero. -/
def Radial (r : ι → X) (A : Matrix ι ι 𝔽) : Prop :=
  ∀ i j k l, dist (r i) (r j) = dist (r k) (r l) → A i j = A k l

theorem radial_symm {A : Matrix ι ι 𝔽} (ha : Radial r A) : A.IsSymm :=
  Matrix.IsSymm.ext (fun i j => ha j i i j (dist_comm _ _))

variable [Fintype ι] [DecidableEq ι] [IsUltrametricDist X]

/-- Strip the largest remaining radius. If its value is one, add the
corresponding union of complete blocks, leaving smaller radii only. -/
theorem peel (s : Finset ℝ)
    (hs : ∀ i j d, d ∈ s → dist (r i) (r j) ≤ d → dist (r i) (r j) ∈ s)
    (A : Matrix ι ι 𝔽) (ha : Radial r A)
    (hz : ∀ i j, dist (r i) (r j) ∉ s → A i j = 0) : lap A ^ 4 = lap A ^ 2 := by
  induction s using Finset.induction_on_max generalizing A with
  | empty =>
    have he : A = 0 := Matrix.ext (fun i j => hz i j (Finset.notMem_empty _))
    have hl : lap A = 0 := by
      rw [he]
      ext
      simp [lap,degree,diagonal_apply]
    rw [hl,zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 2 ≠ 0)]
  | insert d s hd ih =>
    have hu : ∀ i j e, e ∈ s → dist (r i) (r j) ≤ e → dist (r i) (r j) ∈ s := by
      intro i j e he h
      exact (Finset.mem_insert.mp (hs i j e (Finset.mem_insert_of_mem he) h)).resolve_left
        (h.trans_lt (hd e he)).ne
    have hm (i j : ι) (h : d < dist (r i) (r j)) : A i j = 0 := by
      apply hz
      intro ht
      rcases Finset.mem_insert.mp ht with he|he
      · exact h.ne he.symm
      exact (hd _ he).asymm h
    by_cases hb : ∀ i j, dist (r i) (r j) = d → A i j = 0
    · refine ih hu A ha (fun i j hn => ?_)
      by_cases he : dist (r i) (r j) = d
      · exact hb i j he
      exact hz i j (fun h => hn ((Finset.mem_insert.mp h).resolve_left he))
    push Not at hb
    obtain ⟨u,v,huv,hne⟩ := hb
    have hone := (by decide : ∀ a : 𝔽, a ≠ 0 → a = 1) _ hne
    have hr : Radial r (A+blocks r d) := by
      intro i j k l he
      simp only [Matrix.add_apply,ha _ _ _ _ he,blocks,of_apply,he]
    have hzero (i j : ι) (hn : dist (r i) (r j) ∉ s) : (A+blocks r d) i j = 0 := by
      rcases le_or_gt (dist (r i) (r j)) d with he|he
      · have heq := (Finset.mem_insert.mp (hs i j d (Finset.mem_insert_self ..) he)).resolve_right hn
        have h₀ := ha i j u v (heq.trans huv.symm)
        simp [h₀,hone,blocks,he,CharTwo.add_self_eq_zero]
      simp [hm i j he,blocks,he.not_ge]
    have hsm (i j : ι) (h : d < dist (r i) (r j)) : (A+blocks r d) i j = 0 :=
      hzero i j (fun he => (hd _ he).asymm h)
    have hj := fourth_sum (nested_commute (radial_symm hr) hsm) (ih hu _ hr hzero)
      (blocks_fourth r d)
    have he : blocks r d + blocks r d = 0 := by ext; simp [CharTwo.add_self_eq_zero]
    rwa [← lap_add,add_assoc,he,add_zero] at hj

theorem radial_fourth (A : Matrix ι ι 𝔽) (ha : Radial r A) :
    lap A ^ 4 = lap A ^ 2 := by
  let s := Finset.univ.image (fun z : ι × ι => dist (r z.1) (r z.2))
  have h (i j : ι) : dist (r i) (r j) ∈ s :=
    Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  exact peel s (fun i j _ _ _ => h i j) A ha (fun i j hn => (hn (h i j)).elim)

end TwistCompatibility.Genus2.PadicGeneral.Laplacian
