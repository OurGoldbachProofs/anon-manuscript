import Mathlib
import DiagonalRamseyBookDescent.DrbWallDerivation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

abbrev WallInterval := ℝ × ℝ × ℕ × ℝ

def wallIntervalValid (f g : ℝ → ℝ) (p : ℝ) (I : WallInterval) : Prop :=
  ∀ t ∈ Set.Icc I.1 I.2.1, WallProof f I.2.2.1 p t I.2.2.2 ∧ I.2.2.2 < g t

theorem wallNeighborhood {f g : ℝ → ℝ} {p s : ℝ} (hg : Continuous g)
    (h : (wallOperator f).gfp p s < ENNReal.ofReal (g s)) :
    ∃ I : WallInterval, wallIntervalValid f g p I ∧ s ∈ Set.Ioo I.1 I.2.1 := by
  obtain ⟨z, _, hz, hzg⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨n, hn⟩ := wallProofNear hz
  have hpos := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h)
  have hl := hg.continuousAt.eventually (lt_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hzg))
  obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hn.and hl)
  obtain ⟨l, hal, hls⟩ := exists_between ha
  obtain ⟨r, hsr, hrb⟩ := exists_between hb
  exact ⟨(l, r, n, z), fun _ ht => hsub (Set.Icc_subset_Ioo hal hrb ht), hls, hsr⟩

theorem wallFiniteCover {f g : ℝ → ℝ} {p : ℝ} {S : Set ℝ}
    (hc : IsCompact S) (hg : Continuous g)
    (h : ∀ x ∈ S, (wallOperator f).gfp p x < ENNReal.ofReal (g x)) :
    ∃ T : Finset WallInterval, (∀ I ∈ T, wallIntervalValid f g p I) ∧
      ∀ x ∈ S, ∃ I ∈ T, x ∈ Set.Ioo I.1 I.2.1 := by
  let A := {I : WallInterval // wallIntervalValid f g p I}
  let U := fun I : A => Set.Ioo I.val.1 I.val.2.1
  have hs : S ⊆ ⋃ I, U I := by
    intro x hx
    obtain ⟨I, hi, hix⟩ := wallNeighborhood hg (h x hx)
    exact Set.mem_iUnion.mpr ⟨⟨I, hi⟩, hix⟩
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U (fun _ => isOpen_Ioo) hs
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro I hI
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hI
    exact J.property
  · intro x hx
    obtain ⟨J, hj, hjx⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact ⟨J.val, Finset.mem_image.mpr ⟨J, hj, rfl⟩, hjx⟩

noncomputable def wallPsi (f : ℝ → ℝ) (s z κ μ : ℝ) : ℝ :=
  (1-μ) / κ * (z - s*f ((1-κ)/s))

theorem wallPsiTest {f F D : ℝ → ℝ} {s t μ κ : ℝ} (hu : μ < 1)
    (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hs : F t - t * (-Real.log μ) ≤ κ * (-Real.log (1-μ)))
    (hp : wallPsi f s (F s) κ μ ≤ -Real.log (wallCut (D s))) :
    wallTest f F D s t μ κ := by
  refine ⟨hk.le, hk1, hs, ?_⟩
  unfold wallPsi at hp
  rw [div_mul_eq_mul_div] at hp
  have hh := (div_le_iff₀ hk).mp hp
  rw [← mul_div_assoc]
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ (sub_pos.mpr hu)).mpr
  linarith only [hh]

theorem wallPsiZero {f F D : ℝ → ℝ} {s t μ : ℝ}
    (hs : F t ≤ t * (-Real.log μ)) (hp : F s ≤ s * f (1/s)) :
    wallTest f F D s t μ 0 := by
  exact ⟨le_rfl, zero_le_one, by simpa only [zero_mul] using sub_nonpos.mpr hs,
    by simpa only [sub_zero, zero_mul, add_zero] using hp⟩

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.wallNeighborhood
#print axioms DiagonalRamseyBookDescent.wallFiniteCover
#print axioms DiagonalRamseyBookDescent.wallPsiTest
#print axioms DiagonalRamseyBookDescent.wallPsiZero
