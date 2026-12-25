import AlgebraicLifting.Intersection.EdgeSections

/-! # The Bonnesen section inequality in the plane -/

noncomputable section
namespace AlgebraicLifting.Intersection.Edge
open scoped Pointwise
open Set MeasureTheory

namespace Sections
variable {P Q : Set (ℝ × ℝ)} {H K x y t : ℝ}

/-- The maximal length of a vertical chord. -/
def Best (P : Set (ℝ × ℝ)) (H : ℝ) :=
  (∃ x y, (x,y) ∈ P ∧ (x,y+H) ∈ P) ∧
    ∀ x y z, (x,y) ∈ P → (x,z) ∈ P → z-y ≤ H

theorem positive_chord (h : IsCompact P) (ha : 0 < volume.real P) :
    ∃ p ∈ chords P, 0 < p.2.2 - p.1.2 := by
  by_contra! hn
  have hf (x : ℝ) : (vertical P x).Subsingleton := by
    intro y hy z hz
    have hl : z ≤ y → y ≤ z := fun he => sub_nonpos.mp
      (hn ((x,z),(x,y)) ⟨⟨hz,hy⟩,rfl,he⟩)
    have hr : y ≤ z → z ≤ y := fun he => sub_nonpos.mp
      (hn ((x,y),(x,z)) ⟨⟨hy,hz⟩,rfl,he⟩)
    exact (le_total y z).elim (fun l => le_antisymm l (hr l)) (fun l => le_antisymm (hl l) l)
  have hv (x : ℝ) : volume.real (vertical P x) = 0 := by
    rw [Measure.real, (hf x).measure_zero, ENNReal.toReal_zero]
  rw [area_vertical h] at ha
  simp only [hv, integral_zero, lt_self_iff_false] at ha

theorem best_exists (h : IsCompact P) (ha : 0 < volume.real P) :
    ∃ H, 0 < H ∧ Best P H := by
  obtain ⟨p,hp,hpos⟩ := positive_chord h ha
  obtain ⟨⟨⟨x,y⟩,⟨u,z⟩⟩,⟨⟨hy,hz⟩,he,_⟩,hmax⟩ :=
    (compact_chords h).exists_isMaxOn ⟨p,hp⟩
      (f := fun q => q.2.2 - q.1.2) (by fun_prop)
  change x = u at he
  subst u
  have hh : 0 < z-y := hpos.trans_le (hmax hp)
  refine ⟨z-y,hh,⟨x,y,hy,by rw [add_sub_cancel]; exact hz⟩,?_⟩
  intro a b c hb hc
  rcases le_total b c with hbc|hbc
  · exact hmax (show ((a,b),(a,c)) ∈ chords P from ⟨⟨hb,hc⟩,rfl,hbc⟩)
  exact (sub_nonpos.mpr hbc).trans hh.le

theorem horizontal_nonempty (c : Convex ℝ P) (b : Best P H) (ht : t ∈ Icc 0 1) :
    (horizontal (layers P H) t).Nonempty := by
  obtain ⟨x,y,h₁,h₂⟩ := b.1
  refine ⟨x,ht.1,y,h₁,?_⟩
  have h := c.add_smul_sub_mem h₁ h₂ ht
  change (x+t*(x-x),y+t*(y+H-y)) ∈ P at h
  simpa using h

theorem horizontal_empty (hH : 0 < H) (b : Best P H) (ht : t ∉ Icc 0 1) :
    horizontal (layers P H) t = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro x ⟨ht₀,y,hy,hz⟩
  have hh : y+t*H-y ≤ H := b.2 _ _ _ hy hz
  exact ht ⟨ht₀,(mul_le_mul_iff_left₀ hH).mp (by linarith)⟩

theorem horizontal_convex (c : Convex ℝ P) (H t : ℝ) :
    Convex ℝ (horizontal (layers P H) t) := by
  rintro x ⟨ht, y, hy, hy'⟩ u ⟨_,v,hv,hv'⟩ a b ha hb hab
  refine ⟨ht,a*y+b*v,Pick.fiber_mix c hy hv ha hb hab,?_⟩
  change (a*x+b*u, a*y+b*v+t*H) ∈ P
  have he : a*y+b*v+t*H = a*(y+t*H)+b*(v+t*H) := by
    linarith only [congrArg (fun z => z*t*H) hab]
  rw [he]
  exact Pick.fiber_mix c hy' hv' ha hb hab

theorem horizontal_add (P Q : Set (ℝ × ℝ)) (H K t : ℝ) :
    horizontal (layers P H) t + horizontal (layers Q K) t ⊆
      horizontal (layers (P+Q) (H+K)) t := by
  rintro _ ⟨x,⟨ht,y,hy,hy'⟩,u,⟨_,v,hv,hv'⟩,rfl⟩
  refine ⟨ht,y+v,⟨_,hy,_,hv,rfl⟩,⟨_,hy',_,hv',?_⟩⟩
  change (x+u,y+t*H+(v+t*K)) = (x+u,y+v+t*(H+K))
  congr 1
  ring

theorem interval_eq {s : Set ℝ} (h : IsCompact s) (c : Convex ℝ s) (n : s.Nonempty) :
    s = Icc (sInf s) (sSup s) :=
  Subset.antisymm (fun _ hz => ⟨csInf_le h.bddBelow hz, le_csSup h.bddAbove hz⟩)
    (c.ordConnected.out (h.sInf_mem n) (h.sSup_mem n))

theorem section_sum {s u : Set ℝ} (h : IsCompact s) (c : Convex ℝ s) (n : s.Nonempty)
    (k : IsCompact u) (d : Convex ℝ u) (m : u.Nonempty) :
    volume.real s + volume.real u = volume.real (s+u) := by
  have hs := csInf_le_csSup n h.bddBelow h.bddAbove
  have hu := csInf_le_csSup m k.bddBelow k.bddAbove
  conv_rhs => rw [interval_eq h c n, interval_eq k d m, Icc_add_Icc hs hu,
    Real.volume_real_Icc_of_le (add_le_add hs hu)]
  conv_lhs => rw [interval_eq h c n, interval_eq k d m, Real.volume_real_Icc_of_le hs,
    Real.volume_real_Icc_of_le hu]
  ring

theorem bonnesen (h : IsCompact P) (c : Convex ℝ P) (k : IsCompact Q) (d : Convex ℝ Q)
    (hH : 0 < H) (hp : Best P H) (hK : 0 < K) (hq : Best Q K) :
    volume.real P / H + volume.real Q / K ≤ volume.real (P+Q) / (H+K) := by
  have hp' := compact_layers h hH
  have hq' := compact_layers k hK
  have hr' := compact_layers (h.add k) (add_pos hH hK)
  rw [← area_layers h c hH, ← area_layers k d hK, ← area_layers (h.add k) (c.add d)
    (add_pos hH hK), area_horizontal hp', area_horizontal hq', area_horizontal hr',
    ← integral_add (integrable_horizontal hp') (integrable_horizontal hq')]
  apply integral_mono ((integrable_horizontal hp').add (integrable_horizontal hq'))
    (integrable_horizontal hr')
  intro t
  change volume.real (horizontal (layers P H) t) + volume.real (horizontal (layers Q K) t) ≤ _
  by_cases ht : t ∈ Icc 0 1
  · rw [section_sum (compact_horizontal hp' t) (horizontal_convex c H t)
      (horizontal_nonempty c hp ht) (compact_horizontal hq' t) (horizontal_convex d K t)
      (horizontal_nonempty d hq ht)]
    exact measureReal_mono (horizontal_add P Q H K t) (compact_horizontal hr' t).measure_ne_top
  rw [horizontal_empty hH hp ht, horizontal_empty hK hq ht, measureReal_empty, add_zero]
  exact measureReal_nonneg

end Sections
end AlgebraicLifting.Intersection.Edge
